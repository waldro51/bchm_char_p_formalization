#!/usr/bin/env python3
"""closure_diff.py: statement-closure diff of two Lean kernel exports.

Usage (standard library only; run with ``python3 -I``):

    python3 -I closure_diff.py diff OLD.ndjson NEW.ndjson \
        --root-old NAME --root-new NAME --json OUT.json [--no-self-check]
        [--spec-literal]
    python3 -I closure_diff.py show FILE.ndjson NAME [--max-nodes N]

``diff`` decides, at the level of kernel terms, whether the constant
``--root-old`` of OLD and the constant ``--root-new`` of NEW mean the same
thing, and classifies every constant of the two statement closures as
identical / renamed / derived / root / only.  ``show`` prints one constant
(or the inductive block it belongs to) in a readable prefix form.

Input: NDJSON files written by lean4export, format 3.1.0 (and only that
version: see SUPPORTED_FORMATS).

The error this tool is designed against is a FALSE "identical"/"renamed".
The invariants that protect against it are marked "INVARIANT" below; the
ones that matter most are:

 * Two hashes are computed for every constant of a closure.

   CH, the name-free content hash, is the one the specification defines.
   It identifies a constant with every other constant of the same content,
   whatever its name.  That is harmless for definitions (equal bodies
   unfold to the same thing) and for theorems (two proofs of one
   proposition), but NOT for axioms, opaque constants, the quot constants
   and inductive types with their constructors and recursors: the kernel
   treats two of those with the same shape as different constants (``Add``
   and ``Mul``, two axioms of one type).  A statement that exchanges one of
   them for a look-alike keeps its CH.

   NH, the nominal hash, is CH with the name of every such "generative"
   constant mixed in, after constants that were really renamed (one to
   one, to a name the other file does not declare) have been given the name
   of their partner: see Differ._mates.  Equal NH therefore means: equal
   content, and the constants matched along the way correspond one to one.
   Every verdict of this tool (the five classes and root_content_equal) is
   the specification's rule applied to NH.  NH is at least as fine as CH,
   so this can only turn a "same" of the specification into a "different".

 * The hash of an expression depends on (a) the expression id, (b) the
   POSITIONS, in the level-parameter list of the declaration being hashed,
   of exactly the level parameters that occur in the expression, (c) the
   hashes of the constants it mentions, which are fixed per file and per
   pass, and (d) when hashing inside an inductive (or quot) block, the
   positions of the block members it mentions.  The expression memo is
   keyed by (a) and (b); (c) needs no key because a memo never outlives its
   pass; (d) is handled by giving every block a private memo that is thrown
   away afterwards.  The self check (on by default) recomputes every hash
   with a memo that is private to each (declaration, level-parameter list)
   and compares.
 * Constants are compared across files by their RENDERED name.  Two
   different constants of one closure that render to the same string are an
   error, never a silent overwrite.
 * Equal hashes are never trusted alone: before anything is reported,
   every pair of an old and a new constant that the hashes call equal is
   compared term by term (Differ.audit), without the memo and without the
   hashes of levels, and the pairs of generative constants found that way
   are checked to be a one-to-one renaming directly from the names.
 * Nothing is skipped silently: unknown records, unknown or missing fields
   of known records, format versions other than the reviewed one,
   undeclared dependencies, level parameters that are not in
   ``levelParams``, forward references in the interned tables and
   dependency cycles outside blocks are all errors.

Where this tool goes beyond the letter of the specification, it does so in
the direction that can only produce a spurious "different":

 * NH instead of CH for the verdicts (above).
 * A natural-number literal depends on ``Nat`` and a string literal on
   ``String.ofList`` and ``Char.ofNat``, the constants through which the
   kernel gives literals their meaning (LITERAL_SUPPORT).
 * The four quot constants are hashed as one block (hash_unit).

The JSON output carries what is not in the specification under the single
key "beyond_spec"; everything else is exactly the specified format.

``--spec-literal`` switches every one of these extensions off and applies
the specification to the letter: verdicts on CH alone, literals hashed as
plain literals without dependencies, recursors in the file's order, every
quot constant hashed on its own as (quot, kind, n, type) with references
to the other quot constants resolved to their CH.  That mode exists so
that the result can be compared, constant by constant, with an independent
implementation of the specification.  It does NOT have the protection
against look-alike constants described above (it can call ``Add`` renamed
to ``Mul``), so it is not the mode to base a conclusion on.
"""

import argparse
import hashlib
import json
import sys
import time

DIGEST = 20  # bytes of blake2b output (the spec asks for at least 16)

# Expression node tags.  Nodes are tuples whose first item is the tag:
#   (BVAR, i)                       (SORT, level)
#   (CONST, name, (levels...))      (APP, fn, arg)
#   (LAM, type, body, binderName, binderInfo)
#   (PI,  type, body, binderName, binderInfo)
#   (LET, type, value, body, binderName)
#   (PROJ, typeName, idx, struct)   (NAT, decimalString)   (STR, string)
#   (MDATA, expr)
BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ, NAT, STR, MDATA = range(11)

# Level node tags: (L_ZERO,), (L_SUCC, l), (L_MAX, a, b), (L_IMAX, a, b),
# (L_PARAM, name)
L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM = range(5)

BINDER_INFOS = ("default", "implicit", "strictImplicit", "instImplicit")
QUOT_KINDS = ("type", "ctor", "lift", "ind")
SAFETIES = ("unsafe", "safe", "partial")
KINDS = ("axiom", "def", "opaque", "thm", "quot", "inductive", "ctor", "rec")
CLASSES = ("identical", "renamed", "derived", "root", "only")
CHANGED = ("derived", "root", "only")

# Export format versions whose field lists were reviewed against this tool
# (format_ndjson.md and the exporter source).  A later exporter may add a
# field that matters to the kernel; it would be dropped from the hashes
# without anyone noticing, so any other version is an error.
SUPPORTED_FORMATS = ("3.1.0",)

# The exact field list of every declaration record of format 3.1.0.  A
# record with any other key set is an error (INVARIANT: nothing is skipped
# silently, and nothing that is expected is silently absent).
_BASE_KEYS = ("name", "levelParams", "type")
DECL_KEYS = {
    "axiom": frozenset(_BASE_KEYS + ("isUnsafe",)),
    "def": frozenset(_BASE_KEYS + ("value", "hints", "safety", "all")),
    "opaque": frozenset(_BASE_KEYS + ("value", "isUnsafe", "all")),
    "thm": frozenset(_BASE_KEYS + ("value", "all")),
    "quot": frozenset(_BASE_KEYS + ("kind",)),
    "inductive": frozenset(_BASE_KEYS + (
        "numParams", "numIndices", "all", "ctors", "numNested", "isRec",
        "isUnsafe", "isReflexive")),
    "ctor": frozenset(_BASE_KEYS + (
        "induct", "cidx", "numParams", "numFields", "isUnsafe")),
    "rec": frozenset(_BASE_KEYS + (
        "all", "numParams", "numIndices", "numMotives", "numMinors",
        "rules", "k", "isUnsafe")),
}
RULE_KEYS = frozenset(("ctor", "nfields", "rhs"))
META_KEYS = {None: frozenset(("exporter", "lean", "format")),
             "exporter": frozenset(("name", "version")),
             "lean": frozenset(("githash", "version")),
             "format": frozenset(("version",))}

# The constants through which the kernel gives literals their meaning: a
# natVal is an element of the inductive type Nat (and is unfolded to
# Nat.zero / Nat.succ), a strVal is unfolded to
# String.ofList [Char.ofNat n, ...].  lean4export exports exactly these
# next to every literal (dumpNatDeps, dumpStrDeps in Export.lean).
#
# The specification's dependency relation only knows `const` and `proj`
# nodes, so by its letter a change of String.ofList or Char.ofNat would be
# invisible below a statement that contains a string literal: a false
# "identical".  This tool treats a literal as a reference to its support
# constants (they are dependencies, and their hashes enter the hash of the
# literal node).  That enlarges the closure and can only turn "identical"
# into "different", never the reverse.
LITERAL_SUPPORT = {"natVal": ("Nat",),
                   "strVal": ("String.ofList", "Char.ofNat")}


class Fatal(Exception):
    """An error that must stop the run with a nonzero exit status."""


def _blake(data):
    return hashlib.blake2b(data, digest_size=DIGEST).digest()


def henc(*parts):
    """Hash of a tuple of scalar fields (used for whole declarations).

    Every part is written as <type letter><4-byte length><bytes>, so the
    encoding of the tuple is injective.  It always starts with the lowercase
    letter of the first part's type, while expression and level encodings
    (see hash_expr and _LevelMap) start with an uppercase letter: the three
    families of hashes cannot collide by construction of their inputs.
    """
    h = hashlib.blake2b(digest_size=DIGEST)
    for p in parts:
        tp = type(p)
        if tp is bytes:
            tag, b = b"b", p
        elif tp is bool:
            tag, b = b"t", (b"1" if p else b"0")
        elif tp is int:
            tag, b = b"i", b"%d" % p
        elif tp is str:
            tag, b = b"s", p.encode("utf-8", "surrogatepass")
        else:
            raise TypeError("henc: unsupported part %r" % (p,))
        h.update(tag + len(b).to_bytes(4, "big") + b)
    return h.digest()


def _ref(payload):
    """Encode a constant reference for use inside an expression hash:
    one length byte, then the payload.  Payloads start with a letter that
    says what they are: G = global (followed by the content hash),
    T/K/R = type/constructor/recursor of the inductive block being hashed,
    Q = member of the quot block being hashed."""
    return bytes([len(payload)]) + payload


def _bit_count(x):
    try:
        return x.bit_count()
    except AttributeError:  # Python < 3.10
        return bin(x).count("1")


class Const(object):
    """One declared constant."""

    __slots__ = ("nid", "kind", "lparams", "type", "value", "f", "unit",
                 "pos", "line")

    def __init__(self, nid, kind, lparams, type_, value, f, line):
        self.nid = nid          # name id in the file's name table
        self.kind = kind        # one of KINDS
        self.lparams = lparams  # tuple of name ids, in declaration order
        self.type = type_       # expression id
        self.value = value      # expression id or None
        self.f = f              # dict of the remaining fields
        self.unit = None        # the Unit this constant belongs to
        self.pos = None         # role inside its unit, see Export._link
        self.line = line


class Unit(object):
    """A strongly connected piece of the dependency graph: a single
    constant, one inductive block, or the quot block."""

    __slots__ = ("serial", "kind", "members", "types", "recs", "deps",
                 "state", "dependents", "canon")

    def __init__(self, serial, kind, members, types=None, recs=None):
        self.serial = serial
        self.kind = kind        # "single" | "ind" | "quot"
        self.members = members  # list of Const (for "ind": each type
        #                         followed by its ctors, then the recs)
        self.types = types
        self.recs = recs        # in canonical order, see Export._link
        self.deps = None        # list of Units, filled by Export.closure
        self.state = 0          # DFS colour: 0 new, 1 on path, 2 done
        self.dependents = 0     # bitset, alive only inside impact_minimal
        self.canon = True       # False: recs could not be put in order


def is_generative(unit):
    """True for the units whose constants the kernel tells apart even when
    their content is equal: axioms, opaque constants (never unfolded), the
    quot constants and inductive blocks.  False for definitions (equal
    content means definitionally equal, by unfolding) and theorems (equal
    content means two proofs of the same proposition)."""
    return unit.kind != "single" or \
        unit.members[0].kind in ("axiom", "opaque")


def unit_shape(unit):
    """What must agree for the members of two units to correspond by their
    index in ``members``."""
    if unit.kind == "ind":
        return ("ind", tuple(len(t.f["ctors"]) for t in unit.types),
                len(unit.recs))
    if unit.kind == "quot":
        return ("quot", tuple(c.f["kind"] for c in unit.members))
    return (unit.members[0].kind,)


class _LevelMap(dict):
    """level id -> hash of the level under ONE fixed levelParams list.

    A level parameter is hashed by its position in that list and never by
    its name.  There is one _LevelMap per distinct levelParams tuple, so the
    whole list is part of the memo key."""

    def __init__(self, ex, ctx):
        dict.__init__(self)
        self.ex = ex
        self.ctx = ctx
        self.pos = {}
        for i, nid in enumerate(ctx):
            if nid in self.pos:
                raise Fatal("%s: level parameter %s is listed twice in a "
                            "levelParams list" % (ex.path, ex.render(nid)))
            self.pos[nid] = i

    def __missing__(self, lid):
        levels = self.ex.levels
        get = self.get
        stack = [lid]
        while stack:
            l = stack[-1]
            if l in self:
                stack.pop()
                continue
            node = levels[l]
            t = node[0]
            if t == L_ZERO:
                h = _blake(b"L0")
            elif t == L_PARAM:
                p = self.pos.get(node[1])
                if p is None:
                    raise Fatal(
                        "%s: level parameter %s is used by a declaration "
                        "whose levelParams are [%s]"
                        % (self.ex.path, self.ex.render(node[1]),
                           ", ".join(self.ex.render(n) for n in self.ctx)))
                h = _blake(b"L4" + b"%d" % p)
            elif t == L_SUCC:
                hc = get(node[1])
                if hc is None:
                    stack.append(node[1])
                    continue
                h = _blake(b"L1" + hc)
            else:
                ha = get(node[1])
                hb = get(node[2])
                if ha is None or hb is None:
                    if ha is None:
                        stack.append(node[1])
                    if hb is None:
                        stack.append(node[2])
                    continue
                h = _blake((b"L2" if t == L_MAX else b"L3") + ha + hb)
            self[l] = h
            stack.pop()
        return dict.__getitem__(self, lid)


class _TableMap(dict):
    """param-set id -> memo table {expr id: hash}, for ONE levelParams list.

    INVARIANT (soundness of the expression memo).  ``Export.eps[e]`` is the
    id of the set of level-parameter names that occur anywhere in expression
    ``e``.  The hash of ``e`` under a levelParams list ``ctx`` depends on
    ``ctx`` only through the positions of those names.  The table that this
    map returns for a set id ``s`` is registered under the key
    (s, positions in ctx of the names of s, in the fixed order psets[s]), so
    two declarations share a memo entry for ``e`` exactly when every level
    parameter of ``e`` sits at the same position in both.  Expressions
    without level parameters (s == 0) share one table."""

    def __init__(self, ex, ctx, registry):
        dict.__init__(self)
        self.ex = ex
        self.ctx = ctx
        self.registry = registry
        self.pos = {}
        for i, nid in enumerate(ctx):
            if nid in self.pos:
                raise Fatal("%s: level parameter %s is listed twice in a "
                            "levelParams list" % (ex.path, ex.render(nid)))
            self.pos[nid] = i

    def __missing__(self, sid):
        pos = self.pos
        try:
            key = (sid, tuple([pos[p] for p in self.ex.psets[sid]]))
        except KeyError:
            raise Fatal(
                "%s: an expression uses level parameters {%s} but the "
                "declaration's levelParams are [%s]"
                % (self.ex.path,
                   ", ".join(self.ex.render(n) for n in self.ex.psets[sid]),
                   ", ".join(self.ex.render(n) for n in self.ctx)))
        table = self.registry.get(key)
        if table is None:
            table = self.registry[key] = {}
        self[sid] = table
        return table


class _FlatTableMap(dict):
    """Used by the self check only: every param-set id maps to one private
    table, so the memo key is the expression id alone and the table must
    not be shared between declarations, levelParams lists or blocks."""

    def __init__(self):
        dict.__init__(self)
        self.table = {}

    def __missing__(self, sid):
        self[sid] = self.table
        return self.table


class _RefMap(dict):
    """name id -> encoded reference used when hashing a ``const`` or
    ``proj`` node (and the support constants of a literal).  Entries that
    are not preset (block members are preset to their positional form) are
    filled from the hash that the running pass (``ch`` is its table) gave
    the referenced constant, which must already be known: constants are
    hashed in dependency order, so a miss here is an internal error and
    never a reason to fall back to the name."""

    def __init__(self, ex, ch, preset=None):
        dict.__init__(self)
        self.ex = ex
        self.ch = ch
        if preset:
            self.update(preset)

    def __missing__(self, nid):
        h = self.ch.get(nid)
        if h is None:
            raise Fatal("%s: internal error: the hash of %s was "
                        "needed before it was computed"
                        % (self.ex.path, self.ex.render(nid)))
        r = self[nid] = _ref(b"G" + h)
        return r


class _Pass(object):
    """State of one hashing pass over one file.

    There are two passes per file.  The content pass (``tok`` is None)
    computes CH, the name-free content hash of the specification.  The
    nominal pass computes NH: the same formulas, with references resolved
    to NH and with ``tok[name id]``, a name, mixed into the hash of every
    generative constant (see is_generative and Differ._mates).

    INVARIANT: the two passes share no expression memo and no reference
    table (an expression has a different hash in each), only the level
    maps, which do not depend on constants."""

    __slots__ = ("ex", "ch", "tok", "registry", "tmaps", "refs")

    def __init__(self, ex, tok=None):
        self.ex = ex
        self.ch = {}         # name id -> hash of the constant in this pass
        self.tok = tok
        self.registry = {}   # (pset id, positions) -> memo table
        self.tmaps = {}      # levelParams tuple -> _TableMap
        self.refs = _RefMap(ex, self.ch)

    def table_map(self, ctx):
        m = self.tmaps.get(ctx)
        if m is None:
            m = self.tmaps[ctx] = _TableMap(self.ex, ctx, self.registry)
        return m


class Export(object):
    """One parsed export file."""

    def __init__(self, path, log=None, spec_literal=False):
        self.path = path
        self.log = log or (lambda msg: None)
        # spec_literal: the letter of the specification, without the
        # extensions listed in the module docstring (see --spec-literal).
        self.spec_literal = bool(spec_literal)
        self.lit_support = ({"natVal": (), "strVal": ()} if spec_literal
                            else LITERAL_SUPPORT)
        self.lean = None
        self.format_version = None
        # Names: index 0 is the anonymous name.
        self.name_pre = [0]
        self.name_comp = [None]
        self._rendered = {}
        # Levels: index 0 is level zero.
        self.levels = [(L_ZERO,)]
        self.lvl_ps = [0]          # level id -> param-set id
        # Interned sets of level-parameter names (sorted tuples of ids).
        self.psets = [()]
        self._pset_id = {(): 0}
        self._pset_union = {}
        # Expressions: dense, index 0 is an ordinary expression.
        self.exprs = []
        self.eps = []              # expression id -> param-set id
        self.consts = {}           # name id -> Const
        self.units = []
        self._quots = []
        self._metas = 0
        # Hashing state.
        self._content = _Pass(self)
        self.ch = self._content.ch  # name id -> CH (name-free content hash)
        self.nh = {}               # name id -> NH (nominal hash)
        self._lmaps = {}           # levelParams tuple -> _LevelMap
        self._lit = {}             # rendered name -> name id (literals)
        self.lit_used = set()      # support constants some unit depends on
        self._mark = None
        self._mark_serial = 0
        self._by_rendered = None
        self._parse()
        self._link()

    # ------------------------------------------------------------------
    # names

    def render(self, nid):
        """The spec's rendering: components joined by '.', numeric ones in
        decimal, string ones verbatim unless empty or containing '.', in
        which case they are wrapped in «»; the anonymous name is
        '[anonymous]'."""
        r = self._rendered.get(nid)
        if r is None:
            if nid == 0:
                r = "[anonymous]"
            else:
                parts = []
                n = nid
                pre = self.name_pre
                comp = self.name_comp
                while n != 0:  # terminates: pre[n] < n is checked on input
                    c = comp[n]
                    if type(c) is int:
                        parts.append(str(c))
                    elif c == "" or "." in c:
                        parts.append("\u00ab" + c + "\u00bb")
                    else:
                        parts.append(c)
                    n = pre[n]
                parts.reverse()
                r = ".".join(parts)
            self._rendered[nid] = r
        return r

    def find(self, rendered):
        """All declared constants whose rendered name is ``rendered``."""
        if self._by_rendered is None:
            idx = {}
            for nid, c in self.consts.items():
                idx.setdefault(self.render(nid), []).append(c)
            self._by_rendered = idx
        return self._by_rendered.get(rendered, [])

    def find_one(self, rendered):
        found = self.find(rendered)
        if not found:
            raise Fatal("%s: no declared constant is named %s"
                        % (self.path, rendered))
        if len(found) > 1:
            raise Fatal("%s: %d different constants render to the name %s"
                        % (self.path, len(found), rendered))
        return found[0]

    def declares(self, rendered):
        """Does the FILE (not just some closure) declare a constant whose
        rendered name is ``rendered``?"""
        return bool(self.find(rendered))

    def lit_nid(self, rendered, who=None):
        """Name id of a literal support constant (see LITERAL_SUPPORT).
        It must be declared: a literal whose support is missing has no
        defined meaning here, and that is an error like any other missing
        dependency."""
        nid = self._lit.get(rendered)
        if nid is None:
            found = self.find(rendered)
            if not found:
                raise Fatal(
                    "%s: missing dependency: %s contains a literal, whose "
                    "kernel meaning depends on %s, but %s is not declared "
                    "in the file"
                    % (self.path, who or "a declaration", rendered,
                       rendered))
            if len(found) > 1:
                raise Fatal("%s: %d different constants render to the name "
                            "%s" % (self.path, len(found), rendered))
            nid = self._lit[rendered] = found[0].nid
        return nid

    # ------------------------------------------------------------------
    # parsing

    def _union(self, a, b):
        if a == b or b == 0:
            return a
        if a == 0:
            return b
        key = (a, b) if a < b else (b, a)
        r = self._pset_union.get(key)
        if r is None:
            t = tuple(sorted(set(self.psets[a]) | set(self.psets[b])))
            r = self._pset_id.get(t)
            if r is None:
                r = self._pset_id[t] = len(self.psets)
                self.psets.append(t)
            self._pset_union[key] = r
        return r

    def _parse(self):
        """Read the file.

        INVARIANT.  The three interned tables must be dense and in order
        (record k defines index k, names and levels starting at 1,
        expressions at 0) and a record may only refer to smaller indices of
        its own table.  lean4export guarantees both (an index is the table
        size at the moment of insertion, after the children were written).
        We check it for every record because everything below relies on it:
        it makes the tables acyclic, makes every referenced index defined,
        and lets ``eps`` be computed in one pass.  Declarations, in
        contrast, may come in any order relative to the constants they
        mention.
        """
        path = self.path
        loads = json.loads
        exprs = self.exprs
        eps = self.eps
        e_app = exprs.append
        p_app = eps.append
        union = self._union
        n_e = 0
        lineno = 0
        try:
            f = open(path, "r", encoding="utf-8", newline="\n")
        except OSError as exc:
            raise Fatal("cannot open %s: %s" % (path, exc))
        with f:
            try:
                for line in f:
                    lineno += 1
                    try:
                        obj = loads(line)
                    except (ValueError, RecursionError, MemoryError) as exc:
                        # RecursionError: json.loads recurses on nesting,
                        # and no record of the format nests deeply.
                        if not line.strip():
                            continue
                        raise Fatal("%s:%d: not valid JSON (%s)"
                                    % (path, lineno, type(exc).__name__))
                    if type(obj) is not dict:
                        raise Fatal("%s:%d: not a JSON object"
                                    % (path, lineno))
                    a = obj.get("app")
                    if a is not None:
                        fn = a["fn"]
                        arg = a["arg"]
                        if not (obj["ie"] == n_e and type(fn) is int
                                and type(arg) is int and 0 <= fn < n_e
                                and 0 <= arg < n_e and len(obj) == 2
                                and len(a) == 2):
                            raise Fatal("%s:%d: bad app record (expression "
                                        "ids must be dense, in order, and "
                                        "refer to earlier ids; the fields "
                                        "are exactly fn and arg)"
                                        % (path, lineno))
                        e_app((APP, fn, arg))
                        pf = eps[fn]
                        pa = eps[arg]
                        p_app(pf if (pf == pa or pa == 0)
                              else (pa if pf == 0 else union(pf, pa)))
                        n_e += 1
                    elif "ie" in obj:
                        node, ps = self._expr_record(obj, n_e)
                        e_app(node)
                        p_app(ps)
                        n_e += 1
                    elif "in" in obj:
                        self._name_record(obj)
                    elif "il" in obj:
                        self._level_record(obj)
                    else:
                        self._decl_record(obj, lineno)
            except Fatal:
                raise
            except (KeyError, TypeError, IndexError, ValueError) as exc:
                raise Fatal("%s:%d: malformed record (%s: %s)"
                            % (path, lineno, type(exc).__name__, exc))
        if self.lean is None:
            raise Fatal("%s: no meta record with meta.lean.version" % path)

    def _name_record(self, obj):
        idx = obj["in"]
        if type(idx) is not int or idx != len(self.name_pre) \
                or len(obj) != 2:
            raise ValueError("name ids must be dense and in order")
        if "str" in obj:
            d = obj["str"]
            comp = d["str"]
            if type(comp) is not str:
                raise ValueError("name component is not a string")
        elif "num" in obj:
            d = obj["num"]
            comp = d["i"]
            if type(comp) is not int or comp < 0:
                raise ValueError("numeric name component is not a natural")
        else:
            raise ValueError("unknown name record")
        if len(d) != 2:
            raise ValueError("a name record has fields other than pre and "
                             "its component: %s" % sorted(d))
        pre = d["pre"]
        if type(pre) is not int or not 0 <= pre < idx:
            raise ValueError("name prefix must be an earlier name id")
        self.name_pre.append(pre)
        self.name_comp.append(comp)

    def _level_record(self, obj):
        idx = obj["il"]
        n = len(self.levels)
        if type(idx) is not int or idx != n or len(obj) != 2:
            raise ValueError("level ids must be dense and in order")

        def lvl(x):
            if type(x) is not int or not 0 <= x < n:
                raise ValueError("level child must be an earlier level id")
            return x

        if "succ" in obj:
            c = lvl(obj["succ"])
            node = (L_SUCC, c)
            ps = self.lvl_ps[c]
        elif "max" in obj or "imax" in obj:
            key = "max" if "max" in obj else "imax"
            pair = obj[key]
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("%s needs two levels" % key)
            a, b = lvl(pair[0]), lvl(pair[1])
            node = (L_MAX if key == "max" else L_IMAX, a, b)
            ps = self._union(self.lvl_ps[a], self.lvl_ps[b])
        elif "param" in obj:
            nid = self._nid(obj["param"])
            node = (L_PARAM, nid)
            t = (nid,)
            ps = self._pset_id.get(t)
            if ps is None:
                ps = self._pset_id[t] = len(self.psets)
                self.psets.append(t)
        else:
            raise ValueError("unknown level record")
        self.levels.append(node)
        self.lvl_ps.append(ps)

    def _nid(self, x):
        """A name id used inside the tables: names are written before the
        records that use them, so it must already exist."""
        if type(x) is not int or not 0 <= x < len(self.name_pre):
            raise ValueError("bad name id %r" % (x,))
        return x

    def _expr_record(self, obj, n):
        """Every expression record except ``app`` (handled inline)."""
        if obj["ie"] != n or type(obj["ie"]) is not int or len(obj) != 2:
            raise ValueError("expression ids must be dense and in order")
        eps = self.eps

        def ex(x):
            if type(x) is not int or not 0 <= x < n:
                raise ValueError("expression child must be an earlier "
                                 "expression id")
            return x

        def lvl(x):
            if type(x) is not int or not 0 <= x < len(self.levels):
                raise ValueError("bad level id %r" % (x,))
            return x

        def fields(d, n, kind):
            # Every field of the record is read by name below, so "exactly
            # n fields" means "exactly the documented fields".
            if type(d) is not dict or len(d) != n:
                raise ValueError("%s record has unexpected fields: %s"
                                 % (kind, sorted(d) if type(d) is dict
                                    else type(d).__name__))
            return d

        if "const" in obj:
            d = fields(obj["const"], 2, "const")
            us = d["us"]
            if type(us) is not list:
                raise ValueError("const.us is not a list")
            ps = 0
            for u in us:
                ps = self._union(ps, self.lvl_ps[lvl(u)])
            return (CONST, self._nid(d["name"]), tuple(us)), ps
        if "forallE" in obj or "lam" in obj:
            tag = PI if "forallE" in obj else LAM
            d = fields(obj["forallE" if tag == PI else "lam"], 4, "binder")
            ty, body = ex(d["type"]), ex(d["body"])
            bi = BINDER_INFOS.index(d["binderInfo"])
            return ((tag, ty, body, self._nid(d["name"]), bi),
                    self._union(eps[ty], eps[body]))
        if "bvar" in obj:
            i = obj["bvar"]
            if type(i) is not int or i < 0:
                raise ValueError("bvar index is not a natural")
            return (BVAR, i), 0
        if "sort" in obj:
            l = lvl(obj["sort"])
            return (SORT, l), self.lvl_ps[l]
        if "letE" in obj:
            d = fields(obj["letE"], 5, "letE")
            if type(d["nondep"]) is not bool:   # read, never hashed
                raise ValueError("letE.nondep is not a boolean")
            ty, val, body = ex(d["type"]), ex(d["value"]), ex(d["body"])
            return ((LET, ty, val, body, self._nid(d["name"])),
                    self._union(self._union(eps[ty], eps[val]), eps[body]))
        if "proj" in obj:
            d = fields(obj["proj"], 3, "proj")
            idx = d["idx"]
            if type(idx) is not int or idx < 0:
                raise ValueError("proj.idx is not a natural")
            s = ex(d["struct"])
            return (PROJ, self._nid(d["typeName"]), idx, s), eps[s]
        if "natVal" in obj:
            v = obj["natVal"]
            if type(v) is not str or not v.isdigit() or not v.isascii():
                raise ValueError("natVal is not a decimal string")
            return (NAT, v), 0
        if "strVal" in obj:
            v = obj["strVal"]
            if type(v) is not str:
                raise ValueError("strVal is not a string")
            return (STR, v), 0
        if "mdata" in obj:
            d = fields(obj["mdata"], 2, "mdata")
            if type(d["data"]) is not dict:      # read, never hashed
                raise ValueError("mdata.data is not an object")
            c = ex(d["expr"])
            return (MDATA, c), eps[c]
        raise ValueError("unknown expression record")

    def _decl_record(self, obj, lineno):
        if len(obj) != 1:
            raise ValueError("unknown record with keys %s" % sorted(obj))
        (key, d), = obj.items()
        if key == "meta":
            self._metas += 1
            if self._metas > 1:
                raise Fatal("%s:%d: second meta record (a file has exactly "
                            "one)" % (self.path, lineno))
            self._keys(d, META_KEYS[None], "meta")
            for k in ("exporter", "lean", "format"):
                self._keys(d[k], META_KEYS[k], "meta." + k)
            self.lean = d["lean"]["version"]
            if type(self.lean) is not str:
                raise ValueError("meta.lean.version is not a string")
            fmt = d["format"]["version"]
            self.format_version = fmt
            if fmt not in SUPPORTED_FORMATS:
                raise Fatal("%s: export format version %r is not supported "
                            "(this tool was reviewed against: %s)"
                            % (self.path, fmt, ", ".join(SUPPORTED_FORMATS)))
            return
        if key == "inductive":
            self._keys(d, frozenset(("types", "ctors", "recs")), "inductive")
            for k in ("types", "ctors", "recs"):
                if type(d[k]) is not list:
                    raise ValueError("inductive.%s is not a list" % k)
            types = [self._decl(x, "inductive", lineno) for x in d["types"]]
            ctors = [self._decl(x, "ctor", lineno) for x in d["ctors"]]
            recs = [self._decl(x, "rec", lineno) for x in d["recs"]]
            unit = Unit(len(self.units), "ind", ctors, types, recs)
            self.units.append(unit)
            return
        if key not in ("axiom", "def", "opaque", "thm", "quot"):
            raise ValueError("unknown record kind %r" % key)
        c = self._decl(d, key, lineno)
        if key == "quot":
            self._quots.append(c)
        else:
            unit = Unit(len(self.units), "single", [c])
            c.unit = unit
            self.units.append(unit)

    @staticmethod
    def _keys(d, expected, what):
        """INVARIANT: a record has exactly the fields of format 3.1.0.  An
        extra field could be something the kernel cares about that the
        hashes would then ignore; a missing one is a different format."""
        if type(d) is not dict:
            raise ValueError("%s is not an object" % what)
        if d.keys() != expected:
            extra = sorted(set(d) - expected)
            missing = sorted(expected - set(d))
            raise ValueError(
                "%s record does not have the fields of format 3.1.0%s%s"
                % (what, "; unknown: %s" % ", ".join(extra) if extra else "",
                   "; missing: %s" % ", ".join(missing) if missing else ""))

    def _decl(self, d, kind, lineno):
        self._keys(d, DECL_KEYS[kind], kind)

        def nat(k):
            v = d[k]
            if type(v) is not int or v < 0:
                raise ValueError("%s.%s is not a natural" % (kind, k))
            return v

        def boolean(k):
            v = d[k]
            if type(v) is not bool:
                raise ValueError("%s.%s is not a boolean" % (kind, k))
            return v

        def nats(k):
            v = d[k]
            if type(v) is not list:
                raise ValueError("%s.%s is not a list" % (kind, k))
            for x in v:
                if type(x) is not int or x < 0:
                    raise ValueError("%s.%s has a bad entry" % (kind, k))
            return tuple(v)

        # Fields marked "not hashed" below are read and validated, never
        # dropped unseen.  Either the specification excludes them (hints,
        # all of a def/thm/opaque), or they repeat hashed fields and _link
        # checks that they do (isUnsafe of constructors and recursors, all
        # of a block), or they are what format_ndjson.md calls
        # informational: derived by the kernel from the hashed declaration
        # and not consulted when it compares terms (cidx, which repeats the
        # hashed order of `ctors`; numNested, isRec, isReflexive).
        nid = nat("name")
        lparams = nats("levelParams")
        if len(set(lparams)) != len(lparams):
            raise ValueError("levelParams lists a name twice")
        type_ = nat("type")
        value = None
        f = {}
        if kind == "axiom":
            f["isUnsafe"] = boolean("isUnsafe")
        elif kind == "def":
            value = nat("value")
            f["safety"] = d["safety"]
            if f["safety"] not in SAFETIES:
                raise ValueError("unknown def.safety %r" % (f["safety"],))
            h = f["hints"] = d["hints"]               # not hashed
            if not (h == "opaque" or h == "abbrev" or (
                    type(h) is dict and len(h) == 1
                    and type(h.get("regular")) is int
                    and h["regular"] >= 0)):
                raise ValueError("unknown def.hints %r" % (h,))
            f["all"] = nats("all")                    # not hashed
        elif kind == "opaque":
            value = nat("value")
            f["isUnsafe"] = boolean("isUnsafe")
            f["all"] = nats("all")                    # not hashed
        elif kind == "thm":
            value = nat("value")
            f["all"] = nats("all")                    # not hashed
        elif kind == "quot":
            f["kind"] = d["kind"]
            if f["kind"] not in QUOT_KINDS:
                raise ValueError("unknown quot.kind %r" % (f["kind"],))
        elif kind == "inductive":
            f["numParams"] = nat("numParams")
            f["numIndices"] = nat("numIndices")
            f["isUnsafe"] = boolean("isUnsafe")
            f["ctorNames"] = nats("ctors")
            f["all"] = nats("all")                    # checked in _link
            # Informational; shown by `show` only.
            f["numNested"] = nat("numNested")
            f["isRec"] = boolean("isRec")
            f["isReflexive"] = boolean("isReflexive")
        elif kind == "ctor":
            f["numParams"] = nat("numParams")
            f["numFields"] = nat("numFields")
            f["induct"] = nat("induct")
            f["cidx"] = nat("cidx")                   # informational
            f["isUnsafe"] = boolean("isUnsafe")       # checked in _link
        elif kind == "rec":
            for k in ("numParams", "numIndices", "numMotives", "numMinors"):
                f[k] = nat(k)
            f["k"] = boolean("k")
            f["isUnsafe"] = boolean("isUnsafe")       # checked in _link
            f["all"] = nats("all")                    # checked in _link
            rules = []
            if type(d["rules"]) is not list:
                raise ValueError("rec.rules is not a list")
            for r in d["rules"]:
                self._keys(r, RULE_KEYS, "rec rule")
                for k in ("ctor", "nfields", "rhs"):
                    if type(r[k]) is not int or r[k] < 0:
                        raise ValueError("rec rule %s is not a natural" % k)
                rules.append((r["ctor"], r["nfields"], r["rhs"]))
            f["rules"] = rules
        c = Const(nid, kind, lparams, type_, value, f, lineno)
        if nid in self.consts:
            raise Fatal("%s:%d: constant with name id %d is declared twice "
                        "(first at line %d)"
                        % (self.path, lineno, nid, self.consts[nid].line))
        self.consts[nid] = c
        return c

    def _link(self):
        """Checks that need the whole file, and the block structure."""
        n_names = len(self.name_pre)
        n_exprs = len(self.exprs)
        path = self.path

        def need_name(nid, what):
            if not 0 <= nid < n_names:
                raise Fatal("%s: %s refers to undefined name id %d"
                            % (path, what, nid))

        def need_expr(eid, what):
            if not 0 <= eid < n_exprs:
                raise Fatal("%s: %s refers to undefined expression id %d"
                            % (path, what, eid))

        for nid, c in self.consts.items():
            need_name(nid, "a declaration at line %d" % c.line)
            for p in c.lparams:
                need_name(p, "a levelParams list at line %d" % c.line)
            who = "declaration %s (line %d)" % (self.render(nid), c.line)
            need_expr(c.type, who)
            if c.value is not None:
                need_expr(c.value, who)
            if c.kind == "rec":
                for (_, _, rhs) in c.f["rules"]:
                    need_expr(rhs, who)
            for p in c.f.get("all", ()):
                need_name(p, "the `all` list of %s" % who)

        # The quot block: all quot records of the file.
        if self._quots:
            seen = {}
            for c in self._quots:
                k = c.f["kind"]
                if k in seen:
                    raise Fatal("%s: two quot records of kind %s (%s, %s)"
                                % (path, k, self.render(seen[k].nid),
                                   self.render(c.nid)))
                seen[k] = c
                c.pos = ("quot", k)
            members = [seen[k] for k in QUOT_KINDS if k in seen]
            unit = Unit(len(self.units), "quot", members)
            self.units.append(unit)
            for c in members:
                c.unit = unit

        # Inductive blocks.  The position of a constructor is (index of its
        # type in `types`, index in that type's `ctors` list).
        for unit in self.units:
            if unit.kind != "ind":
                continue
            ctors = dict((c.nid, c) for c in unit.members)
            first = unit.types[0] if unit.types else (
                unit.members[0] if unit.members else
                (unit.recs[0] if unit.recs else None))
            where = ("inductive block of %s (line %d)"
                     % (self.render(first.nid), first.line)) if first else \
                "an empty inductive block"
            if not unit.types:
                raise Fatal("%s: %s has no types" % (path, where))
            members = []
            for i, t in enumerate(unit.types):
                t.unit = unit
                t.pos = ("type", i)
                members.append(t)
                clist = []
                for j, cn in enumerate(t.f["ctorNames"]):
                    c = ctors.get(cn)
                    if c is None:
                        raise Fatal("%s: %s: constructor %s of %s is not in "
                                    "the block's ctors"
                                    % (path, where,
                                       self.render(cn) if cn < n_names
                                       else cn, self.render(t.nid)))
                    if c.pos is not None:
                        raise Fatal("%s: %s: constructor %s is listed twice"
                                    % (path, where, self.render(cn)))
                    if c.f["induct"] != t.nid:
                        raise Fatal("%s: %s: constructor %s is listed under "
                                    "%s but its induct field names another "
                                    "type" % (path, where, self.render(cn),
                                              self.render(t.nid)))
                    # isUnsafe of a constructor is not hashed (the
                    # specification's BH does not list it).  That is
                    # sound only because it is determined by a field that
                    # is hashed: check it instead of assuming it.
                    if c.f["isUnsafe"] != t.f["isUnsafe"]:
                        raise Fatal("%s: %s: constructor %s and its type "
                                    "disagree on isUnsafe"
                                    % (path, where, self.render(cn)))
                    c.unit = unit
                    c.pos = ("ctor", i, j)
                    clist.append(c)
                    members.append(c)
                t.f["ctors"] = clist
            for c in ctors.values():
                if c.pos is None:
                    raise Fatal("%s: %s: constructor %s belongs to no type "
                                "of the block"
                                % (path, where, self.render(c.nid)))
            if len(ctors) != len(unit.members):
                raise Fatal("%s: %s: duplicate constructor" % (path, where))
            # Same reasoning for the unhashed `all` lists and the isUnsafe
            # flag of the other types and of the recursors.
            all_ = tuple(t.nid for t in unit.types)
            for x in unit.types + unit.recs:
                if x.f["all"] != all_:
                    raise Fatal("%s: %s: the `all` list of %s is not the "
                                "list of the block's types"
                                % (path, where, self.render(x.nid)))
                if x.f["isUnsafe"] != unit.types[0].f["isUnsafe"]:
                    raise Fatal("%s: %s: %s and %s disagree on isUnsafe"
                                % (path, where, self.render(x.nid),
                                   self.render(unit.types[0].nid)))
            unit.canon = self._canonical_recs(unit)
            for r, rc in enumerate(unit.recs):
                rc.unit = unit
                rc.pos = ("rec", r)
                members.append(rc)
                # A rule's constructor is usually a member of the block,
                # but the auxiliary recursors of a NESTED inductive (rec_1,
                # rec_2, ...) have rules for constructors of the types the
                # block is nested in (List.nil, Array.mk, ...).  Those are
                # ordinary dependencies, hashed by content.
                for (cn, _, _) in rc.f["rules"]:
                    need_name(cn, "a rule of %s" % self.render(rc.nid))
            unit.members = members

    def _canonical_recs(self, unit):
        """Put ``unit.recs`` in an order that does not depend on how the
        names hash.  Returns False if that is not possible.

        `types`, each type's `ctors` and each recursor's `rules` are
        written in declaration order, but lean4export collects the
        recursors of a block in a NameSet and writes them in that set's
        iteration order, which follows Name.hash (the real exports list
        Lean.Syntax.rec_2, Lean.Syntax.rec, Lean.Syntax.rec_1).  RH and the
        positional form of a recursor reference use the index in this
        list, so with the file's order the same block under other names,
        or written by a Lean with another name hash, could get another
        hash (a spurious "different").

        The order used here is the kernel's own: the recursor
        `<type>.rec` of every type in the order of `types`, then the
        auxiliary recursors of a nested block, which the kernel names
        `<first type>.rec_1`, `<first type>.rec_2`, ...  It refers to names
        only relative to the block's own types, so it is stable under
        renaming.  Any fixed order would be sound: an order that differs
        between two files can only make equal blocks look different."""
        recs = unit.recs
        if len(recs) < 2 or self.spec_literal:
            # spec_literal: "for each recursor in the order of `recs`".
            return True
        pre, comp = self.name_pre, self.name_comp
        main = dict((t.nid, i) for i, t in enumerate(unit.types))
        first = unit.types[0].nid
        keyed = []
        for rc in recs:
            if not 0 < rc.nid < len(pre):
                return False
            p, c = pre[rc.nid], comp[rc.nid]
            if c == "rec" and p in main:
                key = (0, main[p])
            elif p == first and type(c) is str and c.startswith("rec_") \
                    and c[4:].isdigit() and c[4:].isascii() \
                    and str(int(c[4:])) == c[4:] and int(c[4:]) >= 1:
                key = (1, int(c[4:]))
            else:
                return False
            keyed.append((key, rc))
        if len(set(k for k, _ in keyed)) != len(keyed):
            return False
        keyed.sort(key=lambda kr: kr[0])
        unit.recs = [rc for _, rc in keyed]
        return True

    # ------------------------------------------------------------------
    # dependencies and closure

    def unit_roots(self, unit):
        """The expressions that define the meaning of a unit (spec section
        'Semantic dependencies'): a theorem's value is NOT among them."""
        roots = []
        for c in unit.members:
            roots.append(c.type)
            if c.kind in ("def", "opaque"):
                roots.append(c.value)
            elif c.kind == "rec":
                for (_, _, rhs) in c.f["rules"]:
                    roots.append(rhs)
        return roots

    def collect_refs(self, roots, who=None):
        """Name ids of all constants referenced by ``const`` nodes and by
        the ``typeName`` of ``proj`` nodes below ``roots``, and of the
        support constants of the literals below ``roots`` (see
        LITERAL_SUPPORT)."""
        exprs = self.exprs
        if self._mark is None:
            self._mark = [0] * len(exprs)
        mark = self._mark
        self._mark_serial += 1
        s = self._mark_serial
        out = set()
        lits = set()
        stack = list(roots)
        push = stack.append
        pop = stack.pop
        while stack:
            e = pop()
            if mark[e] == s:
                continue
            mark[e] = s
            node = exprs[e]
            t = node[0]
            if t == APP:
                x = node[1]
                if mark[x] != s:
                    push(x)
                x = node[2]
                if mark[x] != s:
                    push(x)
            elif t == CONST:
                out.add(node[1])
            elif t == PI or t == LAM:
                push(node[1])
                push(node[2])
            elif t == LET:
                push(node[1])
                push(node[2])
                push(node[3])
            elif t == PROJ:
                out.add(node[1])
                push(node[3])
            elif t == MDATA:
                push(node[1])
            elif t == NAT:
                lits.add("natVal")
            elif t == STR:
                lits.add("strVal")
            # BVAR, SORT: no references
        for lit in lits:
            for rendered in self.lit_support[lit]:
                out.add(self.lit_nid(rendered, who))
                self.lit_used.add(rendered)
        return out

    def unit_label(self, unit):
        c = unit.members[0]
        if unit.kind == "single":
            return self.render(c.nid)
        return "%s (%s block)" % (self.render(c.nid),
                                  "inductive" if unit.kind == "ind"
                                  else "quot")

    def _unit_deps(self, unit):
        if not unit.canon:
            raise Fatal(
                "%s: the recursors of the %s cannot be put in a canonical "
                "order: expected <type>.rec for each of its types and "
                "<first type>.rec_<k> for auxiliary recursors, found %s"
                % (self.path, self.unit_label(unit),
                   ", ".join(self.render(r.nid) for r in unit.recs)))
        deps = {}
        refs = self.collect_refs(self.unit_roots(unit),
                                 self.unit_label(unit))
        for c in unit.members:
            if c.kind == "rec":
                for (cn, _, _) in c.f["rules"]:
                    refs.add(cn)
        for nid in refs:
            c = self.consts.get(nid)
            if c is None:
                raise Fatal("%s: missing dependency: %s is referenced by %s "
                            "but is not declared in the file"
                            % (self.path, self.render(nid),
                               self.unit_label(unit)))
            u = c.unit
            if u is unit:
                if unit.kind == "single":
                    raise Fatal("%s: dependency cycle outside an inductive "
                                "or quot block: %s -> %s"
                                % (self.path, self.render(nid),
                                   self.render(nid)))
                continue  # references inside a block are positional
            deps[u.serial] = u
        return [deps[k] for k in sorted(deps)]

    def closure(self, root):
        """Units of SC(root) in dependency order (dependencies first).

        Members of a block depend on each other by definition, so a block is
        in the closure as a whole.  A cycle among units is an error."""
        order = []
        ru = root.unit
        ru.state = 1
        ru.deps = self._unit_deps(ru)
        path = [ru]
        iters = [iter(ru.deps)]
        while path:
            u = path[-1]
            for v in iters[-1]:
                if v.state == 0:
                    v.state = 1
                    v.deps = self._unit_deps(v)
                    path.append(v)
                    iters.append(iter(v.deps))
                    break
                if v.state == 1:
                    cyc = path[path.index(v):] + [v]
                    raise Fatal("%s: dependency cycle outside an inductive "
                                "or quot block: %s"
                                % (self.path, " -> ".join(
                                    self.unit_label(x) for x in cyc)))
            else:
                u.state = 2
                order.append(u)
                path.pop()
                iters.pop()
        return order

    # ------------------------------------------------------------------
    # hashing

    def level_map(self, ctx):
        m = self._lmaps.get(ctx)
        if m is None:
            m = self._lmaps[ctx] = _LevelMap(self, ctx)
        return m

    def hash_expr(self, root, pm, lm, refb):
        """Hash of expression ``root`` (CH or NH, depending on the pass
        that ``pm`` and ``refb`` belong to).

        pm    param-set id -> memo table for the levelParams list in force
              (a _TableMap, or a _FlatTableMap for the self check)
        lm    level id -> level hash for the same levelParams list
        refb  name id -> encoded constant reference (a _RefMap)

        Binder names, binder info and letE.nondep never enter the hash;
        mdata is transparent.  Iterative post-order walk: a node is hashed
        once all its children are in the memo.
        """
        exprs = self.exprs
        eps = self.eps
        h = pm[eps[root]].get(root)
        if h is not None:
            return h
        blake = hashlib.blake2b
        ds = DIGEST
        plain_literals = self.spec_literal
        stack = [root]
        push = stack.append
        pop = stack.pop
        while stack:
            e = stack[-1]
            node = exprs[e]
            t = node[0]
            if t == APP:
                f = node[1]
                a = node[2]
                hf = pm[eps[f]].get(f)
                ha = pm[eps[a]].get(a)
                if hf is None:
                    push(f)
                    if ha is None:
                        push(a)
                    continue
                if ha is None:
                    push(a)
                    continue
                data = b"A" + hf + ha
            elif t == CONST:
                us = node[2]
                if us:
                    data = b"C" + refb[node[1]] + \
                        b"".join([lm[u] for u in us])
                else:
                    data = b"C" + refb[node[1]]
            elif t == PI or t == LAM:
                f = node[1]
                a = node[2]
                hf = pm[eps[f]].get(f)
                ha = pm[eps[a]].get(a)
                if hf is None or ha is None:
                    if hf is None:
                        push(f)
                    if ha is None:
                        push(a)
                    continue
                data = (b"P" if t == PI else b"F") + hf + ha
            elif t == BVAR:
                data = b"B%d" % node[1]
            elif t == SORT:
                data = b"S" + lm[node[1]]
            elif t == LET:
                x1 = node[1]
                x2 = node[2]
                x3 = node[3]
                h1 = pm[eps[x1]].get(x1)
                h2 = pm[eps[x2]].get(x2)
                h3 = pm[eps[x3]].get(x3)
                if h1 is None or h2 is None or h3 is None:
                    if h1 is None:
                        push(x1)
                    if h2 is None:
                        push(x2)
                    if h3 is None:
                        push(x3)
                    continue
                data = b"Z" + h1 + h2 + h3
            elif t == PROJ:
                s = node[3]
                hs = pm[eps[s]].get(s)
                if hs is None:
                    push(s)
                    continue
                # ref is length-prefixed and hs has a fixed size, so the
                # trailing decimal index cannot be confused with them.
                data = b"J" + refb[node[1]] + hs + b"%d" % node[2]
            elif t == NAT:
                # A literal refers to its support constants (see
                # LITERAL_SUPPORT).  The references are length-prefixed,
                # so the payload after them cannot be confused with them.
                # With spec_literal a literal is hashed structurally and
                # refers to nothing.
                if plain_literals:
                    data = b"N" + node[1].encode("ascii")
                else:
                    data = b"N" + refb[self.lit_nid("Nat")] + \
                        node[1].encode("ascii")
            elif t == STR:
                if plain_literals:
                    data = b"X" + node[1].encode("utf-8", "surrogatepass")
                else:
                    data = b"X" + refb[self.lit_nid("String.ofList")] + \
                        refb[self.lit_nid("Char.ofNat")] + \
                        node[1].encode("utf-8", "surrogatepass")
            elif t == MDATA:
                c = node[1]
                hc = pm[eps[c]].get(c)
                if hc is None:
                    push(c)
                    continue
                pm[eps[e]][e] = hc   # transparent
                pop()
                continue
            else:
                raise Fatal("%s: internal error: unknown expression tag"
                            % self.path)
            pm[eps[e]][e] = blake(data, digest_size=ds).digest()
            pop()
        return pm[eps[root]][root]

    def hash_unit(self, unit, isolated=False, ps=None):
        """Hashes of the members of ``unit`` as {name id: hash}, in pass
        ``ps`` (default: the content pass, i.e. CH).

        With ``isolated`` (the self check) no memo is shared with any
        other declaration or levelParams list, which is trivially sound;
        the result must equal the memoised one.
        """
        if ps is None:
            ps = self._content
        tok = ps.tok
        if unit.kind == "single":
            c = unit.members[0]
            lm = self.level_map(c.lparams)
            pm = _FlatTableMap() if isolated else ps.table_map(c.lparams)
            refb = ps.refs
            n = len(c.lparams)
            th = self.hash_expr(c.type, pm, lm, refb)
            # In the nominal pass a generative constant carries its token
            # (two extra parts, so the encoding stays injective).
            if tok is None or c.kind not in ("axiom", "opaque"):
                name = ()
            else:
                name = ("name", tok[c.nid])
            if c.kind == "axiom":
                h = henc("axiom", n, th, c.f["isUnsafe"], *name)
            elif c.kind == "def":
                vh = self.hash_expr(c.value, pm, lm, refb)
                h = henc("def", n, th, vh, c.f["safety"])
            elif c.kind == "opaque":
                vh = self.hash_expr(c.value, pm, lm, refb)
                h = henc("opaque", n, th, vh, c.f["isUnsafe"], *name)
            elif c.kind == "thm":
                h = henc("thm", n, th)   # the proof is not hashed
            else:
                raise Fatal("internal error: bad single unit kind")
            return {c.nid: h}

        # Blocks.  INVARIANT: inside a block, references to its members are
        # positional, so the hash of an expression here is NOT the hash the
        # same expression id has elsewhere.  The memo tables used for a
        # block therefore live in a registry that is private to this call.
        registry = {}
        tmaps = {}

        def ctxmaps(ctx):
            pm = tmaps.get(ctx)
            if pm is None:
                pm = tmaps[ctx] = (_FlatTableMap() if isolated
                                   else _TableMap(self, ctx, registry))
            return pm, self.level_map(ctx)

        if unit.kind == "quot":
            # The specification gives CH(quot c) = (quot, kind, n, type)
            # per constant, but it also makes the four quot constants one
            # block in which "each depends on the other three", allows
            # cycles inside that block, and does not say how a reference
            # from one quot constant to another is hashed (the positional
            # form is defined for inductive blocks only).  Of the possible
            # readings this is the finest one: references inside the block
            # are positional (by kind) and every member's hash includes
            # the digest QH of all four declarations.  It can only make
            # two quot constants differ that a per-constant reading would
            # call equal (for instance Quot itself when only the type of
            # Quot.ind changed), never the reverse.  It is also what the
            # kernel's view suggests: what Quot means is fixed by lift and
            # ind, as the meaning of an inductive type is by its recursor.
            if self.spec_literal:
                return self._hash_quot_literal(unit, ctxmaps, ps)
            preset = {}
            for c in unit.members:
                preset[c.nid] = _ref(b"Q" + c.f["kind"].encode("ascii"))
            refb = _RefMap(self, ps.ch, preset)
            parts = ["QH", len(unit.members)]
            own = []
            for c in unit.members:   # fixed order: type, ctor, lift, ind
                pm, lm = ctxmaps(c.lparams)
                th = self.hash_expr(c.type, pm, lm, refb)
                own.append(th)
                parts += [c.f["kind"], len(c.lparams), th]
                if tok is not None:
                    parts.append(tok[c.nid])
            qh = henc(*parts)
            out = {}
            for c, th in zip(unit.members, own):
                out[c.nid] = henc("quot", c.f["kind"], len(c.lparams), th, qh)
            return out

        preset = {}
        for c in unit.members:
            p = c.pos
            if p[0] == "type":
                preset[c.nid] = _ref(b"T%d" % p[1])
            elif p[0] == "ctor":
                preset[c.nid] = _ref(b"K%d.%d" % (p[1], p[2]))
            else:
                preset[c.nid] = _ref(b"R%d" % p[1])
        refb = _RefMap(self, ps.ch, preset)
        bparts = ["BH", len(unit.types)]
        for t in unit.types:
            pm, lm = ctxmaps(t.lparams)
            bparts += [len(t.lparams),
                       self.hash_expr(t.type, pm, lm, refb),
                       t.f["numParams"], t.f["numIndices"], t.f["isUnsafe"],
                       len(t.f["ctors"])]
            for c in t.f["ctors"]:
                pm, lm = ctxmaps(c.lparams)
                bparts += [len(c.lparams),
                           self.hash_expr(c.type, pm, lm, refb),
                           c.f["numParams"], c.f["numFields"]]
        bh = henc(*bparts)
        rparts = ["RH", len(unit.recs)]
        for rc in unit.recs:     # canonical order, see _canonical_recs
            pm, lm = ctxmaps(rc.lparams)
            rparts += [len(rc.lparams),
                       self.hash_expr(rc.type, pm, lm, refb),
                       rc.f["numParams"], rc.f["numIndices"],
                       rc.f["numMotives"], rc.f["numMinors"], rc.f["k"],
                       len(rc.f["rules"])]
            for (cn, nfields, rhs) in rc.f["rules"]:
                # refb[cn] is the positional form for a constructor of this
                # block and the content hash for a foreign one.
                rparts += [refb[cn], nfields,
                           self.hash_expr(rhs, pm, lm, refb)]
        rh = henc(*rparts)
        if tok is None:
            names = ()
        else:
            names = (henc("names", *[tok[c.nid] for c in unit.members]),)
        out = {}
        for c in unit.members:
            out[c.nid] = henc("ind", bh, rh, *(names + c.pos))
        return out

    def _hash_quot_literal(self, unit, ctxmaps, ps):
        """The quot block under spec_literal: CH(c) = (quot, kind, n,
        type) for every quot constant on its own, a reference to another
        quot constant being hashed like any reference, by that constant's
        CH.  That needs the references among the four to be acyclic (they
        are: Quot.mk mentions Quot, lift and ind mention both); the
        members are hashed in the order that the references impose, and a
        cycle is an error."""
        mine = dict((c.nid, c) for c in unit.members)
        need = {}
        for c in unit.members:
            refs = self.collect_refs([c.type], self.render(c.nid))
            need[c.nid] = [n for n in refs if n in mine]
        refb = _RefMap(self, ps.ch)
        out = {}
        todo = list(unit.members)   # type, ctor, lift, ind
        while todo:
            rest = []
            for c in todo:
                if any(n not in out for n in need[c.nid]):
                    rest.append(c)
                    continue
                pm, lm = ctxmaps(c.lparams)
                th = self.hash_expr(c.type, pm, lm, refb)
                h = henc("quot", c.f["kind"], len(c.lparams), th)
                out[c.nid] = h
                # From here on a reference to c is its hash.  No memo
                # entry can be stale: an expression that mentions c was
                # not hashable before this point.
                refb[c.nid] = _ref(b"G" + h)
            if len(rest) == len(todo):
                raise Fatal("%s: dependency cycle among the quot constants: "
                            "%s" % (self.path, ", ".join(
                                self.render(c.nid) for c in rest)))
            todo = rest
        return out

    def hash_closure(self, order, self_check=False, ps=None):
        """Fill the hash table of pass ``ps`` (default: self.ch, the
        content pass) for the units of ``order`` (dependencies first).
        Returns the seconds spent in the self check (0.0 without it)."""
        if ps is None:
            ps = self._content
        clock = time.perf_counter
        spent = 0.0
        for unit in order:
            got = self.hash_unit(unit, False, ps)
            if self_check:
                t0 = clock()
                again = self.hash_unit(unit, True, ps)
                spent += clock() - t0
                if again != got:
                    raise Fatal("%s: self-check failed for %s: the memoised "
                                "and the memo-free %s hashes differ"
                                % (self.path, self.unit_label(unit),
                                   "content" if ps.tok is None
                                   else "nominal"))
            ps.ch.update(got)
        return spent

    def hash_nominal(self, order, tok, self_check=False):
        """Fill self.nh, the nominal hashes, for the units of ``order``.
        ``tok`` maps the name id of every generative constant of the
        closure to its token (Differ._mates)."""
        ps = _Pass(self, tok)
        spent = self.hash_closure(order, self_check, ps)
        self.nh = ps.ch
        return spent

    # ------------------------------------------------------------------
    # impact and minimal

    def impact_minimal(self, order, changed):
        """For the changed constants (a set of name ids) of this side:
        {name id: (impact, minimal, minimal_blockwise)}.

        impact(c)  = number of closure constants that depend on c
                     transitively, not counting c.  The other members of
                     c's own block do depend on c and are counted.
        minimal(c) = the specification's definition, read literally: no
                     transitive dependency of c is changed.  The members
                     of a block depend on each other and are changed
                     together, so a changed member of a block with more
                     than one member is never minimal.
        minimal_blockwise(c) = no constant that c depends on transitively,
                     OUTSIDE c's own block, is changed.  This is the useful
                     notion for finding root causes (it is what the summary
                     lists); it is reported under "beyond_spec" because it
                     is not the specification's.

        Memory: one bitset of dependents is alive per unit that still
        waits for a dependent to be processed, and it is dropped as soon
        as its unit is done.  Bits are numbered from the root down, so a
        set of dependents is as short as the position of its unit allows.
        """
        if not changed:
            return {}          # nothing to report: skip the bitsets
        below = {}
        for u in order:   # dependencies first
            b = False
            for v in u.deps:
                if below[v.serial] or any(c.nid in changed
                                          for c in v.members):
                    b = True
                    break
            below[u.serial] = b
        out = {}
        bit = 0
        # Dependents first: when u is reached, every unit that depends on
        # it has already added itself, so u.dependents is complete.
        for u in reversed(order):
            d = u.dependents
            u.dependents = 0   # free the bitset now
            hit = [c for c in u.members if c.nid in changed]
            if hit:
                base = _bit_count(d) + len(u.members) - 1
                outside = not below[u.serial]
                # Literal reading: the other changed members of the block
                # are changed dependencies of c.
                literal = outside and len(hit) == 1
                for c in hit:
                    out[c.nid] = (base, literal, outside)
            m = 0
            for _ in u.members:
                m |= 1 << bit
                bit += 1
            d |= m
            for v in u.deps:
                v.dependents |= d
        return out

    # ------------------------------------------------------------------
    # printing (show)

    def level_str(self, lid, max_nodes=200):
        """A level as text.  Levels are stored as a DAG and printed as a
        tree, which can be exponentially larger, so at most ``max_nodes``
        nodes are printed and the rest shows as '...'."""
        levels = self.levels
        out = []
        budget = max_nodes
        stack = [lid]
        while stack:
            it = stack.pop()
            if type(it) is str:
                out.append(it)
                continue
            if budget <= 0:
                out.append("...")
                continue
            budget -= 1
            k = 0
            node = levels[it]
            while node[0] == L_SUCC:
                k += 1
                node = levels[node[1]]
            t = node[0]
            if t == L_ZERO:
                out.append(str(k))
            elif t == L_PARAM:
                out.append(self.render(node[1]) + ("+%d" % k if k else ""))
            else:
                tail = ")" + ("+%d" % k if k else "")
                stack.append(tail)
                stack.append(node[2])
                stack.append(" ")
                stack.append(node[1])
                stack.append("(max " if t == L_MAX else "(imax ")
        return "".join(out)

    def sexpr(self, root, max_nodes):
        """Prefix form of an expression, as a tree, cut after max_nodes
        nodes (every subterm that is cut prints as '...')."""
        exprs = self.exprs
        out = []
        budget = max_nodes
        cut = False
        stack = [root]
        while stack:
            it = stack.pop()
            if type(it) is str:
                out.append(it)
                continue
            if budget <= 0:
                out.append("...")
                cut = True
                continue
            budget -= 1
            node = exprs[it]
            t = node[0]
            if t == APP:
                args = []
                e = it
                while exprs[e][0] == APP:
                    args.append(exprs[e][2])
                    e = exprs[e][1]
                items = ["(", e]
                for a in reversed(args):
                    items.append(" ")
                    items.append(a)
                items.append(")")
                stack.extend(reversed(items))
            elif t == CONST:
                s = self.render(node[1])
                if node[2]:
                    s += ".{" + ", ".join(self.level_str(u)
                                          for u in node[2]) + "}"
                out.append(s)
            elif t == PI or t == LAM:
                lb, rb = (("(", ")"), ("{", "}"), ("{{", "}}"),
                          ("[", "]"))[node[4]]
                items = ["(pi " if t == PI else "(lam ",
                         lb + self.render(node[3]) + " : ", node[1],
                         rb + " ", node[2], ")"]
                stack.extend(reversed(items))
            elif t == BVAR:
                out.append("#%d" % node[1])
            elif t == SORT:
                out.append("(Sort %s)" % self.level_str(node[1]))
            elif t == LET:
                items = ["(let (" + self.render(node[4]) + " : ", node[1],
                         " := ", node[2], ") ", node[3], ")"]
                stack.extend(reversed(items))
            elif t == PROJ:
                items = ["(proj %s %d " % (self.render(node[1]), node[2]),
                         node[3], ")"]
                stack.extend(reversed(items))
            elif t == NAT:
                out.append(node[1])
            elif t == STR:
                out.append(json.dumps(node[1]))
            elif t == MDATA:
                items = ["(mdata ", node[1], ")"]
                stack.extend(reversed(items))
        s = "".join(out)
        if cut:
            s += "\n      [cut after %d nodes]" % max_nodes
        return s


# ----------------------------------------------------------------------
# shallow equality and classification

class Differ(object):
    """Classification of two closures.  ``A`` is always the OLD side and
    ``B`` the NEW side.  Both must have their name-free content hashes
    (CH) computed; the constructor adds the nominal hashes (NH)."""

    def __init__(self, A, order_a, B, order_b, self_check=False,
                 spec_literal=False):
        self.A = A
        self.B = B
        if bool(spec_literal) != A.spec_literal or \
                bool(spec_literal) != B.spec_literal:
            raise Fatal("internal error: the two exports and the "
                        "comparison must agree on spec_literal")
        self.spec_literal = bool(spec_literal)
        self.order_a = order_a
        self.order_b = order_b
        self.names_a = self._names(A, order_a)   # rendered -> Const
        self.names_b = self._names(B, order_b)
        # Same rendered name on both sides: old name id -> new name id.
        self.xmap = {}
        for name, ca in self.names_a.items():
            cb = self.names_b.get(name)
            if cb is not None:
                self.xmap[ca.nid] = cb.nid
        self._unit_eq = {}
        self._lvl_known = {}
        self.ambiguous = []      # filled by _mates
        if self.spec_literal:
            # The letter of the specification: every verdict on CH, no
            # tokens, no nominal hashes.
            self.tok_a = self.tok_b = None
            self.self_check_seconds = 0.0
            self.vh_a, self.vh_b = A.ch, B.ch
        else:
            self.tok_a, self.tok_b = self._mates()
            self.self_check_seconds = (
                A.hash_nominal(order_a, self.tok_a, self_check)
                + B.hash_nominal(order_b, self.tok_b, self_check))
            # vh: the hashes on which the verdicts rest.
            self.vh_a, self.vh_b = A.nh, B.nh

    @staticmethod
    def _names(ex, order):
        """INVARIANT: within one closure the rendered name identifies the
        constant; otherwise 'same name' would be ambiguous."""
        out = {}
        for u in order:
            for c in u.members:
                name = ex.render(c.nid)
                if name in out:
                    raise Fatal("%s: two different constants of the closure "
                                "render to the same name %s"
                                % (ex.path, name))
                out[name] = c
        return out

    def _mates(self):
        """The tokens that the nominal hash mixes into the generative
        constants of the two closures: ({old name id: token},
        {new name id: token}).

        INVARIANT (no false "identical" through look-alikes).  CH cannot
        tell two generative constants of equal content apart, so "equal
        CH" may pair old `Add` with new `Mul`, or the two arguments of
        `P a b` with those of `P a a`.  The token of a generative constant
        is its rendered name, so that NH can: equal NH requires equal
        tokens all the way down.

        Names alone would make every real rename a difference, so an OLD
        constant takes the name of its NEW partner as its token when the
        two units (single constants or whole blocks, members paired by
        position) are "mates":

          * they have the same shape, and every pair of members either has
            the same name or is a fresh rename: the old name is not
            declared anywhere in the NEW FILE and the new name is not
            declared anywhere in the OLD FILE (a name that still exists on
            the other side was not renamed, something else took its
            place); and
          * the pairing is unambiguous: either some pair of members has
            the same name (then the block is the same block, and only
            other members were renamed, such as a private constructor),
            or no member has, the CH are equal, and neither unit has a
            second candidate of that kind.

        Tokens are therefore injective on each side (a partner's name is
        new to the old file), so equal NH pairs the generative constants
        of the two closures one to one, with equal names except for fresh
        renames.  Whatever this function does, a wrong choice can only
        make NH differ where it could be equal; and Differ.audit checks
        the one-to-one property again, from the names, on the pairs that
        NH actually identifies.

        This goes beyond the specification, which compares by CH alone.
        Units with several candidates (two look-alike constants renamed in
        the same run) stay unmatched and are listed in self.ambiguous:
        they are reported as changed, which is the safe direction."""
        A, B = self.A, self.B
        ra, rb = A.render, B.render
        gen_a = [u for u in self.order_a if is_generative(u)]
        gen_b = [u for u in self.order_b if is_generative(u)]
        tok_a = dict((c.nid, ra(c.nid)) for u in gen_a for c in u.members)
        tok_b = dict((c.nid, rb(c.nid)) for u in gen_b for c in u.members)

        def compatible(ua, ub):
            """Number of member pairs with the same name, or -1 if the
            two units cannot be mates."""
            if unit_shape(ua) != unit_shape(ub):
                return -1
            same = 0
            for x, y in zip(ua.members, ub.members):
                nx, ny = ra(x.nid), rb(y.nid)
                if nx == ny:
                    same += 1
                elif B.declares(nx) or A.declares(ny):
                    return -1
            return same

        by_ch = {}
        for u in gen_b:
            by_ch.setdefault(B.ch[u.members[0].nid], []).append(u)
        mates = {}     # old unit serial -> new unit
        cand_a = {}    # old unit serial -> [new units], renamed as a whole
        cand_b = {}    # new unit serial -> [old units]
        for ua in gen_a:
            named = {}
            for x in ua.members:
                y = self.names_b.get(ra(x.nid))
                if y is not None:
                    named[y.unit.serial] = y.unit
            if named:
                # Some name of ua lives on in the new closure: the unit
                # that carries it is the only possible mate.
                if len(named) == 1:
                    (ub,) = named.values()
                    if is_generative(ub) and compatible(ua, ub) > 0:
                        mates[ua.serial] = ub
                continue
            for ub in by_ch.get(A.ch[ua.members[0].nid], ()):
                if compatible(ua, ub) == 0:
                    cand_a.setdefault(ua.serial, []).append(ub)
                    cand_b.setdefault(ub.serial, []).append(ua)
        unclear = {}
        for ua in gen_a:
            cs = cand_a.get(ua.serial)
            if not cs:
                continue
            if len(cs) == 1 and len(cand_b[cs[0].serial]) == 1:
                mates[ua.serial] = cs[0]
            else:
                g = unclear.setdefault(A.ch[ua.members[0].nid],
                                       (set(), set()))
                g[0].add(ra(ua.members[0].nid))
                g[1].update(rb(ub.members[0].nid) for ub in cs)
        self.ambiguous = sorted(
            ({"old": sorted(g[0]), "new": sorted(g[1])}
             for g in unclear.values()), key=lambda g: g["old"])
        for ua in gen_a:
            ub = mates.get(ua.serial)
            if ub is not None:
                for x, y in zip(ua.members, ub.members):
                    tok_a[x.nid] = rb(y.nid)
        return tok_a, tok_b

    def _level_eq(self, x, y, posa, posb, known):
        """Structural equality of an old and a new level, level parameters
        compared by their position in the two levelParams lists (``posa``
        and ``posb`` map a parameter's name id to its position).  Levels
        are not normalised.  ``known`` caches results for this pair of
        levelParams lists.  Nothing here uses the level hashes."""
        nl = len(self.B.levels)
        top = x * nl + y
        r = known.get(top)
        if r is not None:
            return r
        LA = self.A.levels
        LB = self.B.levels
        seen = set()
        stack = [x, y]
        ok = True
        while stack:
            b = stack.pop()
            a = stack.pop()
            k = a * nl + b
            if k in seen:
                continue
            r = known.get(k)
            if r is not None:
                if r:
                    continue
                ok = False
                break
            seen.add(k)
            na = LA[a]
            nb = LB[b]
            t = na[0]
            if t != nb[0]:
                ok = False
                break
            if t == L_PARAM:
                pa = posa.get(na[1])
                pb = posb.get(nb[1])
                if pa is None or pb is None:
                    raise Fatal("internal error: a level parameter that is "
                                "not in levelParams reached the comparison")
                if pa != pb:
                    ok = False
                    break
            elif t == L_SUCC:
                stack.append(na[1])
                stack.append(nb[1])
            elif t != L_ZERO:
                stack.append(na[1])
                stack.append(nb[1])
                stack.append(na[2])
                stack.append(nb[2])
        if ok:
            for k in seen:   # every pair visited was found equal
                known[k] = True
        else:
            known[top] = False
        return ok

    def _expr_eq(self, ea, eb, posa, posb, known, seen, refeq):
        """Structural equality of an old and a new expression, with the
        same ignored fields as the hashes (binder names and info,
        letE.nondep, mdata) and levels compared structurally with level
        parameters by position (see _level_eq for ``posa``, ``posb``,
        ``known``).  ``refeq(x, y)`` decides whether a reference to the
        old constant x matches a reference to the new constant y; a
        literal counts as a reference to its support constants, as it
        does for the hashes.

        This walks the two terms side by side and uses neither the
        expression memo nor the level hashes of the hashing code.

        ``seen`` holds pairs already pushed for THIS pair of levelParams
        lists, this unit pair and this ``refeq``; it is sound because the
        first mismatch aborts the whole comparison."""
        EA = self.A.exprs
        EB = self.B.exprs
        nb = len(EB)
        nl = len(self.B.levels)
        leq = self._level_eq
        stack = [ea, eb]
        push = stack.append
        pop = stack.pop
        while stack:
            y = pop()
            x = pop()
            key = x * nb + y
            if key in seen:
                continue
            seen.add(key)
            na = EA[x]
            ta = na[0]
            while ta == MDATA:
                na = EA[na[1]]
                ta = na[0]
            nn = EB[y]
            tb = nn[0]
            while tb == MDATA:
                nn = EB[nn[1]]
                tb = nn[0]
            if ta != tb:
                return False
            if ta == APP:
                push(na[1])
                push(nn[1])
                push(na[2])
                push(nn[2])
            elif ta == CONST:
                if not refeq(na[1], nn[1]):
                    return False
                ua = na[2]
                ub = nn[2]
                if len(ua) != len(ub):
                    return False
                for i in range(len(ua)):
                    if not known.get(ua[i] * nl + ub[i]) and \
                            not leq(ua[i], ub[i], posa, posb, known):
                        return False
            elif ta == PI or ta == LAM:
                push(na[1])
                push(nn[1])
                push(na[2])
                push(nn[2])
            elif ta == BVAR:
                if na[1] != nn[1]:
                    return False
            elif ta == SORT:
                if not leq(na[1], nn[1], posa, posb, known):
                    return False
            elif ta == LET:
                push(na[1])
                push(nn[1])
                push(na[2])
                push(nn[2])
                push(na[3])
                push(nn[3])
            elif ta == PROJ:
                if not refeq(na[1], nn[1]):
                    return False
                if na[2] != nn[2]:
                    return False
                push(na[3])
                push(nn[3])
            else:  # NAT, STR
                if na[1] != nn[1]:
                    return False
                for r in self.A.lit_support["natVal" if ta == NAT
                                            else "strVal"]:
                    if not refeq(self.A.lit_nid(r), self.B.lit_nid(r)):
                        return False
        return True

    def _units_eq(self, ua, ub, mode):
        """Compare an old and a new unit field by field (the fields that
        enter BH/RH or the declaration hash).

        mode "shallow" is the specification's SHALLOW-EQUAL on nominal
        hashes: a reference x/y matches iff the rendered names agree or
        the NH agree.

        mode "nominal" is equality as NH defines it, decided without the
        expression hashes: a reference matches iff the NH agree.

        mode "content" is the same for CH, the name-free content hash.

        The last two are used by ``audit``.

        mode "shallow-content" is the specification's SHALLOW-EQUAL on
        CH, to the letter (names agree or CH agree, no tokens); it is
        used with spec_literal only.

        References between members of the two units themselves are
        compared BY POSITION in all three modes, exactly as the hashes
        treat them.  For "shallow" the specification is ambiguous: it asks
        for structural equality "exactly as for CH", which is positional
        for these references, and then says a reference counts as equal
        iff names or hashes agree, which never holds for a constructor
        that was renamed in a block whose dependencies changed.  The
        positional reading is used alone (a pair of members at different
        positions never matches, not even with equal names), which is the
        strictest reading under which a block that only had a constructor
        renamed and a dependency changed has "the same body".

        In the two NH modes the tokens of the members of a generative unit
        must agree as well, as they do for NH.  The specification lists no
        names among the fields of a block; requiring them can only turn a
        `derived` into a `root` (a block whose constructor took a name
        that still means something else on the other side has changed
        itself)."""
        if ua.kind != ub.kind:
            return False
        A = self.A
        B = self.B
        ca_of = A.consts
        cb_of = B.consts
        if mode in ("content", "shallow-content"):
            ha, hb = A.ch, B.ch
        else:
            ha, hb = A.nh, B.nh
        if mode in ("shallow", "shallow-content"):
            xget = self.xmap.get

            def refeq(p, q):
                x = ca_of[p]
                y = cb_of[q]
                if x.unit is ua or y.unit is ub:
                    return x.unit is ua and y.unit is ub and x.pos == y.pos
                return xget(p) == q or ha[p] == hb[q]
        else:
            def refeq(p, q):
                x = ca_of[p]
                y = cb_of[q]
                if x.unit is ua or y.unit is ub:
                    return x.unit is ua and y.unit is ub and x.pos == y.pos
                return ha[p] == hb[q]
        todo = []   # (expr old, expr new, levelParams old, levelParams new)

        def pair(ca, cb, fields):
            """Scalar part of one declaration; False on mismatch."""
            if ca.kind != cb.kind or len(ca.lparams) != len(cb.lparams):
                return False
            for k in fields:
                if ca.f[k] != cb.f[k]:
                    return False
            todo.append((ca.type, cb.type, ca.lparams, cb.lparams))
            return True

        if ua.kind == "single":
            ca = ua.members[0]
            cb = ub.members[0]
            fields = {"axiom": ("isUnsafe",), "def": ("safety",),
                      "opaque": ("isUnsafe",), "thm": ()}.get(ca.kind)
            if fields is None or not pair(ca, cb, fields):
                return False
            if ca.kind in ("def", "opaque"):
                todo.append((ca.value, cb.value, ca.lparams, cb.lparams))
        elif ua.kind == "quot":
            if len(ua.members) != len(ub.members):
                return False
            for ca, cb in zip(ua.members, ub.members):
                if not pair(ca, cb, ("kind",)):
                    return False
        else:
            if len(ua.types) != len(ub.types) or \
                    len(ua.recs) != len(ub.recs):
                return False
            for ta, tb in zip(ua.types, ub.types):
                if not pair(ta, tb, ("numParams", "numIndices", "isUnsafe")):
                    return False
                if len(ta.f["ctors"]) != len(tb.f["ctors"]):
                    return False
                for ca, cb in zip(ta.f["ctors"], tb.f["ctors"]):
                    if not pair(ca, cb, ("numParams", "numFields")):
                        return False
            for ra, rb in zip(ua.recs, ub.recs):   # canonical order
                if not pair(ra, rb, ("numParams", "numIndices", "numMotives",
                                     "numMinors", "k")):
                    return False
                if len(ra.f["rules"]) != len(rb.f["rules"]):
                    return False
                for (cna, nfa, rhsa), (cnb, nfb, rhsb) in zip(
                        ra.f["rules"], rb.f["rules"]):
                    # The rule's constructor is a reference: positional
                    # for a constructor of the block itself, by hash (or
                    # name, when shallow) for a foreign one.
                    if nfa != nfb or not refeq(cna, cnb):
                        return False
                    todo.append((rhsa, rhsb, ra.lparams, rb.lparams))
        if mode in ("shallow", "nominal") and is_generative(ua):
            ta_, tb_ = self.tok_a, self.tok_b
            if [ta_[x.nid] for x in ua.members] != \
                    [tb_[y.nid] for y in ub.members]:
                return False
        seen = {}
        for (ea, eb, la, lb) in todo:
            ctx = seen.get((la, lb))
            if ctx is None:
                known = self._lvl_known.get((la, lb))
                if known is None:
                    known = self._lvl_known[(la, lb)] = {}
                ctx = seen[(la, lb)] = (A.level_map(la).pos,
                                        B.level_map(lb).pos, known, set())
            if not self._expr_eq(ea, eb, ctx[0], ctx[1], ctx[2], ctx[3],
                                 refeq):
                return False
        return True

    def _quot_member_eq(self, ca, cb):
        """Equality of two quot constants as the spec_literal CH defines
        it: same kind, same number of level parameters, equal types with
        every reference (also one to another quot constant) required to
        have equal CH.  Used by ``audit``; uses no expression hash."""
        if ca.f["kind"] != cb.f["kind"] or \
                len(ca.lparams) != len(cb.lparams):
            return False
        ha, hb = self.A.ch, self.B.ch
        key = (ca.lparams, cb.lparams)
        known = self._lvl_known.get(key)
        if known is None:
            known = self._lvl_known[key] = {}
        return self._expr_eq(ca.type, cb.type,
                             self.A.level_map(ca.lparams).pos,
                             self.B.level_map(cb.lparams).pos,
                             known, set(), lambda p, q: ha[p] == hb[q])

    def _const_eq(self, ca, cb, mode):
        if ca.kind != cb.kind or ca.pos != cb.pos:
            return False
        if self.spec_literal and mode == "content" and ca.kind == "quot":
            # Under spec_literal a quot constant is hashed on its own,
            # so equal CH does not mean that the whole blocks are equal.
            return self._quot_member_eq(ca, cb)
        key = (ca.unit.serial, cb.unit.serial, mode)
        r = self._unit_eq.get(key)
        if r is None:
            r = self._unit_eq[key] = self._units_eq(ca.unit, cb.unit, mode)
        return r

    def shallow_equal(self, ca, cb):
        """ca: old constant, cb: new constant with the same name."""
        return self._const_eq(ca, cb, "shallow-content"
                              if self.spec_literal else "shallow")

    def _audit_hash(self, ha, hb, mode, what):
        """Compare term by term every old constant with one new
        representative of its hash and every new constant with one old
        representative; returns the pairs.  Raises Fatal on a mismatch."""
        A, B = self.A, self.B
        rep_a = {}
        for c in self.names_a.values():
            rep_a.setdefault(ha[c.nid], c)
        rep_b = {}
        for c in self.names_b.values():
            rep_b.setdefault(hb[c.nid], c)
        pairs = []
        for c in self.names_a.values():
            p = rep_b.get(ha[c.nid])
            if p is not None:
                pairs.append((c, p))
        for c in self.names_b.values():
            p = rep_a.get(hb[c.nid])
            if p is not None:
                pairs.append((p, c))
        for ca, cb in pairs:
            if not self._const_eq(ca, cb, mode):
                raise Fatal(
                    "internal error: %s (old) and %s (new) have the same "
                    "content hash (%s) but are not equal term by term; "
                    "refusing to report a result"
                    % (A.render(ca.nid), B.render(cb.nid), what))
        return pairs

    def audit(self):
        """INVARIANT (last line of defence against a false 'identical' or
        'renamed').

        1. Whenever a hash occurs on BOTH sides, the declarations that
           carry it are compared term by term, with references required
           to have equal hashes.  By induction along the dependency order
           this shows that a hash shared by an old and a new constant
           means equal content, independently of the expression memo and
           of the byte encodings fed to blake2b (levels are compared
           structurally, not by their hashes).  Each old constant is
           compared with one new representative of its hash and each new
           constant with one old representative, which covers all cross
           pairs by transitivity.  This is done for NH, on which every
           verdict rests, and for CH, which is used to find renamed
           constants and is reported under "beyond_spec".

           What is NOT established: that two constants of the SAME side
           with equal hashes have equal content.  No verdict depends on
           that: every class is decided by comparing an old hash with a
           new one.

        2. The generative units that NH identifies across the two sides
           must correspond one to one, and their members must have equal
           names or be fresh renames (neither name declared in the other
           file).  This is checked here from the names and the files, not
           from the tokens that _mates chose.

        Returns the number of NH comparisons; raises Fatal on a
        mismatch."""
        A, B = self.A, self.B
        pairs = self._audit_hash(A.ch, B.ch, "content", "name-free")
        if self.spec_literal:
            # Part 1 for CH, on which every verdict rests in this mode.
            # Part 2 has no counterpart: the letter of the specification
            # does not ask for a one-to-one correspondence.
            return len(pairs)
        pairs = self._audit_hash(A.nh, B.nh, "nominal", "nominal")
        ab = {}
        ba = {}
        for ca, cb in pairs:
            ua, ub = ca.unit, cb.unit
            if not (is_generative(ua) or is_generative(ub)):
                continue
            if ua.serial in ab and ab[ua.serial] == ub.serial:
                continue
            for x, y in zip(ua.members, ub.members):
                nx, ny = A.render(x.nid), B.render(y.nid)
                if nx != ny and (B.declares(nx) or A.declares(ny)):
                    raise Fatal(
                        "internal error: %s (old) and %s (new) have the "
                        "same nominal hash, but one of the two names is "
                        "declared in the other file as well: that is an "
                        "exchange of two constants, not a renaming; "
                        "refusing to report a result" % (nx, ny))
            if ab.setdefault(ua.serial, ub.serial) != ub.serial or \
                    ba.setdefault(ub.serial, ua.serial) != ua.serial:
                raise Fatal(
                    "internal error: the nominal hashes do not pair the "
                    "generative constants one to one (%s, old, and %s, "
                    "new, are involved); refusing to report a result"
                    % (A.unit_label(ua), B.unit_label(ub)))
        return len(pairs)

    def _same_by(self, ha, hb):
        """Rules 1 and 2 of the classification for the hashes ha/hb:
        {'old': {name: 'identical' | 'renamed' | None}, 'new': {...}}"""
        set_a = set(ha[c.nid] for c in self.names_a.values())
        set_b = set(hb[c.nid] for c in self.names_b.values())
        res = {"old": {}, "new": {}}
        for side, mine, other, other_h, h_mine, h_other in (
                ("old", self.names_a, self.names_b, set_b, ha, hb),
                ("new", self.names_b, self.names_a, set_a, hb, ha)):
            out = res[side]
            for name, c in mine.items():
                h = h_mine[c.nid]
                p = other.get(name)
                if p is not None and h_other[p.nid] == h:
                    out[name] = "identical"
                elif h in other_h:
                    out[name] = "renamed"
                else:
                    out[name] = None
        return res

    def classify(self):
        """{'old': {name: class}, 'new': {name: class}}: the four rules of
        the specification, applied to the nominal hashes."""
        res = self._same_by(self.vh_a, self.vh_b)
        for side, mine, other in (("old", self.names_a, self.names_b),
                                  ("new", self.names_b, self.names_a)):
            out = res[side]
            for name, c in mine.items():
                if out[name] is not None:
                    continue
                p = other.get(name)
                if p is None:
                    out[name] = "only"
                else:
                    eq = (self.shallow_equal(c, p) if side == "old"
                          else self.shallow_equal(p, c))
                    out[name] = "derived" if eq else "root"
        return res

    def look_alikes(self, classes):
        """The constants for which CH, the specification's name-free
        hash, says more than the verdict: {'old': {name: 'identical' |
        'renamed'}, 'new': {...}} lists what rules 1 and 2 would have
        answered on CH for every constant that did not get that class.
        Each entry is a place where equal content was reached only by
        exchanging distinct look-alike constants.

        INVARIANT: the converse never happens, because NH is finer than
        CH; it is checked here."""
        rank = {"identical": 2, "renamed": 1}
        by_ch = self._same_by(self.A.ch, self.B.ch)
        out = {"old": {}, "new": {}}
        for side in ("old", "new"):
            for name, k in by_ch[side].items():
                got = rank.get(classes[side][name], 0)
                want = rank.get(k, 0)
                if got > want:
                    raise Fatal("internal error: %s (%s) is %s by its "
                                "nominal hash but not by its name-free "
                                "hash" % (name, side, classes[side][name]))
                if got < want:
                    out[side][name] = k
        return out

    def renamed_as(self, classes):
        """{'old': {name: [names on the new side with the same NH]},
        'new': {...}} for the constants classified `renamed`."""
        A, B = self.A, self.B
        out = {}
        for side, mine, other, h_mine, h_other in (
                ("old", self.names_a, self.names_b, self.vh_a, self.vh_b),
                ("new", self.names_b, self.names_a, self.vh_b, self.vh_a)):
            index = {}
            for name, c in other.items():
                index.setdefault(h_other[c.nid], []).append(name)
            out[side] = dict(
                (name, sorted(index[h_mine[mine[name].nid]]))
                for name, k in classes[side].items() if k == "renamed")
        return out


# ----------------------------------------------------------------------
# commands

def _log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


def load_side(path, root_name, self_check, label, spec_literal=False):
    t0 = time.time()
    ex = Export(path, spec_literal=spec_literal)
    t1 = time.time()
    _log("[%s] parsed %s: %d names, %d levels, %d expressions, %d constants "
         "(%.1fs)" % (label, path, len(ex.name_pre), len(ex.levels),
                      len(ex.exprs), len(ex.consts), t1 - t0))
    root = ex.find_one(root_name)
    order = ex.closure(root)
    t2 = time.time()
    _log("[%s] closure of %s: %d constants in %d units (%.1fs)"
         % (label, root_name, sum(len(u.members) for u in order),
            len(order), t2 - t1))
    spent = ex.hash_closure(order, self_check=self_check)
    _log("[%s] name-free content hashes done (%.1fs)%s"
         % (label, time.time() - t2 - spent,
            "; self-check passed (%.1fs more)" % spent if self_check
            else ""))
    return ex, root, order


BEYOND_SPEC_NOTE = (
    "Everything outside this object is the specified output format. "
    "The classes and root_content_equal are the specification's rules "
    "applied to a nominal hash: the name-free content hash CH with the "
    "names of axioms, opaque constants, quot constants and inductive "
    "types/constructors/recursors mixed in, real renames excepted. "
    "root_ch_equal is the specification's literal formula on CH; "
    "look_alikes lists, per side, the constants that CH alone would have "
    "called identical or renamed. renamed_as gives the partner names of "
    "every renamed constant. ambiguous_renames lists look-alike constants "
    "that were renamed together and could not be matched (they count as "
    "changed). minimal follows the specification literally (never true "
    "for a member of a changed block); minimal_blockwise lists the changed "
    "constants with nothing changed below their own block. "
    "literal_support lists the constants that literals were made to "
    "depend on.")


SPEC_LITERAL_NOTE = (
    "This result was computed with --spec-literal: the specification to "
    "the letter. The classes and root_content_equal rest on the name-free "
    "content hash CH alone, literals are hashed as plain literals and "
    "depend on nothing, recursors are taken in the file's order, and "
    "every quot constant is hashed on its own. NONE of the protections "
    "of the default mode apply: two different axioms, opaque constants "
    "or inductive types of the same shape are indistinguishable here, so "
    "`identical`, `renamed` and root_content_equal may rest on an "
    "exchange of look-alike constants. Use this mode to compare with "
    "another implementation of the specification, not to draw a "
    "conclusion. look_alikes, ambiguous_renames and literal_support are "
    "empty by construction; renamed_as and minimal_blockwise are as in "
    "the default mode, on CH.")


def run_diff(old_path, new_path, root_old, root_new, json_path,
             self_check=True, out=None, spec_literal=False):
    out = out or sys.stdout
    A, ra, order_a = load_side(old_path, root_old, self_check, "old",
                               spec_literal)
    B, rb, order_b = load_side(new_path, root_new, self_check, "new",
                               spec_literal)
    t0 = time.time()
    differ = Differ(A, order_a, B, order_b, self_check, spec_literal)
    if spec_literal:
        _log("[diff] --spec-literal: verdicts on the name-free content "
             "hashes alone, no nominal hashes")
    else:
        _log("[diff] nominal hashes done (%.1fs)%s"
             % (time.time() - t0 - differ.self_check_seconds,
                "; self-check passed (%.1fs more)"
                % differ.self_check_seconds if self_check else ""))
    t0 = time.time()
    classes = differ.classify()
    t1 = time.time()
    _log("[diff] classified (%.1fs)" % (t1 - t0))
    n = differ.audit()
    _log("[diff] audit passed: %d constants with a hash present on both "
         "sides are equal term by term%s (%.1fs)"
         % (n, "" if spec_literal else ", and the constants matched "
            "correspond one to one", time.time() - t1))
    beyond = {
        "note": SPEC_LITERAL_NOTE if spec_literal else BEYOND_SPEC_NOTE,
        "spec_literal": bool(spec_literal),
        "root_ch_equal": A.ch[ra.nid] == B.ch[rb.nid],
        "look_alikes": differ.look_alikes(classes),
        "renamed_as": differ.renamed_as(classes),
        "ambiguous_renames": differ.ambiguous,
        "minimal_blockwise": {},
        "literal_support": {"old": sorted(A.lit_used),
                            "new": sorted(B.lit_used)},
        "self_check": bool(self_check),
    }
    result = {
        "format": 1,
        "old": {"file": old_path, "root": root_old, "lean": A.lean,
                "closure_size": len(differ.names_a)},
        "new": {"file": new_path, "root": root_new, "lean": B.lean,
                "closure_size": len(differ.names_b)},
        "root_content_equal": differ.vh_a[ra.nid] == differ.vh_b[rb.nid],
        "counts": {},
        "constants": {},
        "beyond_spec": beyond,
    }
    for side, ex, order, names in (("old", A, order_a, differ.names_a),
                                   ("new", B, order_b, differ.names_b)):
        cls = classes[side]
        changed = set(names[n].nid for n, k in cls.items() if k in CHANGED)
        im = ex.impact_minimal(order, changed)
        counts = dict((k, 0) for k in CLASSES)
        consts = {}
        blockwise = []
        for name in sorted(cls):
            c = names[name]
            k = cls[name]
            counts[k] += 1
            entry = {"kind": c.kind, "class": k}
            if k in CHANGED:
                entry["impact"], entry["minimal"], bw = im[c.nid]
                if bw:
                    blockwise.append(name)
            consts[name] = entry
        result["counts"][side] = counts
        result["constants"][side] = consts
        beyond["minimal_blockwise"][side] = blockwise
    try:
        with open(json_path, "w", encoding="utf-8") as f:
            json.dump(result, f, indent=1)
            f.write("\n")
    except OSError as exc:
        raise Fatal("cannot write %s: %s" % (json_path, exc))
    print_summary(result, out)
    return result


def print_summary(result, out):
    w = out.write
    beyond = result["beyond_spec"]
    w("statement-closure diff\n")
    if beyond.get("spec_literal"):
        w("  MODE --spec-literal: the specification to the letter, WITHOUT\n"
          "  the protection against look-alike constants and without the\n"
          "  dependencies of literals.  For comparison with another\n"
          "  implementation only; see beyond_spec.note in the JSON.\n")
    for side in ("old", "new"):
        s = result[side]
        w("  %s: %s  (Lean %s)\n       root %s, closure of %d constants\n"
          % (side, s["file"], s["lean"], s["root"], s["closure_size"]))
    w("root content equal: %s\n"
      % ("YES" if result["root_content_equal"] else "NO"))
    if beyond["root_ch_equal"] and not result["root_content_equal"]:
        w("  note: the name-free content hashes of the two roots ARE equal.\n"
          "  The roots differ in WHICH of several look-alike constants\n"
          "  (equal content, different names: two axioms of one type, two\n"
          "  structures of one shape) they mention; see look_alikes in the\n"
          "  JSON.\n")
    if result["old"]["root"] != result["new"]["root"]:
        w("  note: the roots have different names.  Constants are paired by\n"
          "  name, so a changed constant whose name differs on the two\n"
          "  sides is `only` on both and is never `root` or `derived`.\n")
    for side in ("old", "new"):
        consts = result["constants"][side]
        table = dict((k, dict((c, 0) for c in CLASSES)) for k in KINDS)
        for e in consts.values():
            table[e["kind"]][e["class"]] += 1
        w("\n%s side, constants by kind and class:\n" % side)
        w("  %-10s" % "kind" + "".join("%10s" % c for c in CLASSES)
          + "%10s\n" % "total")
        for k in KINDS:
            row = table[k]
            w("  %-10s" % k + "".join("%10d" % row[c] for c in CLASSES)
              + "%10d\n" % sum(row.values()))
        tot = result["counts"][side]
        w("  %-10s" % "all" + "".join("%10d" % tot[c] for c in CLASSES)
          + "%10d\n" % sum(tot.values()))
    for side in ("old", "new"):
        consts = result["constants"][side]
        mins = [(n, consts[n]) for n in beyond["minimal_blockwise"][side]]
        mins.sort(key=lambda ne: (-ne[1]["impact"], ne[0]))
        w("\n%s side, changed constants that are minimal (nothing changed "
          "below them; for a member of a block: below its block): %d"
          % (side, len(mins)))
        if len(mins) > 40:
            w(", showing the 40 with the largest impact")
        w("\n")
        if mins:
            w("  %8s  %-9s %-8s %s\n" % ("impact", "kind", "class", "name"))
        for n, e in mins[:40]:
            w("  %8d  %-9s %-8s %s\n" % (e["impact"], e["kind"], e["class"],
                                         n))
    w("\n(the JSON field `minimal` follows the specification literally and "
      "is false for\n every member of a changed block; the lists above are "
      "beyond_spec.minimal_blockwise)\n")
    for side in ("old", "new"):
        la = beyond["look_alikes"][side]
        if la:
            w("\n%s side: %d constant(s) match a constant of the other side "
              "only by exchanging\nlook-alike constants (equal name-free "
              "content hash, not the same constant):\n" % (side, len(la)))
            for n in sorted(la)[:40]:
                w("  %-9s (name-free hash alone: %s)  %s\n"
                  % (result["constants"][side][n]["class"], la[n], n))
            if len(la) > 40:
                w("  ... %d more in the JSON\n" % (len(la) - 40))
    if beyond["ambiguous_renames"]:
        w("\nlook-alike constants renamed together, left unmatched (they "
          "count as changed):\n")
        for g in beyond["ambiguous_renames"][:40]:
            w("  old %s  <->  new %s\n"
              % (", ".join(g["old"]), ", ".join(g["new"])))
    for side in ("old", "new"):
        if beyond["literal_support"][side]:
            w("\n%s side: literals depend on %s\n"
              % (side, ", ".join(beyond["literal_support"][side])))


def run_show(path, name, max_nodes, out=None):
    out = out or sys.stdout
    ex = Export(path)
    found = ex.find(name)
    if not found:
        raise Fatal("%s: no declared constant is named %s" % (path, name))
    w = out.write

    def lps(c):
        return "[" + ", ".join(ex.render(p) for p in c.lparams) + "]"

    def fields(c, keys):
        return ", ".join("%s=%s" % (k, json.dumps(c.f[k])) for k in keys
                         if k in c.f)

    def one(c, budget, indent="", mark=""):
        w("%s%s %s%s\n" % (indent, c.kind, ex.render(c.nid), mark))
        w("%s  levelParams: %s\n" % (indent, lps(c)))
        keys = {"axiom": ("isUnsafe",), "def": ("safety", "hints"),
                "opaque": ("isUnsafe",), "thm": (), "quot": ("kind",),
                "inductive": ("numParams", "numIndices", "numNested",
                              "isRec", "isReflexive", "isUnsafe"),
                "ctor": ("cidx", "numParams", "numFields", "isUnsafe"),
                "rec": ("numParams", "numIndices", "numMotives",
                        "numMinors", "k", "isUnsafe")}[c.kind]
        if keys:
            w("%s  fields: %s\n" % (indent, fields(c, keys)))
        if c.kind == "inductive":
            w("%s  ctors: %s\n" % (indent, ", ".join(
                ex.render(x.nid) for x in c.f["ctors"])))
        w("%s  type: %s\n" % (indent, ex.sexpr(c.type, budget)))
        if c.value is not None:
            w("%s  value%s: %s\n"
              % (indent, " (proof, not part of the statement)"
                 if c.kind == "thm" else "", ex.sexpr(c.value, budget)))
        if c.kind == "rec":
            for (cn, nfields, rhs) in c.f["rules"]:
                w("%s  rule %s nfields=%d: %s\n"
                  % (indent, ex.render(cn), nfields, ex.sexpr(rhs, budget)))

    for c in found:
        u = c.unit
        if u.kind == "single":
            one(c, max_nodes)
            continue
        brief = min(max_nodes, 60)
        w("%s %s is %s of %s:\n"
          % (c.kind, ex.render(c.nid),
             "member %s" % (c.pos,),
             "an inductive block with %d type(s), %d constructor(s), %d "
             "recursor(s)" % (len(u.types),
                              sum(len(t.f["ctors"]) for t in u.types),
                              len(u.recs))
             if u.kind == "ind" else "the quot block"))
        for m in u.members:
            mine = m is c
            one(m, max_nodes if mine else brief, "  ",
                "   <== requested" if mine else "")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="closure_diff.py",
        description="Statement-closure diff of two Lean kernel exports "
                    "(lean4export NDJSON).")
    sub = ap.add_subparsers(dest="cmd")
    d = sub.add_parser("diff", help="classify the constants of two closures")
    d.add_argument("old")
    d.add_argument("new")
    d.add_argument("--root-old", required=True)
    d.add_argument("--root-new", required=True)
    d.add_argument("--json", required=True, dest="json_path")
    d.add_argument("--self-check", dest="self_check", action="store_true",
                   default=True,
                   help="recompute every hash without any shared memo and "
                        "stop if it differs (this is the default)")
    d.add_argument("--no-self-check", dest="self_check",
                   action="store_false",
                   help="skip the self check")
    d.add_argument("--spec-literal", dest="spec_literal",
                   action="store_true", default=False,
                   help="apply the specification to the letter (verdicts "
                        "on the name-free hash alone, literals without "
                        "dependencies, recursors in file order, quot "
                        "constants hashed one by one); this switches the "
                        "protection against look-alike constants OFF and "
                        "is meant for comparing with another "
                        "implementation")
    s = sub.add_parser("show", help="print one constant readably")
    s.add_argument("file")
    s.add_argument("name")
    s.add_argument("--max-nodes", type=int, default=400)
    args = ap.parse_args(argv)
    try:
        if args.cmd == "diff":
            run_diff(args.old, args.new, args.root_old, args.root_new,
                     args.json_path, self_check=args.self_check,
                     spec_literal=args.spec_literal)
        elif args.cmd == "show":
            run_show(args.file, args.name, args.max_nodes)
        else:
            ap.print_usage(sys.stderr)
            return 2
    except Fatal as exc:
        sys.stderr.write("error: %s\n" % exc)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
