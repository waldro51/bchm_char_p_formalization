"""Tests for closure_diff.py.

Run with:
    python3 -I -m unittest discover -s <this directory> -v

Every test builds small synthetic lean4export NDJSON files in a temporary
directory.  The terms are not well typed; the tool never type checks.
"""

import io
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL_DIR = os.path.dirname(HERE)
if TOOL_DIR not in sys.path:
    sys.path.insert(0, TOOL_DIR)

import closure_diff as cd  # noqa: E402

cd._log = lambda msg: None   # keep the test output quiet
SCRIPT = os.path.join(TOOL_DIR, "closure_diff.py")


class Builder(object):
    """Writes an export the way lean4export does: interned names, levels
    and expressions with dense ids, children before parents."""

    def __init__(self, lean="4.0.0-test", fmt="3.1.0"):
        self.lines = [json.dumps({"meta": {
            "exporter": {"name": "lean4export", "version": "3.1.0"},
            "format": {"version": fmt},
            "lean": {"githash": "0" * 40, "version": lean}}})]
        self._names = {(): 0}
        self._levels = {("zero",): 0}
        self._exprs = {}

    # --- names -----------------------------------------------------
    def name_parts(self, parts):
        parts = tuple(parts)
        idx = self._names.get(parts)
        if idx is None:
            pre = self.name_parts(parts[:-1])
            idx = len(self._names)
            self._names[parts] = idx
            last = parts[-1]
            if isinstance(last, int):
                self.lines.append(json.dumps(
                    {"in": idx, "num": {"i": last, "pre": pre}}))
            else:
                self.lines.append(json.dumps(
                    {"in": idx, "str": {"pre": pre, "str": last}}))
        return idx

    def name(self, dotted):
        if isinstance(dotted, int):
            return dotted
        if isinstance(dotted, (list, tuple)):
            return self.name_parts(dotted)
        return self.name_parts([int(p) if p.isdigit() else p
                                for p in dotted.split(".")])

    # --- levels ----------------------------------------------------
    def _level(self, key, obj):
        idx = self._levels.get(key)
        if idx is None:
            idx = len(self._levels)
            self._levels[key] = idx
            obj["il"] = idx
            self.lines.append(json.dumps(obj))
        return idx

    def lp(self, n):
        nid = self.name(n)
        return self._level(("param", nid), {"param": nid})

    def lsucc(self, l):
        return self._level(("succ", l), {"succ": l})

    def lmax(self, a, b):
        return self._level(("max", a, b), {"max": [a, b]})

    def limax(self, a, b):
        return self._level(("imax", a, b), {"imax": [a, b]})

    # --- expressions -----------------------------------------------
    def _expr(self, key, obj):
        idx = self._exprs.get(key)
        if idx is None:
            idx = len(self._exprs)
            self._exprs[key] = idx
            obj["ie"] = idx
            self.lines.append(json.dumps(obj))
        return idx

    def bvar(self, i):
        return self._expr(("bvar", i), {"bvar": i})

    def sort(self, l):
        return self._expr(("sort", l), {"sort": l})

    def const(self, n, us=()):
        nid = self.name(n)
        us = list(us)
        return self._expr(("const", nid, tuple(us)),
                          {"const": {"name": nid, "us": us}})

    def app(self, f, *args):
        for a in args:
            f = self._expr(("app", f, a), {"app": {"fn": f, "arg": a}})
        return f

    def _binder(self, kind, n, ty, body, bi):
        nid = self.name(n)
        return self._expr((kind, nid, ty, body, bi), {kind: {
            "name": nid, "type": ty, "body": body, "binderInfo": bi}})

    def lam(self, n, ty, body, bi="default"):
        return self._binder("lam", n, ty, body, bi)

    def pi(self, n, ty, body, bi="default"):
        return self._binder("forallE", n, ty, body, bi)

    def let(self, n, ty, val, body, nondep=False):
        nid = self.name(n)
        return self._expr(("letE", nid, ty, val, body, nondep), {"letE": {
            "name": nid, "type": ty, "value": val, "body": body,
            "nondep": nondep}})

    def proj(self, tn, idx, struct):
        nid = self.name(tn)
        return self._expr(("proj", nid, idx, struct), {"proj": {
            "typeName": nid, "idx": idx, "struct": struct}})

    def nat(self, n):
        return self._expr(("natVal", str(n)), {"natVal": str(n)})

    def strv(self, s):
        return self._expr(("strVal", s), {"strVal": s})

    def mdata(self, e, tag="x"):
        return self._expr(("mdata", e, tag),
                          {"mdata": {"expr": e, "data": {tag: "1"}}})

    # --- declarations ----------------------------------------------
    def _lps(self, lps):
        return [self.name(p) for p in lps]

    def axiom(self, n, ty, lps=(), unsafe=False):
        self.lines.append(json.dumps({"axiom": {
            "name": self.name(n), "levelParams": self._lps(lps),
            "type": ty, "isUnsafe": unsafe}}))

    def defn(self, n, ty, val, lps=(), safety="safe", hints="abbrev",
             all_=None):
        nid = self.name(n)
        self.lines.append(json.dumps({"def": {
            "name": nid, "levelParams": self._lps(lps), "type": ty,
            "value": val, "hints": hints, "safety": safety,
            "all": [nid] if all_ is None else self._lps(all_)}}))

    def opaque(self, n, ty, val, lps=(), unsafe=False):
        nid = self.name(n)
        self.lines.append(json.dumps({"opaque": {
            "name": nid, "levelParams": self._lps(lps), "type": ty,
            "value": val, "isUnsafe": unsafe, "all": [nid]}}))

    def thm(self, n, ty, val, lps=()):
        nid = self.name(n)
        self.lines.append(json.dumps({"thm": {
            "name": nid, "levelParams": self._lps(lps), "type": ty,
            "value": val, "all": [nid]}}))

    def quot(self, n, ty, kind, lps=()):
        self.lines.append(json.dumps({"quot": {
            "name": self.name(n), "levelParams": self._lps(lps),
            "type": ty, "kind": kind}}))

    def inductive(self, types, ctors, recs):
        """types: dicts name, type, ctors [names], optional lps, numParams,
        numIndices, isUnsafe.  ctors: dicts name, induct, type, optional
        lps, cidx, numParams, numFields.  recs: dicts name, type, rules
        [(ctor, nfields, rhs)], optional lps and the four counts and k."""
        tj, cj, rj = [], [], []
        all_ = [self.name(t["name"]) for t in types]
        unsafe = dict((t["name"], t.get("isUnsafe", False)) for t in types)
        block_unsafe = types[0].get("isUnsafe", False) if types else False
        for t in types:
            tj.append({
                "name": self.name(t["name"]),
                "levelParams": self._lps(t.get("lps", ())),
                "type": t["type"], "numParams": t.get("numParams", 0),
                "numIndices": t.get("numIndices", 0),
                "all": all_ if "all" not in t else self._lps(t["all"]),
                "ctors": [self.name(c) for c in t["ctors"]],
                "numNested": 0, "isRec": t.get("isRec", False),
                "isUnsafe": t.get("isUnsafe", False),
                "isReflexive": False})
        for c in ctors:
            cj.append({
                "name": self.name(c["name"]),
                "levelParams": self._lps(c.get("lps", ())),
                "type": c["type"], "induct": self.name(c["induct"]),
                "cidx": c.get("cidx", 0),
                "numParams": c.get("numParams", 0),
                "numFields": c.get("numFields", 0),
                "isUnsafe": c.get("isUnsafe",
                                  unsafe.get(c["induct"], False))})
        for r in recs:
            rj.append({
                "name": self.name(r["name"]),
                "levelParams": self._lps(r.get("lps", ())),
                "type": r["type"],
                "all": all_ if "all" not in r else self._lps(r["all"]),
                "numParams": r.get("numParams", 0),
                "numIndices": r.get("numIndices", 0),
                "numMotives": r.get("numMotives", 1),
                "numMinors": r.get("numMinors", 0),
                "rules": [{"ctor": self.name(c), "nfields": nf, "rhs": rhs}
                          for (c, nf, rhs) in r["rules"]],
                "k": r.get("k", False),
                "isUnsafe": r.get("isUnsafe", block_unsafe)})
        self.lines.append(json.dumps(
            {"inductive": {"types": tj, "ctors": cj, "recs": rj}}))

    def write(self, path):
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(self.lines) + "\n")


def prop(b):
    return b.sort(0)


def lit_support(b, nat=None, of_list=None, char_of_nat=None):
    """Declare the constants that literals depend on (as axioms: the tool
    never type checks).  The arguments replace the default types."""
    b.axiom("Nat", nat if nat is not None else b.sort(b.lsucc(0)))
    b.axiom("String.ofList",
            of_list if of_list is not None else b.sort(b.lsucc(0)))
    b.axiom("Char.ofNat",
            char_of_nat if char_of_nat is not None else b.sort(b.lsucc(0)))


def nat_like(b, T, succ_arg=None, zero="zero", succ="succ", rec="rec",
             zero_type=None):
    """A Nat-shaped inductive block named T: T, T.zero, T.succ, T.rec.
    ``succ_arg`` replaces the argument type of succ (default: T itself)."""
    N = b.const(T)
    u = b.lp("u")
    zname, sname, rname = T + "." + zero, T + "." + succ, T + "." + rec
    motive = b.pi("t", N, b.sort(u))
    rec_type = b.pi("motive", motive,
                    b.pi("z", b.app(b.bvar(0), b.const(zname)),
                         b.pi("t", N, b.app(b.bvar(2), b.bvar(0)))))
    rec_const = b.const(rname, [u])
    zero_rhs = b.lam("motive", motive, b.lam("z", N, b.bvar(0)))
    succ_rhs = b.lam("motive", motive, b.lam("z", N, b.lam(
        "n", N, b.app(rec_const, b.bvar(2), b.bvar(1),
                      b.app(b.const(sname), b.bvar(0))))))
    b.inductive(
        types=[{"name": T, "type": b.sort(b.lsucc(0)),
                "ctors": [zname, sname], "isRec": True}],
        ctors=[{"name": zname, "induct": T, "cidx": 0,
                "type": zero_type if zero_type is not None else N},
               {"name": sname, "induct": T, "cidx": 1, "numFields": 1,
                "type": b.pi("n", succ_arg if succ_arg is not None else N,
                             N)}],
        recs=[{"name": rname, "lps": ["u"], "type": rec_type,
               "numMinors": 2,
               "rules": [(zname, 0, zero_rhs), (sname, 1, succ_rhs)]}])


class Base(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.dir = self._tmp.name
        self.addCleanup(self._tmp.cleanup)
        self._n = 0

    def path(self, b):
        self._n += 1
        p = os.path.join(self.dir, "e%d.ndjson" % self._n)
        b.write(p)
        return p

    def diff(self, old, new, root_old="R", root_new=None, self_check=True):
        po, pn = self.path(old), self.path(new)
        out = os.path.join(self.dir, "out%d.json" % self._n)
        buf = io.StringIO()
        res = cd.run_diff(po, pn, root_old, root_new or root_old, out,
                          self_check=self_check, out=buf)
        with open(out, encoding="utf-8") as f:
            self.assertEqual(json.load(f), res)
        self.summary = buf.getvalue()
        self.check_shape(res)
        return res

    def check_shape(self, res):
        self.assertEqual(res["format"], 1)
        for side in ("old", "new"):
            consts = res["constants"][side]
            self.assertEqual(res[side]["closure_size"], len(consts))
            self.assertEqual(sum(res["counts"][side].values()), len(consts))
            self.assertEqual(sorted(res["counts"][side]),
                             sorted(cd.CLASSES))
            for name, e in consts.items():
                self.assertIn(e["kind"], cd.KINDS)
                self.assertIn(e["class"], cd.CLASSES)
                if e["class"] in cd.CHANGED:
                    self.assertEqual(sorted(e), ["class", "impact", "kind",
                                                 "minimal"])
                    self.assertIsInstance(e["impact"], int)
                    self.assertIsInstance(e["minimal"], bool)
                else:
                    self.assertEqual(sorted(e), ["class", "kind"])
            bs = res["beyond_spec"]
            # the literal `minimal` implies the blockwise one
            for name, e in consts.items():
                if e.get("minimal"):
                    self.assertIn(name, bs["minimal_blockwise"][side])
            for name in bs["minimal_blockwise"][side]:
                self.assertIn(consts[name]["class"], cd.CHANGED)
            for name, partners in bs["renamed_as"][side].items():
                self.assertEqual(consts[name]["class"], "renamed")
                self.assertTrue(partners)
            self.assertEqual(
                sorted(bs["renamed_as"][side]),
                sorted(n for n, e in consts.items()
                       if e["class"] == "renamed"))
            # what the name-free hash alone would say is never less
            for name, k in bs["look_alikes"][side].items():
                self.assertIn(k, ("identical", "renamed"))
                self.assertNotEqual(consts[name]["class"], k)
                self.assertNotEqual(consts[name]["class"], "identical")
        if res["root_content_equal"]:
            self.assertTrue(res["beyond_spec"]["root_ch_equal"])
            for k in cd.CLASSES:
                self.assertEqual(
                    res["counts"][side][k],
                    sum(1 for e in consts.values() if e["class"] == k))

    def classes(self, res, side):
        return dict((n, e["class"]) for n, e in
                    res["constants"][side].items())

    def blockwise(self, res, side):
        """Names of the changed constants with nothing changed below
        their own block."""
        return set(res["beyond_spec"]["minimal_blockwise"][side])

    def hashes(self, b, root="R"):
        """{rendered name: content hash} of the closure of ``root``."""
        ex = cd.Export(self.path(b))
        order = ex.closure(ex.find_one(root))
        ex.hash_closure(order, self_check=True)
        return dict((ex.render(n), h) for n, h in ex.ch.items())


def chain(b, body_of_D=None, proof=None):
    """E (axiom) <- D (def) <- T (thm, uses D in its type) <- R (def)."""
    P = prop(b)
    b.axiom("E", P)
    b.defn("D", P, body_of_D if body_of_D is not None else b.const("E"))
    b.thm("T", b.app(b.const("D"), b.const("E")),
          proof if proof is not None else b.const("E"))
    b.defn("R", P, b.app(b.const("T"), b.const("D")))
    return b


class TestBasics(Base):
    def test_identical_files(self):
        res = self.diff(chain(Builder()), chain(Builder()))
        self.assertTrue(res["root_content_equal"])
        for side in ("old", "new"):
            self.assertEqual(self.classes(res, side),
                             {"E": "identical", "D": "identical",
                              "T": "identical", "R": "identical"})
            self.assertEqual(res["counts"][side]["identical"], 4)
        self.assertEqual(res["constants"]["old"]["T"]["kind"], "thm")
        self.assertEqual(res["constants"]["old"]["E"]["kind"], "axiom")
        self.assertEqual(res["constants"]["old"]["R"]["kind"], "def")
        self.assertEqual(res["old"]["lean"], "4.0.0-test")
        self.assertIn("root content equal: YES", self.summary)

    def test_lean_version_and_files_reported(self):
        res = self.diff(chain(Builder(lean="4.33.1")),
                        chain(Builder(lean="4.37.0-rc1")))
        self.assertEqual(res["old"]["lean"], "4.33.1")
        self.assertEqual(res["new"]["lean"], "4.37.0-rc1")
        self.assertTrue(res["old"]["file"].endswith(".ndjson"))
        self.assertEqual(res["old"]["root"], "R")

    def test_consistent_rename(self):
        def mk(dname):
            b = Builder()
            P = prop(b)
            b.axiom("E", P)
            b.defn(dname, P, b.const("E"))
            b.thm("T", b.app(b.const(dname), b.const("E")), b.const("E"))
            b.defn("R", P, b.app(b.const("T"), b.const(dname)))
            return b
        res = self.diff(mk("D"), mk("Ns.D2"))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old"),
                         {"E": "identical", "D": "renamed",
                          "T": "identical", "R": "identical"})
        self.assertEqual(self.classes(res, "new"),
                         {"E": "identical", "Ns.D2": "renamed",
                          "T": "identical", "R": "identical"})

    def test_renamed_root(self):
        def mk(rname):
            b = Builder()
            b.axiom("E", prop(b))
            b.defn(rname, prop(b), b.const("E"))
            return b
        res = self.diff(mk("A.R"), mk("B.R"), "A.R", "B.R")
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["A.R"], "renamed")
        self.assertEqual(self.classes(res, "new")["B.R"], "renamed")

    def test_changed_body_is_root_and_dependents_derived(self):
        old = chain(Builder())
        b = Builder()
        new = chain(b, body_of_D=b.app(b.const("E"), b.const("E")))
        res = self.diff(old, new)
        self.assertFalse(res["root_content_equal"])
        for side in ("old", "new"):
            self.assertEqual(self.classes(res, side),
                             {"E": "identical", "D": "root",
                              "T": "derived", "R": "derived"})
        self.assertIn("root content equal: NO", self.summary)
        self.assertIn("D", self.summary)

    def test_theorem_proof_is_ignored(self):
        old = chain(Builder())
        b = Builder()
        # The new proof mentions a constant that is not even declared and
        # one that is declared but used nowhere else.
        b.axiom("OnlyInProof", prop(b))
        new = chain(b, proof=b.app(b.const("OnlyInProof"),
                                   b.const("Undeclared")))
        res = self.diff(old, new)
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "new"),
                         {"E": "identical", "D": "identical",
                          "T": "identical", "R": "identical"})
        self.assertEqual(res["new"]["closure_size"], 4)

    def test_theorem_type_change_is_root(self):
        def mk(arg):
            b = Builder()
            b.axiom("E", prop(b))
            # F must differ from E in content: constants are compared by
            # content, two axioms of the same type are interchangeable.
            b.axiom("F", b.app(prop(b), prop(b)))
            b.thm("T", b.app(b.const("E"), b.const(arg)), b.const("E"))
            b.defn("R", prop(b), b.app(b.const("T"), b.const("F")))
            return b
        res = self.diff(mk("E"), mk("F"))
        self.assertEqual(self.classes(res, "old")["T"], "root")
        self.assertEqual(self.classes(res, "old")["R"], "derived")

    def test_def_value_matters_but_hints_and_all_do_not(self):
        def mk(hints, all_, safety="safe"):
            b = Builder()
            b.axiom("E", prop(b))
            b.defn("R", prop(b), b.const("E"), hints=hints, all_=all_,
                   safety=safety)
            return b
        res = self.diff(mk("abbrev", None), mk({"regular": 7}, ["E", "R"]))
        self.assertTrue(res["root_content_equal"])
        res = self.diff(mk("abbrev", None), mk("abbrev", None, "partial"))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["R"], "root")

    def test_kind_matters(self):
        def mk(kind):
            b = Builder()
            b.axiom("E", prop(b))
            if kind == "def":
                b.defn("X", prop(b), b.const("E"))
            elif kind == "opaque":
                b.opaque("X", prop(b), b.const("E"))
            elif kind == "thm":
                b.thm("X", prop(b), b.const("E"))
            else:
                b.axiom("X", prop(b))
            b.defn("R", prop(b), b.const("X"))
            return b
        kinds = ("def", "opaque", "thm", "axiom")
        hs = [self.hashes(mk(k))["X"] for k in kinds]
        self.assertEqual(len(set(hs)), 4)
        res = self.diff(mk("def"), mk("opaque"))
        self.assertEqual(self.classes(res, "old")["X"], "root")
        self.assertEqual(res["constants"]["new"]["X"]["kind"], "opaque")
        res = self.diff(mk("opaque"), mk("opaque"))
        self.assertTrue(res["root_content_equal"])

    def test_unsafe_flag_matters(self):
        def mk(unsafe):
            b = Builder()
            b.axiom("R", prop(b), unsafe=unsafe)
            return b
        self.assertFalse(self.diff(mk(False), mk(True))
                         ["root_content_equal"])

    def test_declarations_before_their_dependencies(self):
        old = chain(Builder())
        b = Builder()
        P = prop(b)
        # Same content as chain(), written root first.
        b.defn("R", P, b.app(b.const("T"), b.const("D")))
        b.thm("T", b.app(b.const("D"), b.const("E")), b.const("E"))
        b.defn("D", P, b.const("E"))
        b.axiom("E", P)
        res = self.diff(old, b)
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(res["counts"]["new"]["identical"], 4)

    def test_expression_ids_do_not_matter(self):
        old = chain(Builder())
        b = Builder()
        for i in range(50):   # shift every id of the new file
            b.app(b.bvar(i), b.nat(i))
            b.name("pad%d" % i)
        res = self.diff(old, chain(b))
        self.assertTrue(res["root_content_equal"])


class TestIgnoredAndStructural(Base):
    def _mk(self, f):
        b = Builder()
        b.axiom("E", prop(b))
        lit_support(b)   # some of the terms below contain literals
        b.defn("R", prop(b), f(b))
        return b

    def test_binder_names_info_mdata_nondep_ignored(self):
        def old(b):
            E = b.const("E")
            return b.lam("x", E, b.pi("y", E, b.let(
                "z", E, b.bvar(0), b.app(b.bvar(1), b.bvar(0)), False)))

        def new(b):
            E = b.mdata(b.const("E"))
            return b.mdata(b.lam("a", E, b.pi(
                "b", E, b.let("c", E, b.mdata(b.mdata(b.bvar(0), "p"), "q"),
                              b.app(b.bvar(1), b.bvar(0)), True),
                "instImplicit"), "implicit"))
        res = self.diff(self._mk(old), self._mk(new))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "new"),
                         {"E": "identical", "R": "identical"})

    def test_mdata_does_not_hide_a_real_change(self):
        res = self.diff(
            self._mk(lambda b: b.mdata(b.app(b.const("E"), b.bvar(0)))),
            self._mk(lambda b: b.mdata(b.app(b.const("E"), b.bvar(1)))))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["R"], "root")

    def test_structure_matters(self):
        E = lambda b: b.const("E")  # noqa: E731
        variants = [
            lambda b: b.lam("x", E(b), b.bvar(0)),
            lambda b: b.pi("x", E(b), b.bvar(0)),
            lambda b: b.lam("x", E(b), b.bvar(1)),
            lambda b: b.app(E(b), b.bvar(0)),
            lambda b: b.app(b.bvar(0), E(b)),
            lambda b: b.let("x", E(b), E(b), b.bvar(0)),
            lambda b: b.let("x", E(b), b.bvar(0), E(b)),
            lambda b: b.proj("E", 0, b.bvar(0)),
            lambda b: b.proj("E", 1, b.bvar(0)),
            lambda b: b.proj("E", 0, b.bvar(1)),
            lambda b: b.app(E(b), b.nat(1)),
            lambda b: b.app(E(b), b.nat(10)),
            lambda b: b.app(E(b), b.strv("1")),
            lambda b: b.app(E(b), b.strv("")),
            lambda b: b.app(E(b), b.sort(0)),
            lambda b: b.app(E(b), b.sort(b.lsucc(0))),
            lambda b: b.app(E(b), b.app(E(b), E(b))),
            lambda b: b.app(b.app(E(b), E(b)), E(b)),
        ]
        hs = [self.hashes(self._mk(v))["R"] for v in variants]
        self.assertEqual(len(set(hs)), len(variants))
        # and each is root against the first
        res = self.diff(self._mk(variants[0]), self._mk(variants[1]))
        self.assertEqual(self.classes(res, "old")["R"], "root")

    def test_proj_type_name_is_a_dependency_hashed_by_content(self):
        def mk(sname, extra=False):
            b = Builder()
            b.axiom(sname, b.app(prop(b), prop(b)) if extra else prop(b))
            b.defn("R", prop(b), b.proj(sname, 0, b.bvar(0)))
            return b
        res = self.diff(mk("S"), mk("S2"))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["S"], "renamed")
        res = self.diff(mk("S"), mk("S", extra=True))
        self.assertEqual(self.classes(res, "old"),
                         {"S": "root", "R": "derived"})

    def test_deep_expression_needs_no_recursion(self):
        def mk(last):
            b = Builder()
            b.axiom("E", prop(b))
            e = b.const("E")
            for i in range(30000):
                e = b.app(e, b.bvar(i % 3))
            e = b.app(e, b.bvar(last))
            for i in range(30000):
                e = b.lam("x", b.bvar(0), e)
            b.defn("R", prop(b), e)
            return b
        self.assertTrue(self.diff(mk(0), mk(0))["root_content_equal"])
        res = self.diff(mk(0), mk(1))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["R"], "root")
        buf = io.StringIO()
        cd.run_show(self.path(mk(0)), "R", 50, out=buf)
        self.assertIn("cut after 50 nodes", buf.getvalue())


class TestLevels(Base):
    def _mk(self, lps, level_of, us=None):
        b = Builder()
        b.axiom("A", b.sort(level_of(b)), lps=lps)
        z = [0] * len(lps)
        b.defn("R", prop(b), b.const("A", z))
        return b

    def test_universe_rename_ignored(self):
        res = self.diff(self._mk(["u"], lambda b: b.lp("u")),
                        self._mk(["v"], lambda b: b.lp("v")))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["A"], "identical")

    def test_two_universes_renamed_consistently(self):
        res = self.diff(
            self._mk(["u", "v"], lambda b: b.lmax(b.lp("u"), b.lp("v"))),
            self._mk(["v", "u"], lambda b: b.lmax(b.lp("v"), b.lp("u"))))
        self.assertTrue(res["root_content_equal"])

    def test_max_is_not_normalised(self):
        res = self.diff(
            self._mk(["u", "v"], lambda b: b.lmax(b.lp("u"), b.lp("v"))),
            self._mk(["u", "v"], lambda b: b.lmax(b.lp("v"), b.lp("u"))))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old"),
                         {"A": "root", "R": "derived"})

    def test_level_structure_matters(self):
        variants = [
            lambda b: b.lmax(b.lp("u"), b.lp("v")),
            lambda b: b.limax(b.lp("u"), b.lp("v")),
            lambda b: b.lmax(b.lp("u"), b.lp("u")),
            lambda b: b.lp("u"),
            lambda b: b.lp("v"),
            lambda b: b.lsucc(b.lp("u")),
            lambda b: b.lsucc(b.lsucc(b.lp("u"))),
            lambda b: 0,
            lambda b: b.lsucc(0),
            lambda b: b.lmax(b.lsucc(b.lp("u")), b.lp("v")),
            lambda b: b.lsucc(b.lmax(b.lp("u"), b.lp("v"))),
        ]
        hs = [self.hashes(self._mk(["u", "v"], v))["A"] for v in variants]
        self.assertEqual(len(set(hs)), len(variants))

    def test_number_of_level_params_matters(self):
        res = self.diff(self._mk(["u"], lambda b: b.lp("u")),
                        self._mk(["u", "v"], lambda b: b.lp("u")))
        self.assertEqual(self.classes(res, "old")["A"], "root")

    def test_level_arguments_of_const_matter(self):
        def mk(us):
            b = Builder()
            b.axiom("A", b.sort(b.lp("u")), lps=["u", "v"])
            b.defn("R", prop(b), b.const("A", us(b)), lps=["w"])
            return b
        same = self.diff(mk(lambda b: [b.lp("w"), 0]),
                         mk(lambda b: [b.lp("w"), 0]))
        self.assertTrue(same["root_content_equal"])
        res = self.diff(mk(lambda b: [b.lp("w"), 0]),
                        mk(lambda b: [0, b.lp("w")]))
        self.assertEqual(self.classes(res, "old"),
                         {"A": "identical", "R": "root"})

    def _shared(self, q_lps, q_level, order="PQ"):
        """P and Q are axioms; the type of Q is written with the level
        parameter ``q_level``.  When q_level is 'u', P and Q share one
        expression id for their type."""
        b = Builder()
        deep = lambda l: b.pi("x", b.sort(l), b.app(  # noqa: E731
            b.sort(l), b.const("E")))
        b.axiom("E", prop(b))
        tp = deep(b.lp("u"))
        tq = deep(b.lp(q_level))
        if q_level == "u":
            assert tp == tq
        decls = {"P": lambda: b.axiom("P", tp, lps=["u", "v"]),
                 "Q": lambda: b.axiom("Q", tq, lps=q_lps)}
        for k in order:
            decls[k]()
        b.defn("R", prop(b), b.app(b.const("P", [0, 0]),
                                   b.const("Q", [0, 0])))
        return b

    def test_shared_expression_with_different_level_param_order(self):
        for order in ("PQ", "QP"):
            # old: P.{u,v} : T(u) and Q.{v,u} : T(u), one shared expression
            # id, but u is parameter 0 for P and parameter 1 for Q.
            old = self._shared(["v", "u"], "u", order)
            hs = self.hashes(old)
            self.assertNotEqual(hs["P"], hs["Q"])
            # new: Q.{u,v} : T(v) is the same declaration as old Q.
            res = self.diff(old, self._shared(["u", "v"], "v", order))
            self.assertTrue(res["root_content_equal"])
            self.assertEqual(self.classes(res, "old")["Q"], "identical")
            # new: Q.{u,v} : T(u) is a different declaration (it equals P).
            res = self.diff(old, self._shared(["u", "v"], "u", order))
            self.assertFalse(res["root_content_equal"])
            self.assertEqual(self.classes(res, "old")["Q"], "root")
            self.assertEqual(self.classes(res, "old")["P"], "identical")
            # New Q has the content of old P, but P and Q are axioms and
            # both names exist on both sides: Q changed, it was not
            # renamed.  (By the name-free hash alone it is `renamed`.)
            self.assertEqual(self.classes(res, "new")["Q"], "root")
            self.assertEqual(
                res["beyond_spec"]["look_alikes"]["new"], {"Q": "renamed"})
            self.assertEqual(self.classes(res, "old")["R"], "derived")
            # The memo is still shared where that is sound: without the
            # self check the answers are the same.
            res2 = self.diff(old, self._shared(["u", "v"], "u", order),
                             self_check=False)
            self.assertEqual(res2["constants"], res["constants"])

    def test_shared_expression_every_position_of_the_level_param(self):
        # The level parameter sits in one specific place of the shared
        # expression: each place must make the memo depend on its position.
        atoms = {
            "sort": lambda b, l: b.sort(l),
            "const us": lambda b, l: b.const("E", [l]),
            "const us 2nd": lambda b, l: b.const("E2", [0, l]),
            "succ": lambda b, l: b.sort(b.lsucc(l)),
            "max": lambda b, l: b.sort(b.lmax(b.lsucc(0), l)),
            "imax": lambda b, l: b.sort(b.limax(l, 0)),
        }
        wraps = {
            "itself": lambda b, x: x,
            "app fn": lambda b, x: b.app(x, b.bvar(0)),
            "app arg": lambda b, x: b.app(b.bvar(0), x),
            "lam type": lambda b, x: b.lam("x", x, b.bvar(0)),
            "lam body": lambda b, x: b.lam("x", b.bvar(0), x),
            "pi type": lambda b, x: b.pi("x", x, b.bvar(0)),
            "pi body": lambda b, x: b.pi("x", b.bvar(0), x),
            "let type": lambda b, x: b.let("x", x, b.bvar(0), b.bvar(1)),
            "let value": lambda b, x: b.let("x", b.bvar(0), x, b.bvar(1)),
            "let body": lambda b, x: b.let("x", b.bvar(0), b.bvar(1), x),
            "proj": lambda b, x: b.proj("E", 0, x),
            "mdata": lambda b, x: b.mdata(x),
            "deep": lambda b, x: b.app(b.bvar(1), b.lam(
                "x", b.bvar(0), b.app(b.bvar(2), b.mdata(b.pi(
                    "y", b.bvar(0), b.app(b.bvar(3), x)))))),
        }

        def mk(atom, wrap, q_lps, q_level, as_value):
            b = Builder()
            b.axiom("E", b.sort(b.lp("u")), lps=["u"])
            b.axiom("E2", b.sort(b.lp("v")), lps=["u", "v"])
            tp = wrap(b, atom(b, b.lp("u")))
            tq = wrap(b, atom(b, b.lp(q_level)))
            if as_value:
                b.defn("P", prop(b), tp, lps=["u", "v"])
                b.defn("Q", prop(b), tq, lps=q_lps)
            else:
                b.axiom("P", tp, lps=["u", "v"])
                b.axiom("Q", tq, lps=q_lps)
            b.defn("R", prop(b), b.app(b.const("P", [0, 0]),
                                       b.const("Q", [0, 0])))
            return b

        for an, atom in atoms.items():
            for wn, wrap in wraps.items():
                for as_value in (False, True):
                    what = (an, wn, as_value)
                    old = mk(atom, wrap, ["v", "u"], "u", as_value)
                    hs = self.hashes(old)
                    self.assertNotEqual(hs["P"], hs["Q"], what)
                    # hashes without the self check must agree as well
                    ex = cd.Export(self.path(old))
                    ex.hash_closure(ex.closure(ex.find_one("R")))
                    self.assertEqual(
                        hs, dict((ex.render(n), h)
                                 for n, h in ex.ch.items()), what)
                    same = self.hashes(mk(atom, wrap, ["u", "v"], "v",
                                          as_value))
                    self.assertEqual(hs["Q"], same["Q"], what)
                    self.assertEqual(hs["R"], same["R"], what)
                    other = self.hashes(mk(atom, wrap, ["u", "v"], "u",
                                           as_value))
                    self.assertNotEqual(hs["Q"], other["Q"], what)
                    self.assertEqual(other["P"], other["Q"], what)

    def test_shared_expression_inside_inductive_block(self):
        # The same sharing problem between the members of one block: the
        # recursor has one more level parameter in front than the type.
        def mk(rec_lps, rec_level):
            b = Builder()
            N = b.const("N", [b.lp("u")])
            shared = b.pi("x", b.sort(b.lp("u")), b.bvar(0))
            rt = shared if rec_level == "u" else b.pi(
                "x", b.sort(b.lp(rec_level)), b.bvar(0))
            b.inductive(
                [{"name": "N", "lps": ["u"], "type": shared,
                  "ctors": ["N.mk"]}],
                [{"name": "N.mk", "lps": ["u"], "induct": "N", "type": N}],
                [{"name": "N.rec", "lps": rec_lps, "type": rt,
                  "numMinors": 1, "rules": [("N.mk", 0, rt)]}])
            b.defn("R", prop(b), b.const("N", [0]))
            return b
        a = self.hashes(mk(["w", "u"], "u"))   # rec uses its 2nd parameter
        c = self.hashes(mk(["u", "w"], "w"))   # the same, other names
        d = self.hashes(mk(["u", "w"], "u"))   # rec uses its 1st parameter
        self.assertEqual(a, dict((k, c[k]) for k in a))
        for m in ("N", "N.mk", "N.rec", "R"):
            self.assertNotEqual(a[m], d[m], m)
        res = self.diff(mk(["w", "u"], "u"), mk(["u", "w"], "u"))
        self.assertEqual(self.classes(res, "old")["N.rec"], "root")
        res = self.diff(mk(["w", "u"], "u"), mk(["u", "w"], "w"))
        self.assertTrue(res["root_content_equal"])

    def test_same_levelparams_share_hash(self):
        hs = self.hashes(self._shared(["u", "v"], "u"))
        self.assertEqual(hs["P"], hs["Q"])

    def test_unknown_level_param_is_an_error(self):
        b = Builder()
        b.axiom("R", b.sort(b.lp("u")), lps=["v"])
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("level param", str(cm.exception))

    def test_unknown_level_param_in_shared_expression_is_an_error(self):
        b = Builder()
        t = b.pi("x", b.sort(b.lp("u")), b.bvar(0))
        b.axiom("A", t, lps=["u"])
        b.axiom("B", t, lps=["w"])     # u is not a parameter of B
        b.defn("R", prop(b), b.app(b.const("A", [0]), b.const("B", [0])))
        with self.assertRaises(cd.Fatal):
            self.diff(b, b)


class TestInductive(Base):
    def _mk(self, T="N", succ_arg=None, dep=None, zero_type=None,
            use="type"):
        b = Builder()
        b.axiom("E", prop(b) if dep is None else dep(b))
        sa = None if succ_arg is None else succ_arg(b)
        zt = None if zero_type is None else zero_type(b)
        nat_like(b, T, succ_arg=sa, zero_type=zt)
        target = {"type": T, "ctor": T + ".succ", "rec": T + ".rec"}[use]
        us = [0] if use == "rec" else []
        b.defn("User", prop(b), b.const(target, us))
        b.defn("R", prop(b), b.const("User"))
        return b

    def test_block_identical_and_kinds(self):
        res = self.diff(self._mk(), self._mk())
        self.assertTrue(res["root_content_equal"])
        c = res["constants"]["old"]
        self.assertEqual(c["N"]["kind"], "inductive")
        self.assertEqual(c["N.zero"]["kind"], "ctor")
        self.assertEqual(c["N.succ"]["kind"], "ctor")
        self.assertEqual(c["N.rec"]["kind"], "rec")
        # the whole block is in the closure although only N is mentioned
        self.assertEqual(res["old"]["closure_size"], 6)
        self.assertEqual(set(self.classes(res, "old").values()),
                         {"identical"})

    def test_changed_constructor_type_makes_block_root(self):
        for use in ("type", "ctor", "rec"):
            res = self.diff(self._mk(use=use),
                            self._mk(succ_arg=lambda b: b.const("E"),
                                     use=use))
            self.assertFalse(res["root_content_equal"])
            for side in ("old", "new"):
                cl = self.classes(res, side)
                for m in ("N", "N.zero", "N.succ", "N.rec"):
                    self.assertEqual(cl[m], "root", (use, side, m))
                self.assertEqual(cl["User"], "derived")
                self.assertEqual(cl["R"], "derived")
                # E is referenced by the new block only
                self.assertEqual(cl.get("E"),
                                 "only" if side == "new" else None)
                for m in ("N", "N.zero", "N.succ", "N.rec"):
                    e = res["constants"][side][m]
                    # 3 other members of the block + User + R
                    self.assertEqual(e["impact"], 5)
                    # The specification's `minimal`, read literally: the
                    # other members of the block are changed dependencies.
                    self.assertFalse(e["minimal"])
                    # Blockwise: on the new side the block sits above E,
                    # which is `only`.
                    self.assertEqual(m in self.blockwise(res, side),
                                     side == "old")
                self.assertFalse(res["constants"][side]["User"]["minimal"])
                self.assertNotIn("User", self.blockwise(res, side))

    def test_block_derived_when_only_a_dependency_changed(self):
        res = self.diff(
            self._mk(succ_arg=lambda b: b.const("E")),
            self._mk(succ_arg=lambda b: b.const("E"),
                     dep=lambda b: b.app(prop(b), prop(b))))
        cl = self.classes(res, "old")
        self.assertEqual(cl["E"], "root")
        for m in ("N", "N.zero", "N.succ", "N.rec"):
            self.assertEqual(cl[m], "derived")
            self.assertFalse(res["constants"]["old"][m]["minimal"])
        self.assertTrue(res["constants"]["old"]["E"]["minimal"])
        # N block (4) + User + R depend on E
        self.assertEqual(res["constants"]["old"]["E"]["impact"], 6)

    def test_block_renamed_consistently(self):
        res = self.diff(self._mk("N"), self._mk("Other.M"))
        self.assertTrue(res["root_content_equal"])
        cl = self.classes(res, "old")
        for m in ("N", "N.zero", "N.succ", "N.rec"):
            self.assertEqual(cl[m], "renamed")
        self.assertEqual(cl["User"], "identical")
        self.assertEqual(self.classes(res, "new")["Other.M.succ"],
                         "renamed")

    def test_self_reference_is_positional_not_by_name(self):
        # N.succ : N -> N  versus  N.succ : E -> N are different blocks,
        # and so are "refers to itself" and "refers to a look-alike".
        def two(b, arg_of_second):
            b.axiom("E", prop(b))
            nat_like(b, "N")
            nat_like(b, "M", succ_arg=b.const(arg_of_second))
            b.defn("R", prop(b), b.app(b.const("N"), b.const("M")))
            return b
        hs = self.hashes(two(Builder(), "M"))
        self.assertEqual(hs["N"], hs["M"])
        self.assertEqual(hs["N.succ"], hs["M.succ"])
        self.assertEqual(hs["N.rec"], hs["M.rec"])
        self.assertNotEqual(hs["N"], hs["N.zero"])
        self.assertNotEqual(hs["N.zero"], hs["N.succ"])
        self.assertNotEqual(hs["N"], hs["N.rec"])
        hs = self.hashes(two(Builder(), "N"))
        self.assertNotEqual(hs["N"], hs["M"])
        self.assertNotEqual(hs["N.zero"], hs["M.zero"])
        self.assertNotEqual(hs["N.rec"], hs["M.rec"])

    def test_same_expression_inside_and_outside_a_block(self):
        # The expression `N` is hashed positionally inside the block of N
        # and by content outside.  A memo shared between the two would make
        # the outside hash independent of what N is.
        def mk(succ_arg, n_first):
            b = Builder()
            b.axiom("E", prop(b))
            if not n_first:
                b.defn("User", b.const("N"), b.const("N"))
            nat_like(b, "N", succ_arg=succ_arg(b))
            if n_first:
                b.defn("User", b.const("N"), b.const("N"))
            b.defn("R", prop(b), b.const("User"))
            return b
        for n_first in (True, False):
            h1 = self.hashes(mk(lambda b: None, n_first))
            h2 = self.hashes(mk(lambda b: b.const("E"), n_first))
            self.assertNotEqual(h1["N"], h2["N"])
            self.assertNotEqual(h1["User"], h2["User"])
            self.assertNotEqual(h1["R"], h2["R"])

    def test_numeric_fields_of_block_matter(self):
        def mk(**kw):
            b = Builder()
            N = b.const("N")
            t = {"name": "N", "type": b.sort(b.lsucc(0)), "ctors": ["N.mk"]}
            c = {"name": "N.mk", "induct": "N", "type": N}
            r = {"name": "N.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
                 "numMinors": 1, "rules": [("N.mk", 0, b.bvar(0))]}
            for k, v in kw.items():
                side, field = k.split("_", 1)
                {"t": t, "c": c, "r": r}[side][field] = v
            b.inductive([t], [c], [r])
            b.defn("R", prop(b), N)
            return b
        base = self.hashes(mk())
        for kw in ({"t_numParams": 1}, {"t_numIndices": 1},
                   {"t_isUnsafe": True}, {"c_numParams": 1},
                   {"c_numFields": 1}, {"r_numParams": 1},
                   {"r_numIndices": 1}, {"r_numMotives": 2},
                   {"r_numMinors": 2}, {"r_k": True},
                   {"r_lps": ["u", "v"]}, {"c_lps": ["u"]},
                   {"t_lps": ["u"]}):
            h = self.hashes(mk(**kw))
            for m in ("N", "N.mk", "N.rec", "R"):
                self.assertNotEqual(base[m], h[m], (kw, m))
            res = self.diff(mk(), mk(**kw))
            self.assertEqual(self.classes(res, "old")["N.mk"], "root", kw)
        # informational fields do not matter
        self.assertEqual(base, self.hashes(mk(c_cidx=5, t_isRec=True)))

    def test_rule_rhs_and_nfields_matter(self):
        def mk(nf, rhs):
            b = Builder()
            N = b.const("N")
            b.inductive(
                [{"name": "N", "type": b.sort(b.lsucc(0)),
                  "ctors": ["N.a", "N.b"]}],
                [{"name": "N.a", "induct": "N", "type": N},
                 {"name": "N.b", "induct": "N", "type": N, "cidx": 1}],
                [{"name": "N.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
                  "numMinors": 2,
                  "rules": [("N.a", 0, b.bvar(0)), ("N.b", nf, rhs(b))]}])
            b.defn("R", prop(b), N)
            return b
        base = self.hashes(mk(0, lambda b: b.bvar(1)))
        self.assertNotEqual(base["N"],
                            self.hashes(mk(1, lambda b: b.bvar(1)))["N"])
        self.assertNotEqual(base["N"],
                            self.hashes(mk(0, lambda b: b.bvar(2)))["N"])
        res = self.diff(mk(0, lambda b: b.bvar(1)),
                        mk(0, lambda b: b.bvar(2)))
        self.assertEqual(set(self.classes(res, "old").values()),
                         {"root", "derived"})
        self.assertEqual(self.classes(res, "old")["N.a"], "root")

    def test_rule_rhs_dependency_is_in_closure(self):
        b = Builder()
        N = b.const("N")
        b.axiom("InRhs", prop(b))
        b.inductive(
            [{"name": "N", "type": b.sort(b.lsucc(0)), "ctors": ["N.a"]}],
            [{"name": "N.a", "induct": "N", "type": N}],
            [{"name": "N.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
              "numMinors": 1, "rules": [("N.a", 0, b.const("InRhs"))]}])
        b.defn("R", prop(b), N)
        res = self.diff(b, b)
        self.assertIn("InRhs", res["constants"]["old"])

    def test_constructor_order_matters(self):
        def mk(order):
            b = Builder()
            N = b.const("N")
            ta = b.pi("x", N, N)
            b.inductive(
                [{"name": "N", "type": b.sort(b.lsucc(0)),
                  "ctors": ["N." + c for c in order]}],
                [{"name": "N.a", "induct": "N", "type": N},
                 {"name": "N.b", "induct": "N", "type": ta, "numFields": 1}],
                [])
            b.defn("R", prop(b), b.const("N.a"))
            return b
        res = self.diff(mk("ab"), mk("ba"))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["N"], "root")

    def test_mutual_block(self):
        def mk(swap_names=False, leaf="E"):
            b = Builder()
            b.axiom("E", prop(b))
            b.axiom("F", b.app(prop(b), prop(b)))
            A, Bn = ("B", "A") if swap_names else ("A", "B")
            cA, cB = b.const(A), b.const(Bn)
            b.inductive(
                [{"name": A, "type": b.sort(b.lsucc(0)),
                  "ctors": [A + ".mk"]},
                 {"name": Bn, "type": b.sort(b.lsucc(0)),
                  "ctors": [Bn + ".mk", Bn + ".leaf"]}],
                [{"name": A + ".mk", "induct": A, "numFields": 1,
                  "type": b.pi("x", cB, cA)},
                 {"name": Bn + ".mk", "induct": Bn, "numFields": 1,
                  "type": b.pi("x", cA, cB)},
                 {"name": Bn + ".leaf", "induct": Bn, "cidx": 1,
                  "numFields": 1, "type": b.pi("x", b.const(leaf), cB)}],
                [{"name": A + ".rec", "lps": ["u"],
                  "type": b.pi("m", cA, b.sort(b.lp("u"))),
                  "numMotives": 2, "numMinors": 3,
                  "rules": [(A + ".mk", 1, b.bvar(0))]},
                 {"name": Bn + ".rec", "lps": ["u"],
                  "type": b.pi("m", cB, b.sort(b.lp("u"))),
                  "numMotives": 2, "numMinors": 3,
                  "rules": [(Bn + ".mk", 1, b.bvar(0)),
                            (Bn + ".leaf", 1, b.bvar(1))]}])
            b.defn("R", prop(b), b.const("A"))
            return b
        res = self.diff(mk(), mk())
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(res["old"]["closure_size"], 9)  # 7 + E + R; no F
        self.assertNotIn("F", res["constants"]["old"])
        # Same block with the names A and B exchanged: R now points at the
        # other type, so it is not the same statement.  Old A has the
        # content of new B, but new A still exists and is something else:
        # the types were exchanged, not renamed, so A is `root` (it used
        # to be `renamed`, by the name-free hash alone).
        res = self.diff(mk(), mk(swap_names=True))
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        self.assertEqual(cl["A"], "root")
        self.assertEqual(cl["B"], "root")
        self.assertEqual(cl["B.leaf"], "only")
        self.assertEqual(cl["R"], "derived")
        la = res["beyond_spec"]["look_alikes"]["old"]
        self.assertEqual(la["A"], "renamed")
        self.assertEqual(la["B.leaf"], "renamed")
        self.assertNotIn("R", la)
        # A constructor argument changed: the whole block is root.
        res = self.diff(mk(), mk(leaf="F"))
        cl = self.classes(res, "new")
        for m in ("A", "B", "A.mk", "B.mk", "B.leaf", "A.rec", "B.rec"):
            self.assertEqual(cl[m], "root")
        self.assertEqual(cl["F"], "only")
        self.assertEqual(self.classes(res, "old")["E"], "only")

    def test_nested_inductive_rule_for_foreign_constructor(self):
        # The auxiliary recursor of a nested inductive has rules for the
        # constructors of the type it is nested in.  That constructor is a
        # dependency and is hashed by content, like any other reference.
        def mk(L="L", nil_extra=False, declare=True, rule_ctor=None):
            b = Builder()
            b.axiom("E", prop(b))
            if declare:
                cL = b.const(L)
                b.inductive(
                    [{"name": L, "type": b.sort(b.lsucc(0)),
                      "ctors": [L + ".nil", L + ".one"]}],
                    [{"name": L + ".nil", "induct": L,
                      "type": b.pi("x", b.const("E"), cL)
                      if nil_extra else cL},
                     {"name": L + ".one", "induct": L, "cidx": 1,
                      "type": b.pi("x", cL, cL)}], [])
            T = b.const("T")
            b.inductive(
                [{"name": "T", "type": b.sort(b.lsucc(0)),
                  "ctors": ["T.mk"]}],
                [{"name": "T.mk", "induct": "T", "type": T}],
                [{"name": "T.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
                  "numMinors": 1, "rules": [("T.mk", 0, b.bvar(0))]},
                 {"name": "T.rec_1", "lps": ["u"],
                  "type": b.pi("x", T, b.sort(b.lp("u"))), "numMinors": 1,
                  "rules": [(rule_ctor or (L + ".nil"), 0, b.bvar(1))]}])
            b.defn("R", prop(b), T)
            return b
        res = self.diff(mk(), mk())
        self.assertTrue(res["root_content_equal"])
        # L is in the closure only through the rule's constructor
        self.assertEqual(sorted(res["constants"]["old"]), sorted(
            ["L", "L.nil", "L.one", "R", "T", "T.mk", "T.rec", "T.rec_1"]))
        res = self.diff(mk(), mk(L="M"))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["L.nil"], "renamed")
        self.assertEqual(self.classes(res, "old")["T.rec_1"], "identical")
        res = self.diff(mk(), mk(nil_extra=True))
        cl = self.classes(res, "new")
        self.assertEqual(cl["L"], "root")
        self.assertEqual(cl["E"], "only")
        for m in ("T", "T.mk", "T.rec", "T.rec_1"):
            self.assertEqual(cl[m], "derived")
        # the rule now names the other constructor of L
        res = self.diff(mk(), mk(rule_ctor="L.one"))
        cl = self.classes(res, "old")
        self.assertEqual(cl["L"], "identical")
        for m in ("T", "T.mk", "T.rec", "T.rec_1"):
            self.assertEqual(cl[m], "root")
        # ... or a constructor of the block itself instead of a foreign one
        res = self.diff(mk(), mk(rule_ctor="T.mk"))
        self.assertEqual(self.classes(res, "old")["T"], "root")
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(mk(), mk(declare=False))
        self.assertIn("L.nil", str(cm.exception))

    def test_malformed_blocks_are_errors(self):
        def mk(kind):
            b = Builder()
            N = b.const("N")
            types = [{"name": "N", "type": b.sort(b.lsucc(0)),
                      "ctors": ["N.a"]}]
            ctors = [{"name": "N.a", "induct": "N", "type": N}]
            recs = []
            if kind == "missing ctor":
                ctors = []
            elif kind == "orphan ctor":
                ctors.append({"name": "N.b", "induct": "N", "type": N})
            elif kind == "wrong induct":
                ctors[0]["induct"] = "M"
            elif kind == "no types":
                types, ctors = [], []
            b.inductive(types, ctors, recs)
            b.defn("R", prop(b), N)
            return b
        for kind in ("missing ctor", "orphan ctor", "wrong induct",
                     "no types"):
            with self.assertRaises(cd.Fatal, msg=kind):
                cd.Export(self.path(mk(kind)))


class TestQuot(Base):
    def _mk(self, lift_extra=False, names=("Quot", "Quot.mk", "Quot.lift",
                                           "Quot.ind"), eq_changed=False):
        b = Builder()
        u, v = b.lp("u"), b.lp("v")
        b.axiom("Eq", b.app(prop(b), prop(b)) if eq_changed else prop(b))
        Q = b.const(names[0], [u])
        b.quot(names[0], b.pi("a", b.sort(u), b.sort(u)), "type", ["u"])
        b.quot(names[1], b.pi("a", b.sort(u), Q), "ctor", ["u"])
        lift = b.pi("a", b.sort(u), b.pi("b", b.sort(v),
                                         b.app(b.const("Eq"), Q)))
        if lift_extra:
            lift = b.pi("c", prop(b), lift)
        b.quot(names[2], lift, "lift", ["u", "v"])
        b.quot(names[3], b.pi("a", Q, b.app(b.const(names[1], [u]),
                                            b.bvar(0))), "ind", ["u"])
        b.defn("R", prop(b), b.const(names[0], [0]))
        return b

    def test_quot_block(self):
        res = self.diff(self._mk(), self._mk())
        self.assertTrue(res["root_content_equal"])
        # all four quot constants and Eq are in the closure
        self.assertEqual(res["old"]["closure_size"], 6)
        self.assertEqual(res["constants"]["old"]["Quot.lift"]["kind"],
                         "quot")
        hs = self.hashes(self._mk())
        self.assertEqual(len(set(hs.values())), 6)

    def test_quot_change_makes_block_root(self):
        res = self.diff(self._mk(), self._mk(lift_extra=True))
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        for m in ("Quot", "Quot.mk", "Quot.lift", "Quot.ind"):
            self.assertEqual(cl[m], "root")
            self.assertFalse(res["constants"]["old"][m]["minimal"])
            self.assertIn(m, self.blockwise(res, "old"))
            self.assertEqual(res["constants"]["old"][m]["impact"], 4)
        self.assertEqual(cl["R"], "derived")
        self.assertEqual(cl["Eq"], "identical")

    def test_quot_derived(self):
        res = self.diff(self._mk(), self._mk(eq_changed=True))
        cl = self.classes(res, "old")
        self.assertEqual(cl["Eq"], "root")
        for m in ("Quot", "Quot.mk", "Quot.lift", "Quot.ind"):
            self.assertEqual(cl[m], "derived")

    def test_quot_renamed(self):
        res = self.diff(self._mk(), self._mk(
            names=("Q", "Q.mk", "Q.lift", "Q.ind")), "R", "R")
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["Quot.ind"], "renamed")

    def test_duplicate_quot_kind_is_an_error(self):
        b = Builder()
        b.quot("Q1", prop(b), "type")
        b.quot("Q2", prop(b), "type")
        with self.assertRaises(cd.Fatal):
            cd.Export(self.path(b))


class TestClassification(Base):
    def test_only(self):
        def mk(extra):
            b = Builder()
            b.axiom("E", prop(b))
            if extra:
                b.axiom("X", b.app(prop(b), prop(b)))
                b.defn("R", prop(b), b.app(b.const("E"), b.const("X")))
            else:
                b.defn("R", prop(b), b.app(b.const("E"), b.const("E")))
            return b
        res = self.diff(mk(True), mk(False))
        self.assertEqual(self.classes(res, "old"),
                         {"E": "identical", "X": "only", "R": "root"})
        self.assertEqual(self.classes(res, "new"),
                         {"E": "identical", "R": "root"})
        x = res["constants"]["old"]["X"]
        self.assertEqual((x["impact"], x["minimal"]), (1, True))
        self.assertEqual(res["counts"]["old"],
                         {"identical": 1, "renamed": 0, "derived": 0,
                          "root": 1, "only": 1})

    def test_missing_dependency_is_an_error(self):
        b = Builder()
        b.axiom("E", prop(b))
        b.defn("R", prop(b), b.app(b.const("E"), b.const("Ghost.x")))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("Ghost.x", str(cm.exception))
        self.assertIn("missing dependency", str(cm.exception))

    def test_missing_proj_type_is_an_error(self):
        b = Builder()
        b.defn("R", prop(b), b.proj("Ghost", 0, b.bvar(0)))
        with self.assertRaises(cd.Fatal):
            self.diff(b, b)

    def test_missing_dependency_deep_in_closure(self):
        b = Builder()
        b.defn("A", prop(b), b.const("Ghost"))
        b.thm("T", b.const("A"), b.bvar(0))
        b.defn("R", prop(b), b.const("T"))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(chain(Builder()), b)
        self.assertIn("Ghost", str(cm.exception))

    def test_unknown_root_is_an_error(self):
        with self.assertRaises(cd.Fatal):
            self.diff(chain(Builder()), chain(Builder()), "Nope")

    def test_cycle_is_an_error_naming_the_cycle(self):
        b = Builder()
        b.defn("A", prop(b), b.const("B"))
        b.defn("B", prop(b), b.const("C"))
        b.defn("C", prop(b), b.const("A"))
        b.defn("R", prop(b), b.const("A"))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        msg = str(cm.exception)
        self.assertIn("cycle", msg)
        self.assertIn("A -> B -> C -> A", msg)
        b = Builder()
        b.defn("R", prop(b), b.const("R"))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("R -> R", str(cm.exception))

    def test_cycle_through_a_proof_is_fine(self):
        b = Builder()
        b.thm("T", prop(b), b.const("R"))
        b.defn("R", prop(b), b.const("T"))
        self.assertTrue(self.diff(b, b)["root_content_equal"])

    def test_swapped_contents_are_renamed(self):
        def mk(a_body, b_body):
            b = Builder()
            b.axiom("E", prop(b))
            b.defn("A", prop(b), a_body(b))
            b.defn("B", prop(b), b_body(b))
            b.defn("R", prop(b), b.app(b.const("A"), b.const("B")))
            return b
        x = lambda b: b.app(b.const("E"), b.bvar(0))  # noqa: E731
        y = lambda b: b.app(b.const("E"), b.bvar(1))  # noqa: E731
        res = self.diff(mk(x, y), mk(y, x))
        cl = self.classes(res, "old")
        self.assertEqual(cl["A"], "renamed")
        self.assertEqual(cl["B"], "renamed")
        # R's own body is unchanged, what it refers to is not.
        self.assertEqual(cl["R"], "derived")
        self.assertFalse(res["root_content_equal"])
        self.assertTrue(res["constants"]["old"]["R"]["minimal"])

    def test_derived_accepts_reference_equal_by_content(self):
        # R refers to X in old and to Y in new; X and Y have equal content
        # (rename), and R also refers to D whose body changed.
        def mk(xname, dbody):
            b = Builder()
            b.axiom("E", prop(b))
            b.defn(xname, prop(b), b.app(b.const("E"), b.const("E")))
            b.defn("D", prop(b), dbody(b))
            b.defn("R", prop(b), b.app(b.const(xname), b.const("D")))
            return b
        res = self.diff(mk("X", lambda b: b.bvar(0)),
                        mk("Y", lambda b: b.bvar(1)))
        cl = self.classes(res, "old")
        self.assertEqual(cl, {"E": "identical", "X": "renamed",
                              "D": "root", "R": "derived"})

    def test_reference_to_other_constant_is_root(self):
        def mk(target):
            b = Builder()
            b.axiom("E", prop(b))
            b.axiom("F", b.app(prop(b), prop(b)))
            b.defn("M", prop(b), b.const(target))
            b.defn("R", prop(b), b.app(b.const("M"), b.app(
                b.const("E"), b.const("F"))))
            return b
        res = self.diff(mk("E"), mk("F"))
        cl = self.classes(res, "old")
        self.assertEqual(cl, {"E": "identical", "F": "identical",
                              "M": "root", "R": "derived"})

    def test_diamond_impact_and_minimal(self):
        #        R
        #       / \
        #      B   C --- G (changed too, below C only)
        #       \ /
        #        D (changed)
        #        |
        #        E
        def mk(changed):
            b = Builder()
            P = prop(b)
            b.axiom("E", P)
            b.defn("D", P, b.app(b.const("E"), b.bvar(1 if changed else 0)))
            b.defn("G", P, b.bvar(3 if changed else 2))
            b.defn("B", P, b.const("D"))
            b.defn("C", P, b.app(b.const("D"), b.const("G")))
            b.defn("R", P, b.app(b.const("B"), b.const("C")))
            return b
        res = self.diff(mk(False), mk(True))
        for side in ("old", "new"):
            c = res["constants"][side]
            self.assertEqual(c["E"]["class"], "identical")
            self.assertEqual(
                (c["D"]["class"], c["D"]["impact"], c["D"]["minimal"]),
                ("root", 3, True))
            self.assertEqual(
                (c["G"]["class"], c["G"]["impact"], c["G"]["minimal"]),
                ("root", 2, True))
            self.assertEqual(
                (c["B"]["class"], c["B"]["impact"], c["B"]["minimal"]),
                ("derived", 1, False))
            self.assertEqual(
                (c["C"]["class"], c["C"]["impact"], c["C"]["minimal"]),
                ("derived", 1, False))
            self.assertEqual(
                (c["R"]["class"], c["R"]["impact"], c["R"]["minimal"]),
                ("derived", 0, False))
            self.assertEqual(res["counts"][side],
                             {"identical": 1, "renamed": 0, "derived": 3,
                              "root": 2, "only": 0})
        # the summary lists the minimal ones, larger impact first
        tail = self.summary.split("old side, changed constants that are "
                                  "minimal")[1]
        self.assertLess(tail.index(" D\n"), tail.index(" G\n"))

    def test_impact_counts_identical_dependents_too(self):
        # T is a theorem whose type mentions D only; its dependents count
        # for the impact of D whatever their class.
        b1 = chain(Builder())
        b = Builder()
        b2 = chain(b, body_of_D=b.bvar(7))
        res = self.diff(b1, b2)
        d = res["constants"]["old"]["D"]
        self.assertEqual((d["impact"], d["minimal"]), (2, True))


class TestAudit(Base):
    """The term-by-term audit must stop the run when the hashes are wrong.
    The hashing code is sabotaged on purpose and the self check is off."""

    def _patch(self, obj, attr, value):
        old = getattr(obj, attr)
        setattr(obj, attr, value)
        self.addCleanup(setattr, obj, attr, old)

    def test_audit_catches_a_memo_that_ignores_level_params(self):
        def mk(q_lps):
            b = Builder()
            t = b.pi("x", b.sort(b.lp("u")), b.bvar(0))
            b.axiom("P", t, lps=["u", "v"])
            b.axiom("Q", t, lps=q_lps)
            b.defn("R", prop(b), b.app(b.const("P", [0, 0]),
                                       b.const("Q", [0, 0])))
            return b
        # honest run: Q differs
        res = self.diff(mk(["v", "u"]), mk(["u", "v"]), self_check=False)
        self.assertEqual(self.classes(res, "old")["Q"], "root")

        def one_table(self_, sid):
            t = self_.registry.setdefault("broken", {})
            self_[sid] = t
            return t
        self._patch(cd._TableMap, "__missing__", one_table)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(mk(["v", "u"]), mk(["u", "v"]), self_check=False)
        self.assertIn("same content hash", str(cm.exception))
        # ... and so does the self check, earlier
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(mk(["v", "u"]), mk(["u", "v"]), self_check=True)
        self.assertIn("self-check", str(cm.exception))

    def test_audit_catches_a_hash_that_ignores_the_term(self):
        b = Builder()
        new = chain(b, body_of_D=b.app(b.const("E"), b.const("E")))
        self._patch(cd.Export, "hash_expr",
                    lambda self_, root, pm, lm, refb: b"\0" * cd.DIGEST)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(chain(Builder()), new, self_check=False)
        self.assertIn("same content hash", str(cm.exception))

    def test_audit_catches_a_hash_that_ignores_what_is_referenced(self):
        # R is literally the same in both files but D below it changed.  A
        # hash that forgets which constant a reference points to calls the
        # two R equal; the audit must not accept "same name" as a match.
        # (The new body of D is a lambda so that, under the sabotage, it
        # collides with nothing: only E, T and R are hash-equal pairs.)
        b = Builder()
        new = chain(b, body_of_D=b.lam("x", b.const("E"), b.bvar(0)))

        def blind(self_, nid):
            r = self_[nid] = cd._ref(b"G")
            return r
        self._patch(cd._RefMap, "__missing__", blind)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(chain(Builder()), new, self_check=False)
        self.assertIn("same content hash", str(cm.exception))

    def test_audit_catches_a_block_hash_that_ignores_constructors(self):
        def mk(arg):
            b = Builder()
            b.axiom("E", prop(b))
            nat_like(b, "N", succ_arg=None if arg is None else b.const(arg))
            b.defn("R", prop(b), b.const("N"))
            return b
        real = cd.henc

        def weak(*parts):
            if parts and parts[0] == "BH":
                return real("BH")
            return real(*parts)
        self._patch(cd, "henc", weak)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(mk(None), mk("E"), self_check=False)
        self.assertIn("same content hash", str(cm.exception))

    def test_audit_passes_on_renames(self):
        def mk(T, d):
            b = Builder()
            nat_like(b, T)
            b.defn(d, prop(b), b.const(T + ".succ"))
            b.defn("R", prop(b), b.app(b.const(d), b.const(T + ".rec",
                                                         [0])))
            return b
        res = self.diff(mk("N", "D"), mk("M", "D2"), self_check=False)
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(res["counts"]["old"]["renamed"], 5)


class TestNames(Base):
    def test_rendering(self):
        b = Builder()
        P = prop(b)
        n1 = b.name_parts(["_private", "Mod", 0, "foo"])
        n2 = b.name_parts(["a.b", "", "c"])
        b.axiom(n1, P)
        b.axiom(n2, P)
        b.defn("R", P, b.app(b.const(n1), b.const(n2)))
        res = self.diff(b, b)
        self.assertEqual(sorted(res["constants"]["old"]),
                         sorted(["_private.Mod.0.foo",
                                 "\u00aba.b\u00bb.\u00ab\u00bb.c", "R"]))

    def test_anonymous_name(self):
        b = Builder()
        b.axiom(0, prop(b))
        b.defn("R", prop(b), b.const(0))
        res = self.diff(b, b)
        self.assertIn("[anonymous]", res["constants"]["old"])

    def test_ambiguous_rendering_is_an_error(self):
        b = Builder()
        P = prop(b)
        n1 = b.name_parts(["A", 1])
        n2 = b.name_parts(["A", "1"])
        b.axiom(n1, P)
        b.axiom(n2, b.app(P, P))
        b.defn("R", P, b.app(b.const(n1), b.const(n2)))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("A.1", str(cm.exception))


class TestMalformedInput(Base):
    def _raw(self, lines):
        b = Builder()
        b.lines += [json.dumps(l) if not isinstance(l, str) else l
                    for l in lines]
        return self.path(b)

    def test_bad_records(self):
        bad = [
            [{"ie": 1, "bvar": 0}],                        # not dense
            [{"ie": 0, "app": {"fn": 0, "arg": 0}}],       # self reference
            [{"ie": 0, "app": {"fn": 1, "arg": 1}}],       # forward
            [{"ie": 0, "app": {"fn": -1, "arg": -1}}],
            [{"ie": 0, "weird": 0}],
            [{"ie": 0, "sort": 5}],
            [{"ie": 0, "const": {"name": 9, "us": []}}],
            [{"il": 2, "succ": 0}],
            [{"il": 1, "succ": 1}],
            [{"in": 1, "str": {"pre": 1, "str": "x"}}],
            [{"in": 2, "str": {"pre": 0, "str": "x"}}],
            [{"strange": {}}],
            ["{not json"],
            ["[1, 2]"],
            [{"ie": 0, "bvar": 0},
             {"axiom": {"name": 0, "levelParams": [], "type": 0}}],
            [{"ie": 0, "bvar": 0},
             {"axiom": {"name": 0, "levelParams": [], "type": 3,
                        "isUnsafe": False}}],
            [{"ie": 0, "bvar": 0},
             {"axiom": {"name": 0, "levelParams": [], "type": 0,
                        "isUnsafe": False}},
             {"axiom": {"name": 0, "levelParams": [], "type": 0,
                        "isUnsafe": False}}],
            [{"in": 1, "str": {"pre": 0, "str": "u"}},
             {"ie": 0, "bvar": 0},
             {"axiom": {"name": 0, "levelParams": [1, 1], "type": 0,
                        "isUnsafe": False}}],
        ]
        for lines in bad:
            with self.assertRaises(cd.Fatal, msg=repr(lines)):
                cd.Export(self._raw(lines))

    def test_missing_meta_and_wrong_format(self):
        p = os.path.join(self.dir, "nometa.ndjson")
        with open(p, "w") as f:
            f.write('{"ie":0,"bvar":0}\n')
        with self.assertRaises(cd.Fatal):
            cd.Export(p)
        with self.assertRaises(cd.Fatal):
            cd.Export(self.path(Builder(fmt="2.0.0")))
        with self.assertRaises(cd.Fatal):
            cd.Export(os.path.join(self.dir, "does-not-exist.ndjson"))

    def test_blank_lines_are_skipped(self):
        b = chain(Builder())
        b.lines.insert(3, "")
        b.lines.append("")
        self.assertTrue(self.diff(b, chain(Builder()))["root_content_equal"])


class TestCommandLine(Base):
    def _run(self, *args):
        return subprocess.run([sys.executable, "-I", SCRIPT] + list(args),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              universal_newlines=True)

    def test_diff_cli(self):
        old = self.path(chain(Builder()))
        b = Builder()
        new = self.path(chain(b, body_of_D=b.bvar(3)))
        out = os.path.join(self.dir, "cli.json")
        r = self._run("diff", old, new, "--root-old", "R", "--root-new", "R",
                      "--json", out)
        self.assertEqual(r.returncode, 0, r.stderr)   # 0 although different
        with open(out, encoding="utf-8") as f:
            res = json.load(f)
        self.assertEqual(sorted(res), sorted(
            ["format", "old", "new", "root_content_equal", "counts",
             "constants", "beyond_spec"]))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(res["constants"]["old"]["D"],
                         {"kind": "def", "class": "root", "impact": 2,
                          "minimal": True})
        self.assertEqual(res["constants"]["old"]["E"],
                         {"kind": "axiom", "class": "identical"})
        self.assertIn("root content equal: NO", r.stdout)
        self.assertIn("closure of 4 constants", r.stdout)
        r = self._run("diff", old, new, "--root-old", "R", "--root-new", "R",
                      "--json", out, "--self-check")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_cli_errors_are_nonzero(self):
        old = self.path(chain(Builder()))
        b = Builder()
        b.defn("R", prop(b), b.const("Ghost"))
        new = self.path(b)
        out = os.path.join(self.dir, "cli.json")
        r = self._run("diff", old, new, "--root-old", "R", "--root-new", "R",
                      "--json", out)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("Ghost", r.stderr)
        self.assertFalse(os.path.exists(out))
        r = self._run("diff", old, old, "--root-old", "R", "--root-new",
                      "Missing", "--json", out)
        self.assertNotEqual(r.returncode, 0)
        r = self._run("show", old, "Missing")
        self.assertNotEqual(r.returncode, 0)

    def test_show_cli(self):
        b = Builder()
        u = b.lp("u")
        b.axiom("E", prop(b))
        b.defn("My.def", b.pi("x", b.sort(b.lmax(u, b.lsucc(0))),
                              b.const("E"), "implicit"),
               b.lam("x", b.sort(u), b.let(
                   "y", b.const("E"), b.nat(42),
                   b.app(b.const("My.def", [u]), b.bvar(0), b.strv("s"),
                         b.proj("E", 2, b.bvar(1)))), "instImplicit"),
               lps=["u"], hints={"regular": 3})
        nat_like(b, "N")
        p = self.path(b)
        r = self._run("show", p, "My.def")
        self.assertEqual(r.returncode, 0, r.stderr)
        o = r.stdout
        self.assertIn("def My.def", o)
        self.assertIn("levelParams: [u]", o)
        self.assertIn("safety", o)
        self.assertIn("(pi {x : (Sort (max u 1))} E)", o)
        self.assertIn('(lam [x : (Sort u)] (let (y : E := 42) '
                      '(My.def.{u} #0 "s" (proj E 2 #1))))', o)
        r = self._run("show", p, "My.def", "--max-nodes", "3")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("...", r.stdout)
        self.assertIn("cut after 3 nodes", r.stdout)
        r = self._run("show", p, "N.succ")
        self.assertEqual(r.returncode, 0, r.stderr)
        o = r.stdout
        self.assertIn("inductive block", o)
        self.assertIn("inductive N", o)
        self.assertIn("ctor N.zero", o)
        self.assertIn("ctor N.succ   <== requested", o)
        self.assertIn("rec N.rec", o)
        self.assertIn("rule N.succ nfields=1", o)
        self.assertIn("numFields=1", o)
        self.assertIn("(pi (n : N) N)", o)
        r = self._run("show", p, "E")
        self.assertIn("axiom E", r.stdout)
        self.assertIn("isUnsafe=false", r.stdout)


# ----------------------------------------------------------------------
# Regression tests for the review findings.

def twins(b, kind, names=("a", "b")):
    """Two (or more) distinct constants with exactly the same content."""
    T = b.sort(b.lsucc(0))
    if kind == "axiom":
        for n in names:
            b.axiom(n, T)
    elif kind == "opaque":
        b.axiom("z", T)
        for n in names:
            b.opaque(n, T, b.const("z"))
    elif kind == "inductive":
        for n in names:
            nat_like(b, n)
    elif kind == "def":
        b.axiom("z", T)
        for n in names:
            b.defn(n, T, b.const("z"))
    elif kind == "thm":
        b.axiom("z", prop(b))
        for n in names:
            b.thm(n, b.const("z"), b.bvar(0))
    else:
        raise AssertionError(kind)


class TestLookAlikes(Base):
    """Finding: the name-free content hash identifies DISTINCT constants
    of equal content, so `P a a` and `P a b` were reported identical.  For
    axioms, opaque constants and inductive types that is a false
    "identical"; for definitions and theorems it is harmless."""

    def _mk(self, kind, first, second, declare=("a", "b")):
        b = Builder()
        twins(b, kind, declare)
        b.axiom("P", b.pi("x", prop(b), b.pi("y", prop(b), prop(b))))
        b.defn("R", prop(b), b.app(b.const("P"), b.const(first),
                                   b.const(second)))
        return b

    def test_twins_have_equal_name_free_hashes(self):
        for kind in ("axiom", "opaque", "inductive", "def", "thm"):
            hs = self.hashes(self._mk(kind, "a", "b"))
            self.assertEqual(hs["a"], hs["b"], kind)

    def test_generative_twins_are_not_interchangeable(self):
        for kind in ("axiom", "opaque", "inductive"):
            # R := P a a  versus  R := P a b
            res = self.diff(self._mk(kind, "a", "a"),
                            self._mk(kind, "a", "b"))
            self.assertFalse(res["root_content_equal"], kind)
            self.assertIn("root content equal: NO", self.summary)
            self.assertIn("look-alike", self.summary)
            for side in ("old", "new"):
                cl = self.classes(res, side)
                self.assertEqual(cl["R"], "root", (kind, side))
                self.assertEqual(cl["a"], "identical", (kind, side))
                self.assertEqual(cl["P"], "identical", (kind, side))
            # b is new in the new closure; it is not "a renamed"
            self.assertEqual(self.classes(res, "new")["b"], "only", kind)
            self.assertNotIn("b", self.classes(res, "old"))
            bs = res["beyond_spec"]
            # the specification's literal formulas would have said "same"
            self.assertTrue(bs["root_ch_equal"], kind)
            self.assertEqual(bs["look_alikes"]["old"], {"R": "identical"})
            self.assertEqual(bs["look_alikes"]["new"]["R"], "identical")
            self.assertEqual(bs["look_alikes"]["new"]["b"], "renamed")

    def test_generative_twins_swapped_or_collapsed(self):
        for kind in ("axiom", "opaque", "inductive"):
            # R := P a b  versus  R := P b a: every name is on both sides
            res = self.diff(self._mk(kind, "a", "b"),
                            self._mk(kind, "b", "a"))
            self.assertFalse(res["root_content_equal"], kind)
            for side in ("old", "new"):
                cl = self.classes(res, side)
                self.assertEqual((cl["a"], cl["b"], cl["R"]),
                                 ("identical", "identical", "root"), kind)
            # R := P a b  versus  R := P a a: b left the closure and is
            # NOT renamed, although new a has its content
            res = self.diff(self._mk(kind, "a", "b"),
                            self._mk(kind, "a", "a"))
            self.assertFalse(res["root_content_equal"], kind)
            self.assertEqual(self.classes(res, "old")["b"], "only", kind)
            self.assertEqual(self.classes(res, "old")["R"], "root", kind)
            self.assertEqual(self.classes(res, "new")["R"], "root", kind)
            self.assertEqual(res["counts"]["old"]["renamed"], 0)

    def test_definition_and_theorem_twins_stay_interchangeable(self):
        # Two definitions with the same body unfold to the same term and
        # two theorems with the same statement prove the same proposition:
        # exchanging them does not change what R means.
        for kind in ("def", "thm"):
            res = self.diff(self._mk(kind, "a", "a"),
                            self._mk(kind, "a", "b"))
            self.assertTrue(res["root_content_equal"], kind)
            self.assertEqual(self.classes(res, "old")["R"], "identical")
            self.assertEqual(self.classes(res, "new")["b"], "renamed")
            self.assertEqual(res["beyond_spec"]["renamed_as"]["new"],
                             {"b": ["a"]})
            self.assertEqual(res["beyond_spec"]["look_alikes"],
                             {"old": {}, "new": {}})

    def test_definitions_over_generative_twins_are_told_apart(self):
        def mk(second):
            b = Builder()
            twins(b, "axiom")
            b.defn("da", prop(b), b.const("a"))
            b.defn("db", prop(b), b.const("b"))
            b.defn("R", prop(b), b.app(b.const("da"), b.const(second)))
            return b
        self.assertEqual(self.hashes(mk("db"))["da"],
                         self.hashes(mk("db"))["db"])
        res = self.diff(mk("da"), mk("db"))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["R"], "root")
        self.assertEqual(self.classes(res, "new")["db"], "only")

    def test_fresh_rename_is_still_a_rename(self):
        for kind in ("axiom", "opaque", "inductive"):
            res = self.diff(self._mk(kind, "a", "a", declare=("a",)),
                            self._mk(kind, "c", "c", declare=("c",)))
            self.assertTrue(res["root_content_equal"], kind)
            self.assertEqual(self.classes(res, "old")["a"], "renamed")
            self.assertEqual(self.classes(res, "new")["c"], "renamed")
            self.assertEqual(self.classes(res, "old")["R"], "identical")
            self.assertEqual(res["beyond_spec"]["renamed_as"]["old"]["a"],
                             ["c"])

    def test_rename_onto_a_name_the_other_file_declares_is_not_one(self):
        # old R := P a a; new R := P b b.  If `a` still exists in the new
        # file, or `b` already existed in the old file (even outside the
        # closures), then b took the place of a: not a rename.
        for kind in ("axiom", "opaque", "inductive"):
            for old_decl, new_decl in ((("a", "b"), ("b",)),
                                       (("a",), ("a", "b")),
                                       (("a", "b"), ("a", "b"))):
                res = self.diff(self._mk(kind, "a", "a", declare=old_decl),
                                self._mk(kind, "b", "b", declare=new_decl))
                what = (kind, old_decl, new_decl)
                self.assertTrue(res["beyond_spec"]["root_ch_equal"], what)
                self.assertFalse(res["root_content_equal"], what)
                self.assertEqual(self.classes(res, "old")["a"], "only", what)
                self.assertEqual(self.classes(res, "new")["b"], "only", what)
                self.assertEqual(self.classes(res, "old")["R"], "root", what)

    def test_look_alikes_renamed_together_are_left_unmatched(self):
        # a, b -> c, d: nothing says which is which.  Reported as changed
        # (the safe direction) and listed.
        res = self.diff(self._mk("axiom", "a", "b"),
                        self._mk("axiom", "c", "d", declare=("c", "d")))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(res["beyond_spec"]["ambiguous_renames"],
                         [{"old": ["a", "b"], "new": ["c", "d"]}])
        self.assertEqual(self.classes(res, "old")["a"], "only")
        self.assertIn("left unmatched", self.summary)

    def test_twin_does_not_hide_a_changed_same_named_constant(self):
        # Zero and One are look-alikes; new Zero changed.  Old Zero is not
        # "renamed" (to One): its same-named partner changed.
        def mk(changed):
            b = Builder()
            nat_like(b, "One")
            b.axiom("E", prop(b))
            nat_like(b, "Zero", succ_arg=b.const("E") if changed else None)
            b.defn("R", prop(b), b.app(b.const("One"), b.const("Zero")))
            return b
        res = self.diff(mk(False), mk(True))
        for side in ("old", "new"):
            cl = self.classes(res, side)
            for m in ("Zero", "Zero.zero", "Zero.succ", "Zero.rec"):
                self.assertEqual(cl[m], "root", (side, m))
            self.assertEqual(cl["One"], "identical")
            self.assertEqual(cl["R"], "derived")
        self.assertEqual(res["beyond_spec"]["look_alikes"]["old"]["Zero"],
                         "renamed")

    def test_derived_does_not_hide_an_exchange_in_the_own_body(self):
        # Finding: old R := Q D a b, new R := Q D b a (a, b look-alike
        # axioms present on both sides, unrelated D changed) was `derived`,
        # i.e. "its body is the same".
        def mk(first, second, d):
            b = Builder()
            twins(b, "axiom")
            b.defn("D", prop(b), b.bvar(d))
            b.defn("R", prop(b), b.app(b.const("D"), b.const(first),
                                       b.const(second)))
            return b
        res = self.diff(mk("a", "b", 0), mk("b", "a", 1))
        for side in ("old", "new"):
            self.assertEqual(self.classes(res, side),
                             {"a": "identical", "b": "identical",
                              "D": "root", "R": "root"})
        # with the arguments in place it is derived
        res = self.diff(mk("a", "b", 0), mk("a", "b", 1))
        self.assertEqual(self.classes(res, "old")["R"], "derived")

    def test_renamed_is_kept_for_non_generative_content_matches(self):
        # A definition that left the closure while a definition of equal
        # content stays is `renamed` by the specification's rule 2; the
        # partner is named so that a reader can tell it from a real rename.
        res = self.diff(self._mk("def", "a", "b"), self._mk("def", "a", "a"))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["b"], "renamed")
        self.assertEqual(res["beyond_spec"]["renamed_as"]["old"],
                         {"b": ["a"]})

    def test_audit_rejects_tokens_that_merge_look_alikes(self):
        # Sabotage: every generative constant gets the same token, so the
        # nominal hash is as coarse as the name-free one.  The audit checks
        # the correspondence from the names and must refuse.
        def blind(self_):
            A, B = self_.A, self_.B
            return (dict((c.nid, "x") for u in self_.order_a
                         if cd.is_generative(u) for c in u.members),
                    dict((c.nid, "x") for u in self_.order_b
                         if cd.is_generative(u) for c in u.members))
        old = cd.Differ._mates
        cd.Differ._mates = blind
        self.addCleanup(setattr, cd.Differ, "_mates", old)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(self._mk("axiom", "a", "a"), self._mk("axiom", "a", "b"))
        self.assertIn("not a renaming", str(cm.exception))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(self._mk("axiom", "a", "b"),
                      self._mk("axiom", "c", "d", declare=("c", "d")))
        self.assertIn("one to one", str(cm.exception))
        # the honest tokens pass on a real rename
        cd.Differ._mates = old
        res = self.diff(self._mk("axiom", "a", "a", declare=("a",)),
                        self._mk("axiom", "c", "c", declare=("c",)))
        self.assertTrue(res["root_content_equal"])


class TestBlockMembers(Base):
    """Findings: references between the members of a block in
    SHALLOW-EQUAL, and the names of the members of a block."""

    def _mk(self, ctor="S.mk", dep=0, extra_decl=None, order=None):
        b = Builder()
        b.defn("Dep", prop(b), b.bvar(dep))
        if extra_decl:
            b.defn(extra_decl, prop(b), b.bvar(5))
        S = b.const("S")
        u = b.lp("u")
        motive = b.pi("t", S, b.sort(u))
        rec_type = b.pi("motive", motive, b.pi(
            "mk", b.app(b.bvar(0), b.const(ctor)),
            b.pi("t", S, b.app(b.bvar(2), b.bvar(0)))))
        b.inductive(
            [{"name": "S", "type": b.sort(b.lsucc(0)), "ctors": [ctor]}],
            [{"name": ctor, "induct": "S", "numFields": 1,
              "type": b.pi("x", b.const("Dep"), S)}],
            [{"name": "S.rec", "lps": ["u"], "type": rec_type,
              "numMinors": 1,
              "rules": [(ctor, 1, b.lam("m", motive, b.bvar(0)))]}])
        b.defn("R", prop(b), S)
        return b

    def test_renamed_constructor_and_changed_dependency_is_derived(self):
        # The recursor's type mentions the constructor.  It was renamed
        # and Dep changed, so neither the names nor the hashes of the two
        # constructors agree; the block's own body is unchanged.
        res = self.diff(self._mk("S.mk", 0), self._mk("S._mkInternal", 1))
        self.assertEqual(self.classes(res, "old"),
                         {"Dep": "root", "S": "derived", "S.rec": "derived",
                          "S.mk": "only", "R": "derived"})
        self.assertEqual(self.classes(res, "new"),
                         {"Dep": "root", "S": "derived", "S.rec": "derived",
                          "S._mkInternal": "only", "R": "derived"})
        # the same without the rename, and the rename alone
        res = self.diff(self._mk("S.mk", 0), self._mk("S.mk", 1))
        self.assertEqual(self.classes(res, "old")["S.mk"], "derived")
        res = self.diff(self._mk("S.mk", 0), self._mk("S._mkInternal", 0))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old"),
                         {"Dep": "identical", "S": "identical",
                          "S.rec": "identical", "S.mk": "renamed",
                          "R": "identical"})

    def test_constructor_taking_an_existing_name_makes_the_block_root(self):
        # The new constructor is called S.other, a name that the old file
        # uses for something else: the block changed itself.
        res = self.diff(self._mk("S.mk", 0, extra_decl="S.other"),
                        self._mk("S.other", 1))
        cl = self.classes(res, "old")
        self.assertEqual((cl["S"], cl["S.rec"], cl["S.mk"]),
                         ("root", "root", "only"))
        res = self.diff(self._mk("S.mk", 0, extra_decl="S.other"),
                        self._mk("S.other", 0))
        self.assertFalse(res["root_content_equal"])
        self.assertTrue(res["beyond_spec"]["root_ch_equal"])
        self.assertEqual(self.classes(res, "old")["S"], "root")

    def test_constructors_exchanged_inside_a_block(self):
        # inductive T | a | b  versus  inductive T | b | a, with equal
        # constructor types: equal name-free hashes (a is "renamed" to b
        # and back), but T.rec takes its minor premises in the other order.
        def mk(order):
            b = Builder()
            T = b.const("T")
            b.inductive(
                [{"name": "T", "type": b.sort(b.lsucc(0)),
                  "ctors": ["T." + c for c in order]}],
                [{"name": "T." + c, "induct": "T", "type": T, "cidx": i}
                 for i, c in enumerate(order)],
                [{"name": "T.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
                  "numMinors": 2,
                  "rules": [("T." + c, 0, b.bvar(i))
                            for i, c in enumerate(order)]}])
            b.defn("R", prop(b), b.const("T"))
            return b
        self.assertEqual(self.hashes(mk("ab"))["T"],
                         self.hashes(mk("ba"))["T"])
        res = self.diff(mk("ab"), mk("ba"))
        self.assertFalse(res["root_content_equal"])
        for side in ("old", "new"):
            cl = self.classes(res, side)
            for m in ("T", "T.a", "T.b", "T.rec"):
                self.assertEqual(cl[m], "root", (side, m))
            self.assertEqual(cl["R"], "derived")

    def test_minimal_is_literal_and_blockwise_is_separate(self):
        # Finding: `minimal` ignored the changed members of the constant's
        # own block.  Read literally, a changed member of a block is never
        # minimal; the blockwise notion is reported separately.
        def mk(nf):
            b = Builder()
            b.axiom("A", prop(b))
            St = b.const("St")
            b.inductive(
                [{"name": "St", "type": b.sort(b.lsucc(0)),
                  "ctors": ["St.mk"]}],
                [{"name": "St.mk", "induct": "St", "numFields": nf,
                  "type": b.pi("x", b.const("A"), St)}],
                [{"name": "St.rec", "lps": ["u"], "type": b.sort(b.lp("u")),
                  "numMinors": 1, "rules": [("St.mk", nf, b.bvar(0))]}])
            b.defn("R", prop(b), b.proj("St", 0, b.bvar(0)))
            return b
        res = self.diff(mk(1), mk(2))
        for side in ("old", "new"):
            c = res["constants"][side]
            for m in ("St", "St.mk", "St.rec"):
                self.assertEqual((c[m]["class"], c[m]["impact"],
                                  c[m]["minimal"]), ("root", 3, False))
            self.assertEqual((c["R"]["class"], c["R"]["minimal"]),
                             ("derived", False))
            self.assertEqual(self.blockwise(res, side),
                             {"St", "St.mk", "St.rec"})
        self.assertIn(" St\n", self.summary)
        self.assertIn("follows the specification literally", self.summary)

    def test_single_constants_are_minimal_both_ways(self):
        b = Builder()
        res = self.diff(chain(Builder()), chain(b, body_of_D=b.bvar(3)))
        self.assertTrue(res["constants"]["old"]["D"]["minimal"])
        self.assertEqual(self.blockwise(res, "old"), {"D"})


class TestRecursorOrder(Base):
    """Finding: the exporter writes the recursors of a block in the
    iteration order of a NameSet, which follows the hash of the names."""

    def _mk(self, T="T", order=(0, 1, 2), rec_names=None, use=True):
        b = Builder()
        b.axiom("E", prop(b))
        cT = b.const(T)
        u = b.lp("u")
        names = rec_names or [T + ".rec", T + ".rec_1", T + ".rec_2"]
        # three recursors that differ and that mention each other
        recs = [
            {"name": names[0], "lps": ["u"], "numMinors": 1,
             "type": b.pi("m", cT, b.sort(u)),
             "rules": [(T + ".mk", 1, b.const(names[1], [u]))]},
            {"name": names[1], "lps": ["u"], "numMinors": 1, "numMotives": 2,
             "type": b.pi("m", b.const("E"), b.sort(u)),
             "rules": [(T + ".mk", 1, b.const(names[2], [u]))]},
            {"name": names[2], "lps": ["u"], "numMinors": 2,
             "type": b.pi("m", b.pi("x", cT, cT), b.sort(u)),
             "rules": [(T + ".mk", 1, b.const(names[0], [u]))]},
        ]
        b.inductive(
            [{"name": T, "type": b.sort(b.lsucc(0)), "ctors": [T + ".mk"]}],
            [{"name": T + ".mk", "induct": T, "numFields": 1,
              "type": b.pi("x", b.const("E"), cT)}],
            [recs[i] for i in order])
        b.defn("R", prop(b), cT if use else b.const("E"))
        return b

    def test_order_of_recs_in_the_file_does_not_matter(self):
        base = self.hashes(self._mk())
        for order in ((2, 0, 1), (1, 0, 2), (2, 1, 0)):
            self.assertEqual(self.hashes(self._mk(order=order)), base, order)
            res = self.diff(self._mk(), self._mk(order=order))
            self.assertTrue(res["root_content_equal"], order)
            self.assertEqual(set(self.classes(res, "old").values()),
                             {"identical"})
            # a renamed block written in another order is still a rename
            res = self.diff(self._mk(), self._mk(T="Other.U", order=order))
            self.assertTrue(res["root_content_equal"], order)
            self.assertEqual(self.classes(res, "old")["T.rec_2"], "renamed")
            self.assertEqual(
                res["beyond_spec"]["renamed_as"]["old"]["T.rec_2"],
                ["Other.U.rec_2"])

    def test_recursors_are_not_interchangeable(self):
        # The canonical order goes by the kernel's names, so a block whose
        # rec_1 and rec_2 exchanged their content is a different block.
        swapped = self._mk(rec_names=["T.rec", "T.rec_2", "T.rec_1"])
        self.assertNotEqual(self.hashes(self._mk())["T"],
                            self.hashes(swapped)["T"])
        res = self.diff(self._mk(), swapped)
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["T"], "root")

    def test_show_lists_recursors_in_canonical_order(self):
        buf = io.StringIO()
        cd.run_show(self.path(self._mk(order=(2, 0, 1))), "T", 50, out=buf)
        o = buf.getvalue()
        self.assertLess(o.index("rec T.rec\n"), o.index("rec T.rec_1\n"))
        self.assertLess(o.index("rec T.rec_1\n"), o.index("rec T.rec_2\n"))

    def test_unknown_recursor_names_are_an_error_not_a_guess(self):
        for names in (["T.rec", "T.recA", "T.rec_2"],
                      ["T.rec", "T.rec_01", "T.rec_2"],
                      ["T.rec", "T.rec_0", "T.rec_2"],
                      ["T.rec", "X.rec_1", "T.rec_2"],
                      ["T.rec", "T.rec_1", "U.rec"]):
            bad = self._mk(rec_names=names)
            with self.assertRaises(cd.Fatal) as cm:
                self.diff(bad, bad)
            self.assertIn("canonical order", str(cm.exception))
            # ... but only if the block is part of a closure
            ok = self._mk(rec_names=names, use=False)
            self.assertTrue(self.diff(ok, ok)["root_content_equal"])

    def test_mutual_block_recursors_follow_the_types(self):
        def mk(rec_order):
            b = Builder()
            cA, cB = b.const("A"), b.const("B")
            recs = {"A": {"name": "A.rec", "lps": ["u"], "numMotives": 2,
                          "type": b.pi("m", cA, b.sort(b.lp("u"))),
                          "rules": [("A.mk", 1, b.bvar(0))]},
                    "B": {"name": "B.rec", "lps": ["u"], "numMotives": 2,
                          "type": b.pi("m", cB, b.sort(b.lp("u"))),
                          "rules": [("B.mk", 1, b.bvar(1))]}}
            b.inductive(
                [{"name": "A", "type": b.sort(b.lsucc(0)),
                  "ctors": ["A.mk"]},
                 {"name": "B", "type": b.sort(b.lsucc(0)),
                  "ctors": ["B.mk"]}],
                [{"name": "A.mk", "induct": "A", "numFields": 1,
                  "type": b.pi("x", cB, cA)},
                 {"name": "B.mk", "induct": "B", "numFields": 1,
                  "type": b.pi("x", cA, b.pi("y", cA, cB))}],
                [recs[k] for k in rec_order])
            b.defn("R", prop(b), cA)
            return b
        self.assertEqual(self.hashes(mk("AB")), self.hashes(mk("BA")))
        self.assertTrue(self.diff(mk("AB"), mk("BA"))["root_content_equal"])


class TestLiterals(Base):
    """Finding: the constants that give literals their kernel meaning
    were not dependencies."""

    def _mk(self, value, **support):
        b = Builder()
        P = prop(b)
        lit_support(b, **dict((k, v(b)) for k, v in support.items()))
        b.defn("R", P, value(b))
        return b

    def test_string_literal_depends_on_its_support(self):
        s = lambda b: b.strv("abc")  # noqa: E731
        res = self.diff(self._mk(s), self._mk(s))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(sorted(res["constants"]["old"]),
                         ["Char.ofNat", "R", "String.ofList"])
        self.assertEqual(res["beyond_spec"]["literal_support"]["old"],
                         ["Char.ofNat", "String.ofList"])
        for key in ("of_list", "char_of_nat"):
            res = self.diff(self._mk(s), self._mk(
                s, **{key: lambda b: b.app(prop(b), prop(b))}))
            self.assertFalse(res["root_content_equal"], key)
            cl = self.classes(res, "old")
            self.assertEqual(cl["R"], "derived", key)
            name = {"of_list": "String.ofList",
                    "char_of_nat": "Char.ofNat"}[key]
            self.assertEqual(cl[name], "root", key)
            self.assertEqual(res["constants"]["old"][name]["impact"], 1)
        # Nat is not a dependency of a string literal
        res = self.diff(self._mk(s), self._mk(
            s, nat=lambda b: b.app(prop(b), prop(b))))
        self.assertTrue(res["root_content_equal"])

    def test_nat_literal_depends_on_nat(self):
        n = lambda b: b.nat(37)  # noqa: E731
        res = self.diff(self._mk(n), self._mk(n))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(sorted(res["constants"]["old"]), ["Nat", "R"])
        res = self.diff(self._mk(n), self._mk(
            n, nat=lambda b: b.app(prop(b), prop(b))))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old"),
                         {"Nat": "root", "R": "derived"})
        # the value of the literal still matters, and so does its kind
        res = self.diff(self._mk(n), self._mk(lambda b: b.nat(38)))
        self.assertEqual(self.classes(res, "old"),
                         {"Nat": "identical", "R": "root"})
        res = self.diff(self._mk(n), self._mk(lambda b: b.strv("37")))
        self.assertEqual(self.classes(res, "old")["R"], "root")

    def test_literal_inside_a_block_and_below_mdata(self):
        def mk(changed):
            b = Builder()
            lit_support(b, nat=b.app(prop(b), prop(b)) if changed else None)
            N = b.const("N")
            b.inductive(
                [{"name": "N", "type": b.sort(b.lsucc(0)),
                  "ctors": ["N.mk"]}],
                [{"name": "N.mk", "induct": "N",
                  "type": b.pi("x", b.mdata(b.nat(5)), N)}], [])
            b.defn("R", prop(b), N)
            return b
        res = self.diff(mk(False), mk(True))
        self.assertEqual(self.classes(res, "old"),
                         {"Nat": "root", "N": "derived", "N.mk": "derived",
                          "R": "derived"})

    def test_missing_support_is_a_missing_dependency(self):
        for value, name in ((lambda b: b.nat(1), "Nat"),
                            (lambda b: b.strv("x"), "String.ofList")):
            b = Builder()
            b.defn("R", prop(b), value(b))
            with self.assertRaises(cd.Fatal) as cm:
                self.diff(b, b)
            self.assertIn("missing dependency", str(cm.exception))
            self.assertIn(name, str(cm.exception))
        b = Builder()
        b.axiom("String.ofList", prop(b))
        b.defn("R", prop(b), b.strv("x"))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("Char.ofNat", str(cm.exception))
        # a literal in a proof is not part of the statement
        b = Builder()
        b.thm("R", prop(b), b.strv("x"))
        self.assertTrue(self.diff(b, b)["root_content_equal"])

    def test_literal_in_the_support_itself_is_a_cycle(self):
        b = Builder()
        b.axiom("String.ofList", prop(b))
        b.defn("Char.ofNat", prop(b), b.strv("x"))
        b.defn("R", prop(b), b.strv("y"))
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(b, b)
        self.assertIn("cycle", str(cm.exception))

    def test_audit_compares_the_support_of_a_literal(self):
        # A hash that forgets which constants a term refers to calls the
        # two R equal although String.ofList differs; the audit walks the
        # terms and must treat the literal as a reference.
        s = lambda b: b.lam("x", b.strv("abc"), b.bvar(0))  # noqa: E731

        def blind(self_, nid):
            r = self_[nid] = cd._ref(b"G")
            return r
        old = cd._RefMap.__missing__
        cd._RefMap.__missing__ = blind
        self.addCleanup(setattr, cd._RefMap, "__missing__", old)
        with self.assertRaises(cd.Fatal) as cm:
            self.diff(self._mk(s), self._mk(
                s, of_list=lambda b: b.app(prop(b), prop(b))))
        self.assertIn("same content hash", str(cm.exception))


class TestStrictFormat(Base):
    """Finding: unknown fields inside known records, any 3.x format
    version and a second meta record were accepted silently."""

    def _lines(self, mutate):
        b = Builder()
        b.axiom("E", prop(b))
        b.defn("D", prop(b), b.let("x", b.const("E"), b.mdata(b.proj(
            "E", 0, b.bvar(0))), b.lam("y", b.bvar(0), b.app(
                b.bvar(0), b.bvar(1)))))
        b.opaque("O", prop(b), b.const("D"))
        b.thm("T", b.const("O"), b.bvar(0))
        b.quot("Q", prop(b), "type")
        nat_like(b, "N")
        b.defn("R", prop(b), b.app(b.const("T"), b.const("N"),
                                   b.const("Q")))
        lines = [json.loads(l) for l in b.lines]
        mutate(lines)
        p = os.path.join(self.dir, "m%d.ndjson" % self._n)
        self._n += 1
        with open(p, "w", encoding="utf-8") as f:
            f.write("\n".join(json.dumps(l) for l in lines) + "\n")
        return p

    @staticmethod
    def _find(lines, key):
        for l in lines:
            if key in l:
                return l[key]
        raise AssertionError(key)

    def test_the_unmodified_file_is_accepted(self):
        p = self._lines(lambda lines: None)
        ex = cd.Export(p)
        order = ex.closure(ex.find_one("R"))
        self.assertEqual(sum(len(u.members) for u in order), 10)

    def test_unknown_field_is_an_error_everywhere(self):
        f = self._find

        def add(get):
            def mutate(lines):
                get(lines)["zzz"] = 1
            return mutate
        places = {
            "axiom": lambda L: f(L, "axiom"),
            "def": lambda L: f(L, "def"),
            "opaque": lambda L: f(L, "opaque"),
            "thm": lambda L: f(L, "thm"),
            "quot": lambda L: f(L, "quot"),
            "inductive": lambda L: f(L, "inductive"),
            "type": lambda L: f(L, "inductive")["types"][0],
            "ctor": lambda L: f(L, "inductive")["ctors"][1],
            "rec": lambda L: f(L, "inductive")["recs"][0],
            "rule": lambda L: f(L, "inductive")["recs"][0]["rules"][0],
            "const": lambda L: f(L, "const"),
            "app": lambda L: f(L, "app"),
            "lam": lambda L: f(L, "lam"),
            "forallE": lambda L: f(L, "forallE"),
            "letE": lambda L: f(L, "letE"),
            "proj": lambda L: f(L, "proj"),
            "mdata": lambda L: f(L, "mdata"),
            "name": lambda L: f(L, "str"),
            "meta": lambda L: f(L, "meta"),
            "meta.lean": lambda L: f(L, "meta")["lean"],
            "meta.format": lambda L: f(L, "meta")["format"],
            "top level of an expression": lambda L: [
                l for l in L if "bvar" in l][0],
            "top level of a declaration": lambda L: [
                l for l in L if "def" in l][0],
        }
        for what, get in places.items():
            with self.assertRaises(cd.Fatal, msg=what):
                cd.Export(self._lines(add(get)))

    def test_missing_field_is_an_error(self):
        f = self._find
        cases = [
            ("def", lambda L: f(L, "def"), ("all", "hints", "safety")),
            ("opaque", lambda L: f(L, "opaque"), ("all", "isUnsafe")),
            ("thm", lambda L: f(L, "thm"), ("all", "value")),
            ("type", lambda L: f(L, "inductive")["types"][0],
             ("all", "numNested", "isRec", "isReflexive", "isUnsafe")),
            ("ctor", lambda L: f(L, "inductive")["ctors"][0],
             ("cidx", "isUnsafe", "induct")),
            ("rec", lambda L: f(L, "inductive")["recs"][0],
             ("all", "isUnsafe", "k")),
            ("letE", lambda L: f(L, "letE"), ("nondep",)),
            ("mdata", lambda L: f(L, "mdata"), ("data",)),
            ("meta", lambda L: f(L, "meta"), ("exporter", "format")),
            ("meta.lean", lambda L: f(L, "meta")["lean"], ("githash",)),
        ]
        for what, get, keys in cases:
            for k in keys:
                def mutate(lines, get=get, k=k):
                    del get(lines)[k]
                with self.assertRaises(cd.Fatal, msg=(what, k)):
                    cd.Export(self._lines(mutate))

    def test_bad_values_of_unhashed_fields_are_errors(self):
        f = self._find
        cases = [
            (lambda L: f(L, "def"), "hints", "fast"),
            (lambda L: f(L, "def"), "hints", {"regular": -1}),
            (lambda L: f(L, "def"), "hints", {"regular": 1, "x": 2}),
            (lambda L: f(L, "def"), "all", "x"),
            (lambda L: f(L, "def"), "all", [10 ** 6]),
            (lambda L: f(L, "inductive")["ctors"][0], "cidx", "0"),
            (lambda L: f(L, "inductive")["ctors"][0], "isUnsafe", 0),
            (lambda L: f(L, "inductive")["types"][0], "isRec", 1),
            (lambda L: f(L, "inductive")["types"][0], "numNested", -1),
            (lambda L: f(L, "letE"), "nondep", 0),
            (lambda L: f(L, "mdata"), "data", []),
            # fields that repeat hashed ones must agree with them
            (lambda L: f(L, "inductive")["ctors"][0], "isUnsafe", True),
            (lambda L: f(L, "inductive")["recs"][0], "isUnsafe", True),
            (lambda L: f(L, "inductive")["types"][0], "all", []),
            (lambda L: f(L, "inductive")["recs"][0], "all", []),
        ]
        for get, k, v in cases:
            def mutate(lines, get=get, k=k, v=v):
                get(lines)[k] = v
            with self.assertRaises(cd.Fatal, msg=(k, v)):
                cd.Export(self._lines(mutate))
        # valid hints of every form are accepted
        for v in ("opaque", "abbrev", {"regular": 0}):
            def mutate(lines, v=v):
                f(lines, "def")["hints"] = v
            cd.Export(self._lines(mutate))

    def test_only_the_reviewed_format_version_is_accepted(self):
        self.assertEqual(cd.SUPPORTED_FORMATS, ("3.1.0",))
        for fmt in ("3.0.0", "3.99.0", "3.1", "4.0.0", "2.0.0", "", None, 3):
            def mutate(lines, fmt=fmt):
                self._find(lines, "meta")["format"]["version"] = fmt
            with self.assertRaises(cd.Fatal, msg=repr(fmt)) as cm:
                cd.Export(self._lines(mutate))
            self.assertIn("not supported", str(cm.exception))

    def test_second_meta_record_is_an_error(self):
        def mutate(lines):
            m = json.loads(json.dumps(lines[0]))
            m["meta"]["lean"]["version"] = "9.9.9"
            lines.append(m)
        with self.assertRaises(cd.Fatal) as cm:
            cd.Export(self._lines(mutate))
        self.assertIn("second meta", str(cm.exception))

    def test_deeply_nested_json_is_a_clean_error(self):
        # Finding: json.loads raised RecursionError, which nothing caught.
        p = self._lines(lambda lines: None)
        with open(p, "a", encoding="utf-8") as f:
            f.write("[" * 200000 + "\n")
        with self.assertRaises(cd.Fatal) as cm:
            cd.Export(p)
        self.assertIn("not valid JSON", str(cm.exception))
        r = subprocess.run([sys.executable, "-I", SCRIPT, "show", p, "R"],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           universal_newlines=True)
        self.assertEqual(r.returncode, 2)
        self.assertNotIn("Traceback", r.stderr)
        self.assertIn("not valid JSON", r.stderr)


class TestQuotBlockReading(Base):
    """Finding (rejected, behaviour kept): the quot constants are hashed
    as one block, which is finer than the per-constant formula."""

    def test_change_reaching_one_quot_constant_changes_all_four(self):
        def mk(ind_extra):
            b = Builder()
            u = b.lp("u")
            Q = b.const("Quot", [u])
            b.quot("Quot", b.pi("a", b.sort(u), b.sort(u)), "type", ["u"])
            b.quot("Quot.mk", b.pi("a", b.sort(u), Q), "ctor", ["u"])
            b.quot("Quot.lift", b.pi("a", b.sort(u), Q), "lift", ["u"])
            ind = b.pi("a", Q, b.app(b.const("Quot.mk", [u]), b.bvar(0)))
            b.quot("Quot.ind", b.pi("c", prop(b), ind) if ind_extra else ind,
                   "ind", ["u"])
            b.defn("R", prop(b), b.const("Quot", [0]))   # mentions Quot only
            return b
        res = self.diff(mk(False), mk(True))
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        for m in ("Quot", "Quot.mk", "Quot.lift", "Quot.ind"):
            self.assertEqual(cl[m], "root")
        self.assertEqual(cl["R"], "derived")


class TestAuditScope(Base):
    """Finding: the audit compared levels through their hashes."""

    def test_audit_compares_levels_structurally(self):
        def mk(sort_swap, us_swap):
            b = Builder()
            u, v = b.lp("u"), b.lp("v")
            b.axiom("A", b.sort(b.lmax(v, u) if sort_swap
                                else b.lmax(u, v)), lps=["u", "v"])
            b.defn("R", prop(b), b.const(
                "A", [b.lsucc(0), 0] if us_swap else [0, b.lsucc(0)]))
            return b
        res = self.diff(mk(False, False), mk(True, False))
        self.assertEqual(self.classes(res, "old"),
                         {"A": "root", "R": "derived"})
        res = self.diff(mk(False, False), mk(False, True))
        self.assertEqual(self.classes(res, "old"),
                         {"A": "identical", "R": "root"})

        # Sabotage: every level hashes to the same value.  The self check
        # recomputes with the same level hashes and cannot notice; the
        # audit must, because it does not use them: once for the level of
        # a sort, once for the level arguments of a constant.
        def flat(self_, lid):
            self_[lid] = b"\0" * cd.DIGEST
            return self_[lid]
        old = cd._LevelMap.__missing__
        cd._LevelMap.__missing__ = flat
        self.addCleanup(setattr, cd._LevelMap, "__missing__", old)
        for swaps in ((True, False), (False, True)):
            for self_check in (True, False):
                with self.assertRaises(cd.Fatal) as cm:
                    self.diff(mk(False, False), mk(*swaps),
                              self_check=self_check)
                self.assertIn("same content hash", str(cm.exception))

    def test_level_comparison_cases(self):
        def mk(level, lps=("u", "v")):
            b = Builder()
            b.axiom("A", b.sort(level(b)), lps=list(lps))
            b.defn("R", prop(b), b.const("A", [0] * len(lps)))
            return b
        variants = [
            lambda b: b.lmax(b.lp("u"), b.lp("v")),
            lambda b: b.lmax(b.lp("v"), b.lp("u")),
            lambda b: b.limax(b.lp("u"), b.lp("v")),
            lambda b: b.lsucc(b.lmax(b.lp("u"), b.lp("v"))),
            lambda b: b.lmax(b.lsucc(b.lp("u")), b.lp("v")),
            lambda b: b.lp("u"),
            lambda b: b.lp("v"),
            lambda b: 0,
            lambda b: b.lsucc(0),
        ]
        for i, x in enumerate(variants):
            for j, y in enumerate(variants):
                res = self.diff(mk(x), mk(y), self_check=False)
                self.assertEqual(res["root_content_equal"], i == j, (i, j))
        # renaming the parameters consistently is not a difference
        res = self.diff(
            mk(lambda b: b.lmax(b.lp("u"), b.lsucc(b.lp("v")))),
            mk(lambda b: b.lmax(b.lp("p"), b.lsucc(b.lp("q"))),
               lps=("p", "q")))
        self.assertTrue(res["root_content_equal"])

    def test_self_check_is_on_by_default(self):
        p = self.path(chain(Builder()))
        out = os.path.join(self.dir, "sc.json")
        base = ["diff", p, p, "--root-old", "R", "--root-new", "R",
                "--json", out]
        calls = []
        real = cd.Export.hash_unit

        def spy(self_, unit, isolated=False, ps=None):
            calls.append(isolated)
            return real(self_, unit, isolated, ps)
        cd.Export.hash_unit = spy
        self.addCleanup(setattr, cd.Export, "hash_unit", real)
        buf = io.StringIO()
        stdout, sys.stdout = sys.stdout, buf
        try:
            for extra, expect in (([], True), (["--self-check"], True),
                                  (["--no-self-check"], False)):
                del calls[:]
                self.assertEqual(cd.main(base + extra), 0)
                self.assertEqual(any(calls), expect, extra)
                with open(out, encoding="utf-8") as f:
                    self.assertEqual(
                        json.load(f)["beyond_spec"]["self_check"], expect)
        finally:
            sys.stdout = stdout


class TestRobustness(Base):
    def test_show_survives_a_level_dag_with_sharing(self):
        # Finding: level_str expanded a shared level as a tree (2^60
        # leaves here) and never returned.
        b = Builder()
        l = b.lp("u")
        for _ in range(60):
            l = b.lmax(l, l)
        b.axiom("R", b.sort(l), lps=["u"])
        small = b.lsucc(b.lmax(b.lp("u"), 0))
        p = self.path(b)
        r = subprocess.run([sys.executable, "-I", SCRIPT, "show", p, "R"],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           universal_newlines=True, timeout=60)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("(Sort (max (max", r.stdout)
        self.assertIn("...", r.stdout)
        self.assertLess(len(r.stdout), 20000)
        # small levels are printed in full, as before
        self.assertEqual(cd.Export(p).level_str(small), "(max u 0)+1")
        # and the diff of such a file is unaffected
        self.assertTrue(self.diff(b, b)["root_content_equal"])

    def _chain(self, n, bottom):
        b = Builder()
        P = prop(b)
        b.defn("c0", P, b.bvar(bottom))
        for i in range(1, n):
            b.defn("c%d" % i, P, b.const("c%d" % (i - 1)))
        b.defn("R", P, b.const("c%d" % (n - 1)))
        return b

    def test_impact_does_not_keep_a_bitset_per_unit(self):
        # Finding: one closure-sized bitset per unit was kept until the
        # end: quadratic memory (about 100 MB for this chain).
        import tracemalloc
        n = 40000
        ex = cd.Export(self.path(self._chain(n, 0)))
        order = ex.closure(ex.find_one("R"))
        changed = set(c.nid for u in order for c in u.members)
        tracemalloc.start()
        try:
            im = ex.impact_minimal(order, changed)
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        self.assertLess(peak, 30 * 1024 * 1024)
        self.assertEqual(len(im), n + 1)
        by_name = dict((ex.render(k), v) for k, v in im.items())
        self.assertEqual(by_name["c0"], (n, True, True))
        self.assertEqual(by_name["c1"], (n - 1, False, False))
        self.assertEqual(by_name["R"], (0, False, False))
        for u in order:
            self.assertEqual(u.dependents, 0)

    def test_impact_is_skipped_when_nothing_changed(self):
        ex = cd.Export(self.path(self._chain(50, 0)))
        order = ex.closure(ex.find_one("R"))
        self.assertEqual(ex.impact_minimal(order, set()), {})
        for u in order:
            self.assertEqual(u.dependents, 0)
        res = self.diff(self._chain(50, 0), self._chain(50, 0))
        self.assertEqual(res["counts"]["old"]["identical"], 51)
        res = self.diff(self._chain(50, 0), self._chain(50, 1))
        c = res["constants"]["old"]
        self.assertEqual((c["c0"]["impact"], c["c0"]["minimal"]), (50, True))
        self.assertEqual((c["c49"]["impact"], c["c49"]["minimal"]),
                         (1, False))

    def test_summary_notes_differently_named_roots(self):
        def mk(ns, body):
            b = Builder()
            b.axiom("E", prop(b))
            b.defn(ns + ".D", prop(b), b.app(b.const("E"), b.bvar(body)))
            b.defn(ns + ".R", prop(b), b.const(ns + ".D"))
            return b
        res = self.diff(mk("A", 0), mk("B", 1), "A.R", "B.R")
        # as the specification orders the rules: no same-named partner
        self.assertEqual(self.classes(res, "old"),
                         {"E": "identical", "A.D": "only", "A.R": "only"})
        self.assertIn("the roots have different names", self.summary)
        res = self.diff(mk("A", 0), mk("A", 1), "A.R", "A.R")
        self.assertNotIn("the roots have different names", self.summary)


# ----------------------------------------------------------------------
# Randomised check against an independent oracle.
#
# An environment is a list of declarations over earlier ones, with
# look-alike constants on purpose.  The new side is a mutated copy
# (renames, exchanged references, changed bodies).  The oracle compares
# declarations as trees, without any hash, records which generative units
# it had to match, and accepts only if they correspond one to one and by
# name up to fresh renames.

def _fz_term(rng, names, depth=0):
    r = rng.random()
    if names and (r < 0.55 or depth > 2):
        return ("c", rng.choice(names))
    if r < 0.7 or not names:
        return ("b", rng.randrange(3))
    return ("app", _fz_term(rng, names, depth + 1), _fz_term(rng, names, depth + 1))

def _fz_env(rng, n):
    env = []
    names = []
    for i in range(n):
        name = "k%d" % i
        if env and rng.random() < 0.35:      # a look-alike of an earlier one
            src = rng.choice(env)
            env.append((name, src[1], src[2], src[3]))
        else:
            kind = rng.choice(("axiom", "axiom", "def", "def", "thm", "opaque", "ind"))
            env.append((name, kind, _fz_term(rng, names), _fz_term(rng, names)))
        names.append(name)
    env.append(("R", "def", _fz_term(rng, names), ("app", _fz_term(rng, names), _fz_term(rng, names))))
    return env

def _fz_subst(t, f):
    if t[0] == "c":
        return ("c", f(t[1]))
    if t[0] == "app":
        return ("app", _fz_subst(t[1], f), _fz_subst(t[2], f))
    return t

def _fz_mutate(rng, env):
    names = [d[0] for d in env if d[0] != "R"]
    env = list(env)
    ren = {}
    for _ in range(rng.choice((0, 0, 1, 1, 2, 3))):
        a = rng.choice(names)
        if a in ren:
            continue
        ren[a] = rng.choice(["n_" + a, "n_" + a, rng.choice(names)])   # fresh, or an existing name
    if rng.random() < 0.3:      # exchange two names completely
        a, b = rng.choice(names), rng.choice(names)
        ren = {a: b, b: a}
    f = lambda x: ren.get(x, x)
    out = []
    seen = set()
    for (name, kind, ty, val) in env:
        nn = f(name)
        if nn in seen:
            continue            # a rename onto an existing name drops one of the two
        seen.add(nn)
        out.append([nn, kind, _fz_subst(ty, f), _fz_subst(val, f)])
    declared = [d[0] for d in out]
    # references to names that no longer exist: point them somewhere declared earlier
    for i, d in enumerate(out):
        earlier = set(x[0] for x in out[:i])
        g = lambda x: x if x in earlier else (sorted(earlier)[0] if earlier else None)
        def fix(t):
            if t[0] == "c":
                y = g(t[1])
                return ("c", y) if y else ("b", 0)
            if t[0] == "app":
                return ("app", fix(t[1]), fix(t[2]))
            return t
        d[2], d[3] = fix(d[2]), fix(d[3])
    for _ in range(rng.choice((0, 0, 1, 2))):       # change a reference or a body
        i = rng.randrange(len(out))
        earlier = [x[0] for x in out[:i]]
        which = rng.choice((2, 3))
        if rng.random() < 0.6 and earlier:
            tgt = rng.choice(earlier)
            def swap(t, state=[False]):
                if t[0] == "c" and not state[0]:
                    state[0] = True
                    return ("c", tgt)
                if t[0] == "app":
                    return ("app", swap(t[1]), swap(t[2]))
                return t
            out[i][which] = swap(out[i][which])
        else:
            out[i][which] = ("app", out[i][which], ("b", 7))
    if rng.random() < 0.2:
        rng.shuffle(out)        # declaration order must not matter
    return [tuple(d) for d in out]

def _fz_build(env):
    b = Builder()
    def tm(t):
        if t[0] == "c":
            return b.const(t[1])
        if t[0] == "b":
            return b.bvar(t[1])
        return b.app(tm(t[1]), tm(t[2]))
    for (name, kind, ty, val) in env:
        if kind == "axiom":
            b.axiom(name, tm(ty))
        elif kind == "def":
            b.defn(name, tm(ty), tm(val))
        elif kind == "thm":
            b.thm(name, tm(ty), tm(val))
        elif kind == "opaque":
            b.opaque(name, tm(ty), tm(val))
        else:
            T = b.const(name)
            b.inductive(
                [{"name": name, "type": tm(ty), "ctors": [name + ".mk"]}],
                [{"name": name + ".mk", "induct": name, "numFields": 1, "type": b.pi("x", tm(val), T)}],
                [{"name": name + ".rec", "lps": ["u"], "numMinors": 1,
                  "type": b.pi("m", b.pi("t", T, b.sort(b.lp("u"))), b.app(b.bvar(0), b.const(name + ".mk"))),
                  "rules": [(name + ".mk", 1, b.lam("m", T, b.const(name + ".rec", [b.lp("u")])))]}])
    return b

class _FzOracle(object):
    """Independent of the tool's hashes: compares declarations as trees."""
    def __init__(self, A, B):
        self.A, self.B = A, B
        self.memo = {}
        self.gen = set()       # (old unit serial, new unit serial)
    def expr(self, x, y, ua, ub, la, lb):
        EA, EB = self.A.exprs, self.B.exprs
        a, b = EA[x], EB[y]
        while a[0] == cd.MDATA: a = EA[a[1]]
        while b[0] == cd.MDATA: b = EB[b[1]]
        if a[0] != b[0]:
            return False
        t = a[0]
        if t == cd.APP:
            return self.expr(a[1], b[1], ua, ub, la, lb) and self.expr(a[2], b[2], ua, ub, la, lb)
        if t == cd.CONST:
            if len(a[2]) != len(b[2]) or any(not self.level(p, q, la, lb) for p, q in zip(a[2], b[2])):
                return False
            return self.ref(a[1], b[1], ua, ub)
        if t in (cd.PI, cd.LAM):
            return self.expr(a[1], b[1], ua, ub, la, lb) and self.expr(a[2], b[2], ua, ub, la, lb)
        if t == cd.BVAR:
            return a[1] == b[1]
        if t == cd.SORT:
            return self.level(a[1], b[1], la, lb)
        raise AssertionError(t)
    def level(self, p, q, la, lb):
        a, b = self.A.levels[p], self.B.levels[q]
        if a[0] != b[0]:
            return False
        if a[0] == cd.L_PARAM:
            return la.index(a[1]) == lb.index(b[1])
        return all(self.level(u, v, la, lb) for u, v in zip(a[1:], b[1:]))
    def ref(self, p, q, ua, ub):
        x, y = self.A.consts[p], self.B.consts[q]
        if x.unit is ua or y.unit is ub:
            return x.unit is ua and y.unit is ub and x.pos == y.pos
        return x.pos == y.pos and self.unit(x.unit, y.unit)
    def unit(self, ua, ub):
        key = (ua.serial, ub.serial)
        if key in self.memo:
            return self.memo[key]
        r = self._unit(ua, ub)
        self.memo[key] = r
        if r and cd.is_generative(ua):
            self.gen.add(key)
        return r
    def _unit(self, ua, ub):
        if ua.kind != ub.kind or len(ua.members) != len(ub.members):
            return False
        for ca, cb in zip(ua.members, ub.members):
            if ca.kind != cb.kind or ca.pos != cb.pos or len(ca.lparams) != len(cb.lparams):
                return False
            scal = dict((k, v) for k, v in ca.f.items() if k in ("isUnsafe", "safety", "numParams", "numIndices", "numFields", "numMotives", "numMinors", "k"))
            if scal != dict((k, v) for k, v in cb.f.items() if k in scal or k in ("isUnsafe", "safety", "numParams", "numIndices", "numFields", "numMotives", "numMinors", "k")):
                return False
            if not self.expr(ca.type, cb.type, ua, ub, ca.lparams, cb.lparams):
                return False
            if ca.kind in ("def", "opaque") and not self.expr(ca.value, cb.value, ua, ub, ca.lparams, cb.lparams):
                return False
            if ca.kind == "rec":
                if len(ca.f["rules"]) != len(cb.f["rules"]):
                    return False
                for (c1, n1, r1), (c2, n2, r2) in zip(ca.f["rules"], cb.f["rules"]):
                    if n1 != n2 or not self.ref(c1, c2, ua, ub) or not self.expr(r1, r2, ua, ub, ca.lparams, cb.lparams):
                        return False
        return True
    def renaming(self):
        A, B = self.A, self.B
        ab, ba = {}, {}
        ua_of = dict((u.serial, u) for u in A.units)
        ub_of = dict((u.serial, u) for u in B.units)
        for (i, j) in self.gen:
            if ab.setdefault(i, j) != j or ba.setdefault(j, i) != i:
                return False
            for x, y in zip(ua_of[i].members, ub_of[j].members):
                nx, ny = A.render(x.nid), B.render(y.nid)
                if nx != ny and (B.declares(nx) or A.declares(ny)):
                    return False
        return True

def _fz_same(A, ca, B, cb):
    o = _FzOracle(A, B)
    return ca.pos == cb.pos and o.unit(ca.unit, cb.unit) and o.renaming()


class TestFuzzAgainstOracle(Base):
    SEEDS = range(600)

    def test_no_false_identical_and_symmetry(self):
        import random
        stats = dict(equal=0, different=0, look_alike=0, conservative=0)
        for seed in self.SEEDS:
            rng = random.Random(seed)
            old = _fz_env(rng, rng.randrange(3, 9))
            new = _fz_mutate(rng, old) if rng.random() < 0.9 else old
            if "R" not in [d[0] for d in new]:
                continue
            po, pn = self.path(_fz_build(old)), self.path(_fz_build(new))
            out = os.path.join(self.dir, "fz.json")
            # A Fatal here would be an internal error: fail the test.
            res = cd.run_diff(po, pn, "R", "R", out, out=io.StringIO())
            rev = cd.run_diff(pn, po, "R", "R", out, out=io.StringIO())
            self.check_shape(res)
            # exchanging the two sides mirrors the result
            self.assertEqual(res["root_content_equal"],
                             rev["root_content_equal"], seed)
            self.assertEqual(res["constants"]["old"],
                             rev["constants"]["new"], seed)
            self.assertEqual(res["constants"]["new"],
                             rev["constants"]["old"], seed)
            A, B = cd.Export(po), cd.Export(pn)
            oa = A.closure(A.find_one("R"))
            ob = B.closure(B.find_one("R"))
            na = dict((A.render(c.nid), c) for u in oa for c in u.members)
            nb = dict((B.render(c.nid), c) for u in ob for c in u.members)
            bs = res["beyond_spec"]
            truth = _fz_same(A, na["R"], B, nb["R"])
            if res["root_content_equal"]:
                stats["equal"] += 1
                self.assertTrue(truth, "FALSE IDENTICAL, seed %d" % seed)
            else:
                stats["different"] += 1
                if bs["root_ch_equal"]:
                    stats["look_alike"] += 1
                if truth:
                    # only when look-alikes were renamed together
                    stats["conservative"] += 1
                    self.assertTrue(bs["ambiguous_renames"], seed)
            for name, e in res["constants"]["old"].items():
                if e["class"] == "identical":
                    self.assertTrue(_fz_same(A, na[name], B, nb[name]),
                                    (seed, name))
                elif e["class"] == "renamed":
                    for q in bs["renamed_as"]["old"][name]:
                        self.assertTrue(_fz_same(A, na[name], B, nb[q]),
                                        (seed, name, q))
                elif name in nb and not bs["ambiguous_renames"]:
                    self.assertFalse(_fz_same(A, na[name], B, nb[name]),
                                     (seed, name))
        # the generator must reach every interesting case
        self.assertGreater(stats["equal"], 100)
        self.assertGreater(stats["different"], 100)
        self.assertGreater(stats["look_alike"], 20)


class TestSpecLiteral(Base):
    """Regression tests for --spec-literal, added when this tool was
    compared with an independent implementation of the specification on
    the real exports.  The two disagreed in exactly the places where the
    default mode goes beyond the letter of the specification:

      * old `Inter`, `Union` (4 constants each) and `AddSemigroup.add_assoc`
        were `only` here and `renamed` there (their name-free content is
        that of `Add`/`Mul`/`Max`/... and of `mul_assoc`);
      * the closures here had 10 more constants on each side
        (`String.ofList`, `Char.ofNat` and what they need), and the impact
        of many constants was larger, because a literal depends on its
        support constants here.

    --spec-literal is the letter of the specification; with it the two
    implementations agree on every constant.  These tests pin down both
    behaviours: the default must keep its protections, the flag must
    switch every one of them off."""

    def diff_sl(self, old, new, root_old="R", root_new=None):
        po, pn = self.path(old), self.path(new)
        out = os.path.join(self.dir, "sl%d.json" % self._n)
        buf = io.StringIO()
        res = cd.run_diff(po, pn, root_old, root_new or root_old, out,
                          out=buf, spec_literal=True)
        with open(out, encoding="utf-8") as f:
            self.assertEqual(json.load(f), res)
        self.summary = buf.getvalue()
        self.check_shape(res)
        bs = res["beyond_spec"]
        self.assertTrue(bs["spec_literal"])
        self.assertEqual(bs["look_alikes"], {"old": {}, "new": {}})
        self.assertEqual(bs["ambiguous_renames"], [])
        self.assertEqual(bs["literal_support"], {"old": [], "new": []})
        self.assertEqual(bs["root_ch_equal"], res["root_content_equal"])
        self.assertIn("MODE --spec-literal", self.summary)
        return res

    def test_default_results_say_which_mode_they_are(self):
        res = self.diff(chain(Builder()), chain(Builder()))
        self.assertIs(res["beyond_spec"]["spec_literal"], False)
        self.assertNotIn("--spec-literal", self.summary)

    # --- look-alikes (Inter / Union / AddSemigroup.add_assoc) ----------
    def _lookalike(self, second):
        """`Add` and `Inter` are two inductive types of the same shape,
        both declared in both files; R := P Add <second>."""
        b = Builder()
        nat_like(b, "Add")
        nat_like(b, "Inter")
        b.axiom("P", b.pi("x", prop(b), b.pi("y", prop(b), prop(b))))
        b.defn("R", prop(b), b.app(b.const("P"), b.const("Add"),
                                   b.const(second)))
        return b

    def test_look_alike_left_behind_is_only_by_default_renamed_by_letter(self):
        old, new = self._lookalike("Inter"), self._lookalike("Add")
        members = ("Inter", "Inter.zero", "Inter.succ", "Inter.rec")
        # default: Inter was not renamed to Add (Add is on both sides)
        res = self.diff(old, new)
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        self.assertEqual(cl["R"], "root")
        for m in members:
            self.assertEqual(cl[m], "only", m)
            self.assertEqual(res["beyond_spec"]["look_alikes"]["old"][m],
                             "renamed")
        self.assertEqual(res["beyond_spec"]["look_alikes"]["old"]["R"],
                         "identical")
        # the letter: "some constant in B has CH equal to CH(a)"
        res = self.diff_sl(self._lookalike("Inter"), self._lookalike("Add"))
        self.assertTrue(res["root_content_equal"])
        cl = self.classes(res, "old")
        self.assertEqual(cl["R"], "identical")
        for m in members:
            self.assertEqual(cl[m], "renamed", m)
        self.assertEqual(res["beyond_spec"]["renamed_as"]["old"]["Inter"],
                         ["Add"])
        self.assertEqual(res["counts"]["old"],
                         {"identical": 6, "renamed": 4, "derived": 0,
                          "root": 0, "only": 0})
        self.assertEqual(set(self.classes(res, "new").values()),
                         {"identical"})

    def test_look_alike_theorem_statement(self):
        # AddSemigroup.add_assoc (old) against mul_assoc (new): the same
        # statement over two look-alike structures.
        def mk(with_add_assoc):
            b = Builder()
            nat_like(b, "Add")
            nat_like(b, "Mul")
            b.thm("mul_assoc", b.pi("x", b.const("Mul"), prop(b)), b.bvar(0))
            first = "mul_assoc"
            if with_add_assoc:
                first = "add_assoc"
                b.thm(first, b.pi("x", b.const("Add"), prop(b)), b.bvar(0))
            b.defn("R", prop(b), b.app(b.const(first), b.const("mul_assoc"),
                                       b.const("Add")))
            return b
        res = self.diff(mk(True), mk(False))
        self.assertFalse(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["add_assoc"], "only")
        self.assertEqual(self.classes(res, "old")["R"], "root")
        self.assertEqual(
            res["beyond_spec"]["look_alikes"]["old"]["add_assoc"], "renamed")
        res = self.diff_sl(mk(True), mk(False))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old")["add_assoc"], "renamed")
        self.assertEqual(res["beyond_spec"]["renamed_as"]["old"]["add_assoc"],
                         ["mul_assoc"])

    def test_shallow_equal_by_letter_accepts_equal_ch(self):
        # D := a (old) / D := b (new), a and b look-alike axioms that are
        # both in both closures, and something else below R changed.
        def mk(ref, changed):
            b = Builder()
            twins(b, "axiom")
            b.axiom("E", b.app(prop(b), prop(b)) if changed else prop(b))
            b.defn("D", prop(b), b.app(b.const(ref), b.const("E")))
            b.defn("R", prop(b), b.app(b.const("D"), b.const("a"),
                                       b.const("b")))
            return b
        res = self.diff(mk("a", False), mk("b", True))
        self.assertEqual(self.classes(res, "old")["D"], "root")
        res = self.diff_sl(mk("a", False), mk("b", True))
        self.assertEqual(self.classes(res, "old"),
                         {"a": "identical", "b": "identical", "E": "root",
                          "D": "derived", "R": "derived"})

    # --- literals (String.ofList, Char.ofNat, Nat) ---------------------
    def _lit(self, value, declare=True, **support):
        b = Builder()
        if declare:
            lit_support(b, **dict((k, v(b)) for k, v in support.items()))
        b.axiom("E", prop(b))
        b.defn("A", prop(b), value(b))          # like an _autoParam
        b.defn("R", prop(b), b.app(b.const("A"), b.const("E")))
        return b

    def test_literals_have_no_dependencies_by_letter(self):
        s = lambda b: b.app(b.strv("intros"), b.nat(37))  # noqa: E731
        res = self.diff(self._lit(s), self._lit(s))
        self.assertEqual(sorted(res["constants"]["old"]),
                         ["A", "Char.ofNat", "E", "Nat", "R",
                          "String.ofList"])
        res = self.diff_sl(self._lit(s), self._lit(s))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(sorted(res["constants"]["old"]), ["A", "E", "R"])
        self.assertEqual(sorted(res["constants"]["new"]), ["A", "E", "R"])
        # the support constants need not even be declared
        res = self.diff_sl(self._lit(s, declare=False),
                           self._lit(s, declare=False))
        self.assertTrue(res["root_content_equal"])
        with self.assertRaises(cd.Fatal):
            self.diff(self._lit(s, declare=False),
                      self._lit(s, declare=False))
        # a change of a support constant is invisible by the letter ...
        other = lambda b: b.app(prop(b), prop(b))  # noqa: E731
        for key in ("nat", "of_list", "char_of_nat"):
            res = self.diff_sl(self._lit(s), self._lit(s, **{key: other}))
            self.assertTrue(res["root_content_equal"], key)
            res = self.diff(self._lit(s), self._lit(s, **{key: other}))
            self.assertFalse(res["root_content_equal"], key)
        # ... but the literal itself is hashed
        res = self.diff_sl(self._lit(s), self._lit(
            lambda b: b.app(b.strv("intros"), b.nat(38))))
        self.assertEqual(self.classes(res, "old"),
                         {"A": "root", "E": "identical", "R": "derived"})
        res = self.diff_sl(self._lit(lambda b: b.nat(37)),
                           self._lit(lambda b: b.strv("37")))
        self.assertEqual(self.classes(res, "old")["A"], "root")

    def test_impact_does_not_count_literal_edges_by_letter(self):
        # E changed; String.ofList depends on E; A has a string literal.
        def mk(changed):
            b = Builder()
            b.axiom("E", b.app(prop(b), prop(b)) if changed else prop(b))
            b.axiom("Nat", prop(b))
            b.axiom("Char.ofNat", prop(b))
            b.defn("String.ofList", prop(b), b.const("E"))
            b.defn("A", prop(b), b.strv("x"))
            b.defn("R", prop(b), b.app(b.const("A"), b.const("E")))
            return b
        res = self.diff(mk(False), mk(True))
        self.assertEqual(res["constants"]["old"]["E"]["impact"], 3)
        self.assertEqual(self.classes(res, "old")["A"], "derived")
        res = self.diff_sl(mk(False), mk(True))
        self.assertEqual(res["constants"]["old"]["E"]["impact"], 1)
        self.assertEqual(self.classes(res, "old"),
                         {"A": "identical", "E": "root", "R": "derived"})

    # --- recursors in the order of `recs` ------------------------------
    def test_recursors_in_file_order_by_letter(self):
        mk = TestRecursorOrder._mk
        res = self.diff_sl(mk(self), mk(self))
        self.assertTrue(res["root_content_equal"])
        res = self.diff(mk(self), mk(self, order=(2, 0, 1)))
        self.assertTrue(res["root_content_equal"])
        res = self.diff_sl(mk(self), mk(self, order=(2, 0, 1)))
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        for m in ("T", "T.mk", "T.rec", "T.rec_1", "T.rec_2"):
            self.assertEqual(cl[m], "root", m)
        # names that have no canonical order are fine by the letter
        names = ["T.r_a", "T.r_b", "T.r_c"]
        res = self.diff_sl(mk(self, rec_names=names),
                           mk(self, rec_names=names))
        self.assertTrue(res["root_content_equal"])
        with self.assertRaises(cd.Fatal):
            self.diff(mk(self, rec_names=names), mk(self, rec_names=names))

    # --- quot constants one by one -------------------------------------
    def _quot(self, ind_extra=False, type_extra=False, cyclic=False):
        b = Builder()
        u = b.lp("u")
        Q = b.const("Quot", [u])
        qt = b.pi("a", b.sort(u), b.sort(u))
        if type_extra:
            qt = b.pi("c", prop(b), qt)
        if cyclic:
            qt = b.pi("c", b.const("Quot.ind", [u]), qt)
        b.quot("Quot", qt, "type", ["u"])
        b.quot("Quot.mk", b.pi("a", b.sort(u), Q), "ctor", ["u"])
        b.quot("Quot.lift", b.pi("a", b.sort(u), Q), "lift", ["u"])
        ind = b.pi("a", Q, b.app(b.const("Quot.mk", [u]), b.bvar(0)))
        b.quot("Quot.ind", b.pi("c", prop(b), ind) if ind_extra else ind,
               "ind", ["u"])
        b.defn("R", prop(b), b.const("Quot", [0]))   # mentions Quot only
        return b

    def test_quot_constants_are_hashed_one_by_one_by_letter(self):
        res = self.diff_sl(self._quot(), self._quot())
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(res["old"]["closure_size"], 5)
        # only Quot.ind changed: CH(c) = (quot, kind, n, type)
        res = self.diff_sl(self._quot(), self._quot(ind_extra=True))
        self.assertTrue(res["root_content_equal"])
        self.assertEqual(self.classes(res, "old"),
                         {"Quot": "identical", "Quot.mk": "identical",
                          "Quot.lift": "identical", "Quot.ind": "root",
                          "R": "identical"})
        self.assertEqual(res["constants"]["old"]["Quot.ind"],
                         {"kind": "quot", "class": "root", "impact": 4,
                          "minimal": True})
        # Quot changed: the other three refer to it, by its CH
        res = self.diff_sl(self._quot(), self._quot(type_extra=True))
        self.assertFalse(res["root_content_equal"])
        cl = self.classes(res, "old")
        for m in ("Quot", "Quot.mk", "Quot.lift", "Quot.ind"):
            self.assertIn(cl[m], ("root", "derived"), m)
            self.assertFalse(res["constants"]["old"][m]["minimal"])
        self.assertEqual(cl["R"], "derived")
        # the default reading is the block (TestQuotBlockReading)
        res = self.diff(self._quot(), self._quot(ind_extra=True))
        self.assertFalse(res["root_content_equal"])

    def test_cycle_among_quot_constants_is_an_error_by_letter(self):
        with self.assertRaises(cd.Fatal) as cm:
            self.diff_sl(self._quot(cyclic=True), self._quot(cyclic=True))
        self.assertIn("cycle among the quot constants", str(cm.exception))

    # --- plumbing ------------------------------------------------------
    def test_the_two_modes_cannot_be_mixed(self):
        po = self.path(chain(Builder()))
        A = cd.Export(po, spec_literal=True)
        B = cd.Export(po)
        oa = A.closure(A.find_one("R"))
        ob = B.closure(B.find_one("R"))
        A.hash_closure(oa)
        B.hash_closure(ob)
        with self.assertRaises(cd.Fatal):
            cd.Differ(A, oa, B, ob)
        with self.assertRaises(cd.Fatal):
            cd.Differ(A, oa, B, ob, spec_literal=True)

    def test_cli_flag(self):
        b = Builder()
        twins(b, "axiom")
        b.defn("R", prop(b), b.const("a"))
        old = self.path(b)
        b = Builder()
        twins(b, "axiom")
        b.defn("R", prop(b), b.const("b"))
        new = self.path(b)
        out = os.path.join(self.dir, "cli.json")
        base = [sys.executable, "-I", SCRIPT, "diff", old, new,
                "--root-old", "R", "--root-new", "R", "--json", out]
        for flag, equal in (((), False), (("--spec-literal",), True)):
            r = subprocess.run(base + list(flag), stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE,
                               universal_newlines=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            with open(out, encoding="utf-8") as f:
                res = json.load(f)
            self.assertEqual(res["root_content_equal"], equal)
            self.assertEqual(res["beyond_spec"]["spec_literal"], bool(flag))
            self.assertEqual("MODE --spec-literal" in r.stdout, bool(flag))
            self.assertEqual(sorted(res), sorted(
                ["format", "old", "new", "root_content_equal", "counts",
                 "constants", "beyond_spec"]))


if __name__ == "__main__":
    unittest.main()
