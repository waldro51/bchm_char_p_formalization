# Spec: statement-closure diff of two Lean kernel exports

## Purpose

A theorem `S` is proved in environment OLD (Lean 4.33.1 + an August Mathlib).
Another theorem assumes "the same" `S` as a hypothesis in environment NEW
(Lean 4.37.0-rc1 + a December Mathlib). The statement was produced from the
same source text in both. We must decide, at the level of kernel terms,
whether `S` means the same thing in both environments, and if not, list
exactly which constants underneath it differ and why (own body changed, or
only because something below changed).

The dangerous error is a FALSE "identical". A spurious "different" is
acceptable; a spurious "identical" is not.

## Input

Two NDJSON files written by `lean4export` / `leanexport`, format 3.1.0.
The format is specified in
`format_ndjson.md` in the `leanprover/lean4export` repository, and the
exporter source is next to it (`Export.lean`, `Main.lean`, `Export/`).
Each file holds interned tables (`in` names, `il` levels, `ie` exprs; index 0
is the anonymous name / level zero and is implicit) and declarations
(`axiom`, `def`, `opaque`, `thm`, `quot`, `inductive` with `types`, `ctors`,
`recs`). Files are large: about 3.4 million lines, 176 MB each. Do not
assume declarations appear after the constants they mention.

## Names

Render a name as its components joined by `.`. A numeric component is its
decimal value. A string component is used verbatim, except that a component
which is empty or contains `.` is wrapped in `«»`. The anonymous name is
`[anonymous]`.

## Semantic dependencies and the statement closure

`deps(c)` = constants referenced (by `const` nodes, and by the `typeName` of
`proj` nodes) in:

- axiom: its type
- def: its type and value
- opaque: its type and value
- thm: its type ONLY (the proof is not part of what a statement means)
- quot: the type; and the four quot constants are one block: each depends on
  the other three
- inductive type, constructor, recursor: these come in one mutual block (one
  `inductive` record). Every member of a block depends on every other member
  and on every constant referenced in any member's type and in any recursor
  rule `rhs`.

`SC(root)` = the smallest set containing `root` and closed under `deps`. A
dependency that is not declared in the file is an error (report it; do not
silently skip).

## Content hash CH(c): the kernel-level identity of a constant, independent of names

`CH` is a cryptographic hash (use `hashlib.blake2b`, digest at least 16
bytes) defined by recursion on the dependency order.

Expression hashing:
- `bvar i`, `sort level`, `app`, `lam`, `forallE`, `letE`, `proj`, `natVal`,
  `strVal` are hashed structurally with distinct tags.
- Binder NAMES are ignored. Binder INFO is ignored. `letE.nondep` is ignored.
  `mdata` is transparent: hash of `mdata e` is the hash of `e`.
- Levels are hashed structurally, NOT normalized (`max u v` differs from
  `max v u`). A level parameter is hashed by its POSITION in the
  `levelParams` list of the declaration being hashed, not by its name. Note
  that expression ids are shared between declarations whose `levelParams`
  differ, so a memo keyed only on the expression id is unsound for
  expressions that contain level parameters.
- `const n us` is hashed as (`CH(n)`, levels), i.e. by the CONTENT of the
  referenced constant, not its name. Inside the declarations of an inductive
  block, references to members of the same block are hashed positionally:
  (`self-type`, index of the type in the block), (`self-ctor`, type index,
  ctor index), (`self-rec`, index of the recursor in `recs`).
- `proj typeName idx struct` is hashed as (`CH(typeName)` or the positional
  form, idx, hash of struct).

Constant hashing (n = number of level params):
- axiom: (`axiom`, n, type, isUnsafe)
- def: (`def`, n, type, value, safety). `hints` and `all` are NOT included.
- opaque: (`opaque`, n, type, value, isUnsafe)
- thm: (`thm`, n, type). The value is NOT included.
- quot: (`quot`, kind, n, type)
- inductive block: block hash `BH` = hash of, for each type in the order of
  `types`: (n, type, numParams, numIndices, isUnsafe, and for each of its
  constructors in the order of the type's `ctors` list: (n, type, numParams,
  numFields)). Recursor hash `RH` = hash of, for each recursor in the order
  of `recs`: (n, type, numParams, numIndices, numMotives, numMinors, k, and
  for each rule: (positional ctor, nfields, rhs)).
  `CH(type i)` = (BH, RH, `type`, i); `CH(ctor i j)` = (BH, RH, `ctor`, i, j);
  `CH(rec r)` = (BH, RH, `rec`, r).
- The only cycles are inside inductive blocks and the quot block. If any
  other dependency cycle is found among constants of the closure, stop with
  an error naming the cycle.

## Classification

Let `A = SC_old(rootOld)` and `B = SC_new(rootNew)`. For every `a` in `A`
(and symmetrically every `b` in `B`, with old/new swapped):

1. `identical`: a constant with the same name is in `B`, with equal `CH`.
2. else `renamed`: some constant in `B` has `CH` equal to `CH(a)`.
3. else `only`: no constant with the same name is in `B`.
4. else (same name in `B`, different `CH`): `derived` if `a` and its
   same-named partner `b` are SHALLOW-EQUAL, otherwise `root`.

SHALLOW-EQUAL(a, b): the two declarations are structurally equal exactly as
for `CH` (same ignored fields, level params by position), except that a
reference to constant `x` on the old side and `y` on the new side counts as
equal iff `name(x) == name(y)` OR `CH_old(x) == CH_new(y)`. For members of
inductive blocks, shallow-equality is a property of the whole block: the
blocks must have the same shape and all corresponding fields listed under
BH and RH must be shallow-equal. For the quot block likewise.

So `root` means "this constant's own body changed"; `derived` means "its
body is the same but something it refers to changed".

For each constant classified `derived`, `root` or `only` (the changed set of
its side) also compute:
- `impact`: the number of constants of the same side's closure that depend
  on it transitively (not counting itself).
- `minimal`: true iff none of its transitive dependencies is in the changed
  set of its side.

`root_content_equal` = `CH_old(rootOld) == CH_new(rootNew)`.

## Command line and output

```
python3 -I closure_diff.py diff OLD.ndjson NEW.ndjson --root-old NAME --root-new NAME --json OUT.json
```

`OUT.json`:

```
{
  "format": 1,
  "old": {"file": str, "root": str, "lean": str, "closure_size": int},
  "new": {"file": str, "root": str, "lean": str, "closure_size": int},
  "root_content_equal": bool,
  "counts": {"old": {"identical": int, "renamed": int, "derived": int, "root": int, "only": int},
             "new": {... same keys ...}},
  "constants": {
    "old": {"<name>": {"kind": "axiom|def|opaque|thm|quot|inductive|ctor|rec",
                        "class": "identical|renamed|derived|root|only",
                        "impact": int, "minimal": bool}, ...},
    "new": { ... }
  }
}
```

`impact` and `minimal` are present only for `derived`, `root`, `only`.
`lean` is the `meta.lean.version` string of the file.

## Engineering constraints

- Python 3 standard library only. Must run with `python3 -I`.
- Iterative algorithms only: expression DAGs are deep, recursion will
  overflow.
- Must handle two 176 MB inputs in a few minutes and a few GB of memory.
- Exit status 0 on success whatever the result; nonzero only on errors.
