# A Newton tree formula for the motivic Milnor fiber of a polynomial in two functions

This repository contains a paper, and the Lean 4 formalization of its Sections 2-5. The paper is a
companion to *A local Thom–Sebastiani formula for all exponents*, cited below as [TS], whose paper and
formalization are in
[Thom-Sebastiani-formula](https://github.com/daviddhilbert/Thom-Sebastiani-formula) (release
`formalization-v1.0`).

For two regular functions `g`, `f` vanishing at a point of a smooth complex variety, and any nonzero
polynomial `P` in two variables without constant term, the paper computes the motivic Milnor fiber of
`P(g, f)` in the Grothendieck ring of varieties with good `μ̂`-actions, without inverting the class of
the affine line. The functions may share variables, and `P` is arbitrary: it may have several Newton
edges, vertices off the axes, multiple roots of edge polynomials, and multiple factors.

The computation is a recursion along the Newton tree of `P`:

- At each node, a pair of functions is defined on a definable set in the valued field, and the Milnor
  fiber is cut along the Newton polygon into vertex terms, edge terms and contact terms.
- The contact terms cancel at simple roots outside a finite set of exceptional pairs.
- Multiple roots create the children of a node. The tree of the reduced polynomial is finite, and
  repeated factors have a contact formula of their own.

As in [TS], every term is a motivic volume in the sense of Forey and Yin, *Bounded integral and motivic
Milnor fiber* ([diamond-integral](https://github.com/daviddhilbert/diamond-integral)), over the field of
complex Laurent series, and the formula uses no resolution of singularities. Section 6 bounds the walls
and the exceptional slopes of the root by a log resolution of `gf`, and computes the equivariant Euler
characteristic.

## Contents

- [`paper/newton-tree.tex`](paper/newton-tree.tex): the paper, with its compiled
  [PDF](paper/newton-tree.pdf).
- `section 2`, ..., `section 5`: the Lean 4 formalization, one folder and one library
  `NewtonTreeSectionN` per section of the paper, each with `TARGETS.md` (the statements of the section,
  their Lean names and status, and every deliberate difference from the paper) and `STATUS.md`;
  [`NewtonTree.lean`](NewtonTree.lean) imports them all.
- [`verification/AxiomAudit.lean`](verification/AxiomAudit.lean): the axiom audit.

## Building the paper

The paper is written for the Tectonic engine:

```
tectonic paper/newton-tree.tex
```

## Formalization

The formalization is built on that of [TS], pinned to its release `formalization-v1.0`; all other pins
are those of that release, with Lean 4.35.0. It has 48 modules, about 18,000 lines.

It covers Sections 2-5, and the Main Theorem of the introduction, which is Theorem 5.4 for the tube
([`section 5/TARGETS.md`](section%205/TARGETS.md)). Not formalized:

- Section 6 (a log resolution of `gf`), which Sections 2-5 do not use, and Section 7 (examples).
- Remarks 3.3, 3.4 and 5.5. Remark 3.4 rests on [TS] Example 11.1, which the formalization of [TS] does
  not cover.
- Two sentences without a number: the zero loci contained in the sets `A^±_q` of Section 2, and the
  pairs of the nodes as pullbacks from the universal pair in Section 4.
- Equations (5.1) and (5.2), which are internal to a proof that Lean replaces by another one.

Theorem 5.4 (c) and part (c) of the Main Theorem identify the left side of the formula with the Milnor
class of `P(g, f)` on the tube, as defined in [TS]. The identification of that class with the motivic
Milnor fiber of Denef and Loeser, after inverting the class of the affine line, is that of Section 2 of
[TS], with its scope: in full on affine space, and for other smooth varieties through an étale chart
taken as data.

The main differences from the paper, all recorded in the `TARGETS.md` files:

- The Newton data are indexed by slopes, and the nodes of the tree by paths.
- Several statements hold under weaker hypotheses than in the paper.
- Proposition 4.5 (b), the finiteness of the tree, has an algebraic proof (truncated branches and a
  Bezout identity).
- Theorem 5.2 (a) is proved through cone charts and a shift of the last coordinate.

Build and audit:

```
lake exe cache get
lake build
lake env lean verification/AxiomAudit.lean
```

The first build also compiles [TS] and the libraries it depends on. The audit fails if a declaration of
the formalization depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (a
`sorry` shows up as `sorryAx`), or if the formalization declares an axiom. Continuous integration runs
the build and the audit on every push.

## License

Everything in this repository, the paper included, is licensed under the Apache License,
Version 2.0. See [LICENSE](LICENSE).
