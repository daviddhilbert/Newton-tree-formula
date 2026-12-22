# Section 4 targets

Section 4 (The Newton substitution and the Newton tree) of the paper `paper/newton-tree.tex`:
Convention 4.1, Lemma 4.2 (a)-(c), Definition 4.3, Theorem 4.4 (a), (b) and Proposition 4.5 (a), (b).

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started); **reused** (no
new declaration); **not formalized** (left out, see the notes).

All declarations are in the namespace `NewtonTree.Section4`; Section 3 declarations are in
`NewtonTree.Section3`, Section 2 declarations in `NewtonTree.Section2`, [TS] declarations in
`AllExponent.SectionN`.

All rows are proved or reused, except the one marked not formalized, and the modules are imported by
the section root `NewtonTreeSection4.lean` (22 December 2026;
`lake build` and the axiom audit pass, see `STATUS.md`).

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Convention 4.1 (the Bezout pair `(a_0, b_0)`) | `bezoutA`, `bezoutB`, `slopeA`, `slopeB` | `Bezout` | proved (definitions) |
| Convention 4.1: `a_0 r + b_0 p = 1`, `0 ≤ a_0 < p` | `convention_4_1`, `slope_bezout` | `Bezout` | proved |
| Convention 4.1: uniqueness | `convention_4_1_unique` | `Bezout` | proved |
| Convention 4.1: `(0, 1)` for `p = 1` | `convention_4_1_one` | `Bezout` | proved |
| Lemma 4.2: `k_0` and `P_1` | `uExp`, `childShift`, `childPoly`, `childShift_le` | `ChildPoly` | proved |
| Lemma 4.2 (b), the algebraic identity in any field, and over any commutative ring for units | `childPoly_eval`, `childPoly_eval_units` | `ChildPoly` | proved |
| Lemma 4.2 (c): `P_1(0, 0) = 0` | `lemma_4_2_c_constantCoeff` | `ChildNewton` | proved |
| Lemma 4.2 (c): the terms of least degree in `F_1` | `partDegF`, `lemma_4_2_c_lowest` | `ChildNewton` | proved |
| Lemma 4.2 (c): `P_1 ≠ 0` | `lemma_4_2_c_ne_zero` | `ChildNewton` | proved |
| Lemma 4.2 (c): the first vertex `(μ, m_κ)` | `lemma_4_2_c_vertex` | `ChildNewton` | proved |
| Lemma 4.2 (c): the edges of `P_1` (`∑ d' p' ≤ μ`, from the proof) | `lemma_4_2_c_edges` | `ChildNewton` | proved |
| Lemma 4.2 (c): the multiplicities of the roots of the edge polynomials of `P_1` | `lemma_4_2_c_mult` | `ChildNewton` | proved |
| Lemma 4.2: `A_1`, `G_1`, `F_1` | `contactIncl`, `childG_graph_definable`, `childG`, `childF_graph_definable`, `childF` | `Substitution` | proved (definitions) |
| Lemma 4.2 (a) | `lemma_4_2_a` | `Substitution` | proved |
| Lemma 4.2 (b) | `lemma_4_2_b` | `Substitution` | proved |
| Definition 4.3: the children of a node | `simpleRoots`, `multipleRoots`, `childIndex`, `mem_childIndex`, `isRoot_of_mem_multipleRoots`, `two_le_of_mem_multipleRoots`, `roots_toFinset_eq_union` | `Tree` | proved |
| Definition 4.3: the nodes and their polynomials | `nodePoly`, `IsNode`, `newtonTree`, `nil_mem_newtonTree`, `cons_mem_newtonTree` | `Tree` | proved (definitions) |
| Definition 4.3: the pairs of the nodes | `PairData`, `PairData.child`, `nodePair` | `Tree` | proved (definitions) |
| Definition 4.3: the nodes are pairs with polynomials as in Section 3 | `nodePoly_ne_zero`, `nodePoly_constantCoeff`, `isPair_nodePair`, `step_pos_of_mem_newtonTree` | `Tree` | proved |
| Definition 4.3: the terms `T^v_κ`, `Ψ̇^v_κ`, `Ψ̈^v_κ`, `C^v_κ(c)`, `K^v_κ(c)` of a node (those of Definition 3.1 for the pair and the polynomial of the node) | Section 3 `vertexTerm`, `edgePsiDot`, `edgePsiDdot`, `edgeContactClass`, `edgeContactTerm`, applied to `nodePair D v` and `nodePoly P v` (no new declaration) | | reused |
| Definition 4.3, last paragraph: the polynomials and the shape of the tree depend only on `P` | by construction: `nodePoly` and `newtonTree` take `P` alone (note 1) | `Tree` | proved (definitions) |
| Definition 4.3, last paragraph: the pairs of the nodes are pulled back from those of the universal pair along `(G, F)` | none | | not formalized (note 4) |
| Theorem 4.4: the sums of the terms at a node (`Ψ̈` does not occur in them), full subtrees and their boundary | `nodeMainTerm`, `nodeMultipleTerm`, `nodeRadialTerm`, `nodeContactTerm`, `IsFullSubtree`, `treeBoundary` | `TreeFormula` | proved (definitions) |
| Theorem 4.4 (a) | `theorem_4_4_a` | `TreeFormula` | proved |
| Theorem 4.4 (b) | `theorem_4_4_b`, `theorem_4_4_b_exceptional` | `TreeFormula` | proved |
| Proposition 4.5 (a) | `creationMult`, `proposition_4_5_a` | `Multiplicity` | proved |
| Proof of Proposition 4.5 (b): an infinite path in an infinite finitely branching tree (König) | `exists_path_of_infinite` | `PathLemma` | proved |
| Proof of Proposition 4.5 (b): a Bezout identity `A P + B ∂P/∂G = Δ(F)` for squarefree `P` | `exists_bezout_of_squarefree` | `Separable` | proved |
| Proof of Proposition 4.5 (b): the order estimate along a truncated branch | `sVar`, `stepUp`, `liftPt`, `polyChain`, `branch_estimate` | `Branch` | proved |
| Proposition 4.5 (b) | `proposition_4_5_b` | `Finiteness` | proved |

## Notes

1. **The tree as paths.** A node is the list of the choices `(q, c)` (edge slope, root of multiplicity
   at least `2` of the edge polynomial) made along the path from the root, the last choice first: the
   root is `[]`, the children of `v` are `s :: v` for `s ∈ childIndex (nodePoly P v)`, the parent of
   `s :: v` is `v`. The polynomial `nodePoly P v` and the pair `nodePair D v` are defined by recursion
   along the path; the set of nodes `newtonTree P` and the polynomials depend only on `P`, and the pair
   of a node depends only on the path and the pair `D` of the root.
2. **Generality.** As in Section 2 (its note 1), `A ⊆ VF^n` is any set definable over `ℂ`, also in
   Theorem 4.4. The arithmetic statements of Convention 4.1 also allow `r = 0` (then `p = 1`). Lemma
   4.2 (a), (b) need only `q > 0` and `c ≠ 0` (and the pair positivity for (a)), and the coefficient
   identities of Lemma 4.2 (c) hold for every `c`, not only for roots. Proposition 4.5 (a) is stated for
   consecutive nodes, which gives it along any path. Proposition 4.5 (b) does not need `P(0, 0) = 0`:
   a polynomial with a constant term has no edge, so its tree is the root alone.
3. **Proof of Proposition 4.5 (b).** The proof does not follow the paper's route through points of
   the ambient field (Steps 1-5), which needs squarefreeness of `P_v` in `ℂ[G_v, F_v^{±1}]` at every
   node. It is algebraic: an infinite tree has an infinite path (`PathLemma`); along it the creation
   multiplicities are eventually constant (`proposition_4_5_a`), and then every step has `p = 1` and
   is the only edge of its node (Lemma 4.2 (c)); a truncated branch through the constant part,
   evaluated in dual numbers over Laurent series (`Branch`), makes `P` and `∂P/∂G` vanish to an order
   that grows without bound at points `(X, Y)` with `ord Y` fixed, which contradicts the Bezout
   identity `A P + B ∂P/∂G = Δ(F)`, `Δ ≠ 0`, that holds because `P` is squarefree (`Separable`).
4. **Not formalized:** the last sentence of the paragraph after Definition 4.3, that the pairs of the
   nodes are pulled back from those of the universal pair along `(G, F)`. The tree is built by recursion
   from the pair of the root, and no lemma identifies it with the pullback.
