import NewtonTreeSection2

/-! # Section 3: the Newton data of a polynomial, indexed by slopes (definitions)

A complex polynomial `P = ∑_{(i, j) ∈ S} c_{ij} G^i F^j` in two variables is a
`P : MvPolynomial (Fin 2) ℂ`; an exponent `m : Fin 2 →₀ ℕ` stands for `(i, j) = (m 0, m 1)`, and
`S = P.support`. A rational slope `q = p/r` is taken in lowest terms (`p = |num q|`, `r = den q`).

The Newton polygon is described through its slopes rather than through a list of vertices:

* `slopeWeight q m = r i + p j`, the linear form `L_q`; `newtonFace P q`, the points of `S` where
  `L_q` is minimal;
* `edgeSlopes P`, the positive slopes whose face has at least two points: the slopes `q_κ` of the
  compact edges `e_κ`;
* `faceBase P q` and `faceTop P q`, the points of the face with the least and the largest `j`: for
  an edge slope `q = q_κ` these are the end points `V_{κ−1}` and `V_κ` of `e_κ`, and `faceBase P 0`
  is the last vertex `V_{h_P}`;
* `edgePoly P q = ∑_k c_{V_{κ−1} + k(−p, r)} Y^k`, the edge polynomial `Q_κ`, and
  `edgeLevel P q = m_κ`, the value of `L_q` on the edge;
* `regionLowers P = {0} ∪ edgeSlopes P`, the lower ends `q_{κ+1}` of the open slope intervals
  `(q_{κ+1}, q_κ)` (with `q_{h_P+1} = 0`), and `upperSlope P a`, the upper end (`⊤` for `q_0 = ∞`).
  The vertex of the interval with lower end `a` is `faceBase P a`.

The paper's indexing is recovered through `edgeList P` (the edge slopes in decreasing order),
`numEdges P = h_P`, `edgeSlope P κ = q_κ` and `vertex P κ = V_κ`; the module `NewtonData` proves that
these are the vertices, edges, slopes and edge polynomials of the Newton polygon. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section3

open Classical

/-! ## Exponents -/

/-- The exponent `(i, j)` as an element of `Fin 2 →₀ ℕ`. -/
def expPt (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j]

@[simp] theorem expPt_zero (i j : ℕ) : expPt i j 0 = i := rfl

@[simp] theorem expPt_one (i j : ℕ) : expPt i j 1 = j := rfl

/-! ## Faces and edges, indexed by slopes -/

variable (P : MvPolynomial (Fin 2) ℂ)

/-- The linear form `L_q(i, j) = r i + p j`, for `q = p/r` in lowest terms. -/
def slopeWeight (q : ℚ) (m : Fin 2 →₀ ℕ) : ℕ := q.den * m 0 + q.num.natAbs * m 1

/-- The face of slope `q`: the points of the support `S` of `P` at which `L_q` is minimal. -/
def newtonFace (q : ℚ) : Finset (Fin 2 →₀ ℕ) :=
  P.support.filter (fun m => ∀ m' ∈ P.support, slopeWeight q m ≤ slopeWeight q m')

/-- The slope `(i₁ − i₂)/(j₂ − j₁)` of the line through two exponents. -/
def pairSlope (m₁ m₂ : Fin 2 →₀ ℕ) : ℚ := ((m₁ 0 : ℚ) - m₂ 0) / ((m₂ 1 : ℚ) - m₁ 1)

/-- The edge slopes: the positive slopes `q` whose face has at least two points (they are slopes
of lines through two points of the support, which makes the set finite). -/
def edgeSlopes : Finset ℚ :=
  ((P.support ×ˢ P.support).image (fun x => pairSlope x.1 x.2)).filter
    (fun q => 0 < q ∧ 1 < (newtonFace P q).card)

/-- The point of the face of slope `q` with the least `j` (`0` if the face is empty). -/
def faceBase (q : ℚ) : Fin 2 →₀ ℕ :=
  if h : (newtonFace P q).Nonempty then
    Classical.choose ((newtonFace P q).exists_min_image (fun m => m 1) h)
  else 0

/-- The point of the face of slope `q` with the largest `j` (`0` if the face is empty). -/
def faceTop (q : ℚ) : Fin 2 →₀ ℕ :=
  if h : (newtonFace P q).Nonempty then
    Classical.choose ((newtonFace P q).exists_max_image (fun m => m 1) h)
  else 0

/-- For a point `m = faceBase P q + k(−p, r)` of the face of slope `q`, the index `k`. -/
def faceStep (q : ℚ) (m : Fin 2 →₀ ℕ) : ℕ := (m 1 - faceBase P q 1) / q.den

/-- The edge polynomial `Q(Y) = ∑_k c_{V + k(−p, r)} Y^k` of the face of slope `q`, where `V` is
its base point `faceBase P q`. -/
def edgePoly (q : ℚ) : Polynomial ℂ :=
  ∑ m ∈ newtonFace P q, Polynomial.monomial (faceStep P q m) (P.coeff m)

/-- The value `m_q` of `L_q` on its face. -/
def edgeLevel (q : ℚ) : ℕ := slopeWeight q (faceBase P q)

/-- The lower ends of the open slope intervals: `0` and the edge slopes. -/
def regionLowers : Finset ℚ := insert 0 (edgeSlopes P)

/-- The upper end of the open slope interval with lower end `a`: the least edge slope above `a`,
or `⊤` (standing for `∞`) if there is none. -/
def upperSlope (a : ℚ) : WithTop ℚ := ((edgeSlopes P).filter (fun q => a < q)).min

/-! ## The paper's indexing -/

/-- The edge slopes in decreasing order, `[q_1, …, q_{h_P}]`. -/
def edgeList : List ℚ := (edgeSlopes P).sort (· ≥ ·)

/-- The number `h_P` of compact edges. -/
def numEdges : ℕ := (edgeSlopes P).card

/-- The slope `q_κ` of the edge `e_κ`, for `1 ≤ κ ≤ h_P`; it is `0` for `κ = h_P + 1`. -/
def edgeSlope (κ : ℕ) : ℚ := (edgeList P).getD (κ - 1) 0

/-- The vertex `V_κ`, `0 ≤ κ ≤ h_P`: the base point of the face of slope `q_{κ+1}` (with
`q_{h_P+1} = 0`). -/
def vertex (κ : ℕ) : Fin 2 →₀ ℕ := faceBase P (edgeSlope P (κ + 1))

end NewtonTree.Section3
