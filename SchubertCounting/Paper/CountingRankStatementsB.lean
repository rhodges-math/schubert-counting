module

public import SchubertCounting.Paper.CountingRankStatements
public import SchubertCounting.Paper.CountingLatticeOptimizer

/-!
# Weight changes, the optimum formula and the least maximizing pair (statements)

The data `P : OptData k r s F` are those of the lattice optimization problem:
`A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` and `Σ = diag(π^{g_j})`; `H(Y) = ∑_f A_f ⊗ Y_f` is
`P.secondPencil K Y`.

* `RationalWeightBound` is the **rational weight bound**: for a nonzero `f ∈ 𝔻` given as the
  scalar output `C Q⁻¹ B` of a system affine in the signed letters `U_i^{±1}` with bordered square
  of order `q + 1`, and costs `a' = m a + ε` (`m ∈ {1, 2}`, `|ε_i| ≤ 1`),
  `|ord φ_{a'}(f) - m ord φ_a(f)| ≤ 2(q + 1)`. Here `φ_a(f)` is the output of the same system
  at the signed letters `π^{±a_i} U_i^{±1}` of `𝔻((π))` (`IsSysOutL`).
* `SecondWeightBound` is the **second weight bound**: with generic second matrices `Y_f` of size `h`
  (`rankGenSecond`), if `H(Y)` is invertible then so is `H'(Y)`, and
  `|orddet H'(Y) - m orddet H(Y)| ≤ s h (D + 1)`, `D` a bound for the degrees of the entries of the
  `B_f`.
* `OptimumFormula` is the **optimum formula**: the maximum `d` of `vol R - vol V` over the lattice
  pairs with `A_f V ⊆ R` exists, satisfies the min formula
  `d = min_{h,K,Y} h⁻¹ orddet H(Y)`, is attained by a substitution of size `h ≤ s + 1`, every
  maximizing pair and every minimizing substitution give an isomorphism `V^{⊕h} → R^{⊕h}` (the
  matrix of `H(Y)` in the bases of the lattices is a unit over `𝒪`), and some maximizing pair has
  `Σ𝒪^s ⊆ R`.
* `ChangeOptimum` is the **change of the optimum**: `|d' - m d| ≤ s (D + 1)` for `c' = m c + ε`.
* `LeastPair` is the **least maximizing pair**: the least maximizing pair `(V_*, R_*)` with
  `Σ𝒪^s ⊆ R_*` exists over `𝔻`; for every minimizing substitution over a finite extension `K`, its
  extension to `𝔻_K` is `(V_{s-1}, R_{s-1})` of the iteration `R_0 = Σ𝒪^s`,
`V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l`, and contains every
  `(V_l, R_l)`; and the lattices split over blocks on which the `A_f` are supported.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F]

section Signed

/-- The signed letters at costs `a` in `𝔻((π))`: `(i, true) ↦ π^{a_i} U_i` and
`(i, false) ↦ (π^{a_i} U_i)⁻¹`. -/
noncomputable def signedLetterL (a : Fin r → ℤ) : Fin r × Bool → Laur (SkewD k r)
  | (i, true) => letterL k r a i
  | (i, false) => (letterL k r a i)⁻¹

/-- An affine pencil in the signed letters, evaluated in `𝔻((π))` at costs `a`. -/
noncomputable def signedPencilL {m n : ℕ} (a : Fin r → ℤ)
    (B : Option (Fin r × Bool) → Matrix (Fin m) (Fin n) k) :
    Matrix (Fin m) (Fin n) (Laur (SkewD k r)) :=
  fun x y => constL k r (B none x y) + ∑ j, constL k r (B (some j) x y) * signedLetterL a j

/-- `x` is the scalar output `C Q⁻¹ B` at costs `a` of the system with bordered square
`[[Q, B], [C, 0]]` affine in the signed letters (`Q` invertible). -/
def IsSysOutL {q : ℕ} (a : Fin r → ℤ) (Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k)
    (B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k) (x : Laur (SkewD k r)) : Prop :=
  ∃ Qi : Matrix (Fin q) (Fin q) (Laur (SkewD k r)), signedPencilL a Q * Qi = 1 ∧
    Qi * signedPencilL a Q = 1 ∧ x = (signedPencilL a C * Qi * signedPencilL a B) 0 0

end Signed

/-- **The rational weight bound** `|ord φ_{a'}(f) - m ord φ_a(f)| ≤ 2(q + 1)`. -/
def RationalWeightBound : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r q : ℕ)
    (Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k)
    (B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k) (a a' : Fin r → ℤ) (m : ℤ)
    (x : Laur (SkewD k r)), (m = 1 ∨ m = 2) → (∀ i, |a' i - m * a i| ≤ 1) →
    IsSysOutL a Q B C x → x ≠ 0 →
    (∃ x', IsSysOutL a' Q B C x') ∧ ∀ x', IsSysOutL a' Q B C x' →
      ∃ o o' : ℤ, ordL x = o ∧ ordL x' = o' ∧ |o' - m * o| ≤ 2 * (q + 1)

/-- The field of rational functions in the entries of generic second matrices of size `h`. -/
abbrev GenSecond (k : Type*) [Field k] (F : Type*) (h : ℕ) : Type _ :=
  FractionRing (MvPolynomial (F × Fin h × Fin h) k)

variable (k) in
/-- **Generic second matrices** `Y_f` of size `h`: their entries are independent commuting
indeterminates. -/
noncomputable def rankGenSecond (h : ℕ) (f : F) : Matrix (Fin h) (Fin h) (GenSecond k F h) :=
  fun p q => algebraMap (MvPolynomial (F × Fin h × Fin h) k) (GenSecond k F h)
    (MvPolynomial.X (f, p, q))

/-- `D` bounds the degrees of the entries of the `B_f` (the path lengths of their acyclic
descriptions). -/
def OptData.DegBound (P : OptData k r s F) (D : ℕ) : Prop :=
  ∀ f i j, ∀ w ∈ (P.B f i j).coeff.support, w.toList.length ≤ D

/-- **The second weight bound** `|orddet H'(Y) - m orddet H(Y)| ≤ s h (D + 1)`. -/
def SecondWeightBound : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P P' : OptData k r s F)
    (m : ℤ) (D h : ℕ), (m = 1 ∨ m = 2) → P'.B = P.B → (∀ i, |P'.a i - m * P.a i| ≤ 1) →
    (∀ f, |P'.b f - m * P.b f| ≤ 1) → P.DegBound D →
    IsUnit (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) →
    IsUnit (P'.secondPencil (GenSecond k F h) (rankGenSecond k h)) ∧
      ∀ o o' : ℤ, IsOrdDet (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) o →
        IsOrdDet (P'.secondPencil (GenSecond k F h) (rankGenSecond k h)) o' →
          |o' - m * o| ≤ s * h * (D + 1)

/-- **The weight-change bounds** (the rational and the second weight bound). -/
def ChangeWeight : Prop := RationalWeightBound ∧ SecondWeightBound

section Extension

/-- Extension of constants `𝔻((π)) → 𝔻_K((π))`, coefficientwise. -/
noncomputable def extendL (K : Type*) [Field K] [Algebra k K] (r : ℕ) :
    Laur (SkewD k r) →+* Laur (SkewD K r) :=
  MNSeries.mapCoeffHom (extendD K r)

/-- `G ⊗ I_h`. -/
def kronId {α : Type*} [Zero α] {n h : ℕ} (G : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin n × Fin h) (Fin n × Fin h) α := fun p q => if p.2 = q.2 then G p.1 q.1 else 0

/-- The extension of a set of columns to `𝔻_K((π))`: the right `𝒪_K`-span of its image. -/
noncomputable def extendSet (K : Type*) [Field K] [Algebra k K]
    (V : Set (Fin s → Laur (SkewD k r))) :
    Set (Fin s → Laur (SkewD K r)) :=
  rSpan ((fun x => fun i => extendL K r (x i)) '' V)

end Extension

namespace OptData

variable (P : OptData k r s F)

/-- The conclusions of the **optimum formula** for the maximum `d`. -/
def OptimumAt (d : ℤ) : Prop :=
  P.IsMaxValue d ∧ P.MinFormula d ∧
  (∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K), 0 < h ∧ h ≤ s + 1 ∧
      IsOrdDet (P.secondPencil K Y) (h * d)) ∧
  (∀ (V R : Set (Fin s → Laur (SkewD k r))) (GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))),
    P.IsMaximizing d V R → latOf GV = V → latOf GR = R → IsUnit GV → GRi * GR = 1 →
    GR * GRi = 1 → ∀ (h : ℕ) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
      (Y : F → Matrix (Fin h) (Fin h) K), 0 < h → IsOrdDet (P.secondPencil K Y) (h * d) →
        IsIntUnit (kronId (GRi.map (extendL K r)) * P.secondPencil K Y *
          kronId (GV.map (extendL K r)))) ∧
  ∃ V R, P.IsMaximizing d V R ∧ latOf P.sigmaMat ⊆ R

end OptData

/-- **The optimum formula.** -/
def OptimumFormula : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P : OptData k r s F),
    P.HasFull → ∃ d, P.OptimumAt d

/-- **The change of the optimum** under `c' = m c + ε`. -/
def ChangeOptimum : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P P' : OptData k r s F)
    (m : ℤ) (D : ℕ) (d d' : ℤ), (m = 1 ∨ m = 2) → P'.B = P.B → (∀ i, |P'.a i - m * P.a i| ≤ 1) →
    (∀ f, |P'.b f - m * P.b f| ≤ 1) → (∀ j, |P'.g j - m * P.g j| ≤ 1) → P.DegBound D →
    P.IsMaxValue d → P'.IsMaxValue d' → |d' - m * d| ≤ s * (D + 1)

/-- `K_{ij}`: insert a column in slice `j`, apply `Hi = H(Y)⁻¹`, project to slice `i`. -/
noncomputable def invSlice {K : Type*} [Field K] {h : ℕ}
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) (i j : Fin h)
    (x : Fin s → Laur (SkewD K r)) : Fin s → Laur (SkewD K r) :=
  fun p => (Hi *ᵥ fun q => if q.2 = j then x q.1 else 0) (p, i)

namespace OptData

variable (P : OptData k r s F) {K : Type*} [Field K] [Algebra k K] {h : ℕ}

/-- The row lattices `R_l` of the **pair iteration**: `R_0 = Σ𝒪^s`, `R_{l+1} = R_0 + ∑_f A_f V_l`.
-/
noncomputable def pairR (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) :
    ℕ → Set (Fin s → Laur (SkewD K r))
  | 0 => latOf (P.sigmaMat.map (extendL K r))
  | l + 1 => rSpan (latOf (P.sigmaMat.map (extendL K r)) ∪
      {y | ∃ f x, x ∈ rSpan {z | ∃ i j w, w ∈ pairR Hi l ∧ z = invSlice Hi i j w} ∧
        y = P.rawMat K f *ᵥ x})

/-- The variable lattices `V_l = ∑_{i,j} K_{ij} R_l` of the **pair iteration**. -/
noncomputable def pairV (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) (l : ℕ) :
    Set (Fin s → Laur (SkewD K r)) :=
  rSpan {z | ∃ i j w, w ∈ P.pairR Hi l ∧ z = invSlice Hi i j w}

/-- The conclusions of the **least maximizing pair** statement for the maximum `d` and the pair
`(Vs, Rs)`. -/
def LeastPairAt (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))) : Prop :=
  P.IsLeastMaxPair d Vs Rs ∧
  (∀ (h : ℕ) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
    (Y : F → Matrix (Fin h) (Fin h) K) (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) _),
    0 < h → IsOrdDet (P.secondPencil K Y) (h * d) → P.secondPencil K Y * Hi = 1 →
    Hi * P.secondPencil K Y = 1 →
      extendSet K Rs = P.pairR Hi (s - 1) ∧ extendSet K Vs = P.pairV Hi (s - 1) ∧
      ∀ l, P.pairR Hi l ⊆ extendSet K Rs ∧ P.pairV Hi l ⊆ extendSet K Vs) ∧
  ∀ (τ τ' : Type) (β : Fin s → τ) (γ : Fin s → τ') [DecidableEq τ] [DecidableEq τ'],
    (∀ f, ∃ u v, ∀ i j, P.B f i j ≠ 0 → β i = u ∧ γ j = v) →
    (∀ x ∈ Rs, ∀ u, (fun i => if β i = u then x i else 0) ∈ Rs) ∧
    ∀ x ∈ Vs, ∀ v, (fun j => if γ j = v then x j else 0) ∈ Vs

end OptData

/-- **The least maximizing pair.** -/
def LeastPair : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P : OptData k r s F),
    P.HasFull → ∃ d Vs Rs, P.LeastPairAt d Vs Rs

end Counting
