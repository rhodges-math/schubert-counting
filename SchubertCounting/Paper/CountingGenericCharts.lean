module

public import SchubertCounting.Paper.CountingGenericDeodharCover
public import SchubertCounting.Paper.CountingFormulaSpace

/-!
# At a general target every solution of (2.7) lies in both charts

The first assertion of Proposition 2.28: requiring either flag to lie outside its open Deodhar
component gives an incidence of dimension less than `m + ℓ(w) = N`, which misses a general `g`.
The dimension count is made with transcendence degrees. By the Deodhar cover (`richardson_deodhar`),
a solution `(F•, G•)` of (2.7) has representatives `F = L₁ P_z c₁`, `G = L₂ P_z c₂` with `L₁`, `L₂`
products of lower shears in `d₁ ≤ ℓ(a) - ℓ(z)` and `d₂ ≤ ℓ(a') - ℓ(z)` parameters, with equality
only for the charts (2.25). Then `S = L₁⁻¹ g L₂` lies in the space `𝒮` of (2.10), so the `N` lower
entries of `g = L₁ S L₂⁻¹` are values of polynomials in `d₁ + m + d₂` variables (`genericTarget`).
If either flag lies outside its chart, `d₁ + m + d₂ < m + ℓ(w) = N`, and `N` values of polynomials
in fewer than `N` variables are algebraically dependent (`not_algebraicIndependent_of_card_lt`). So
at a target whose lower entries are algebraically independent over a field `k`, every solution lies
in both charts at nonzero parameters (`pairSolution_mem_charts`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- **Values of fewer polynomials than points are dependent**: the values at a point of `|ι|`
polynomials in fewer than `|ι|` variables over `k` are algebraically dependent over `k`. -/
theorem not_algebraicIndependent_of_card_lt {k K : Type} [Field k] [Field K] [Algebra k K]
    {ι σ : Type} [Fintype ι] [Fintype σ] (h : Fintype.card σ < Fintype.card ι)
    (f : ι → MvPolynomial σ k) (x : σ → K) :
    ¬ AlgebraicIndependent k fun i => aeval x (f i) := by
  intro hind
  have hf : AlgebraicIndependent k f := AlgebraicIndependent.of_comp (aeval x) hind
  have hc := hf.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype,
    Cardinal.lift_natCast, Nat.cast_le] at hc
  omega

/-- A lower unitriangular matrix has determinant `1`. -/
theorem IsLowerUni.det_eq_one {R : Type*} [CommRing R] {L : Matrix (Fin n) (Fin n) R}
    (hL : IsLowerUni L) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L fun i j hij => hL.1 i j (OrderDual.toDual_lt_toDual.1 hij)]
  exact Finset.prod_eq_one fun i _ => hL.2 i

/-- The elements of `𝒮` commute with ring homomorphisms. -/
theorem spaceElem_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {z : Equiv.Perm (Fin n)} (s : AllowedPos z → R) :
    (spaceElem s).map φ = spaceElem fun f => φ (s f) := by
  ext i j
  simp only [Matrix.map_apply, spaceElem, map_sum, apply_ite φ, map_zero]

/-- The parameters of the first Deodhar factor among the variables `(t₁, s, t₂)`. -/
noncomputable def genericFirst {k : Type} [CommRing k] (d₁ : ℕ) {β : Type} :
    ℕ → MvPolynomial (Fin d₁ ⊕ β) k :=
  fun j => if h : j < d₁ then X (Sum.inl ⟨j, h⟩) else 0

/-- **The generic target** `L₁(t₁) S(s) L₂(t₂)⁻¹` over the polynomial ring in the variables
`(t₁, s, t₂)`, the inverse of the unitriangular `L₂` being its adjugate. -/
noncomputable def genericTarget {k : Type} [CommRing k] (z : Equiv.Perm (Fin n))
    (w₁ w₂ : List (Fin (n - 1))) (st₁ st₂ : List DeodharStep) :
    Matrix (Fin n) (Fin n)
      (MvPolynomial (Fin (deodharCount st₁) ⊕ (AllowedPos z ⊕ Fin (deodharCount st₂))) k) :=
  deodharLower 1 w₁ st₁ (genericFirst (deodharCount st₁)) *
    spaceElem (fun f => X (Sum.inr (Sum.inl f))) *
      adjugate (deodharLower 1 w₂ st₂
        fun j => if h : j < deodharCount st₂ then X (Sum.inr (Sum.inr ⟨j, h⟩)) else 0)

/-- The generic target evaluates to `L₁(q₁) S(s) adj L₂(q₂)`. -/
theorem genericTarget_map {k K : Type} [CommRing k] [CommRing K] [Algebra k K]
    (z : Equiv.Perm (Fin n)) (w₁ w₂ : List (Fin (n - 1))) (st₁ st₂ : List DeodharStep)
    (q₁ q₂ : ℕ → K) (s : AllowedPos z → K) :
    (genericTarget (k := k) z w₁ w₂ st₁ st₂).map
        (aeval (Sum.elim (fun j : Fin (deodharCount st₁) => q₁ j)
          (Sum.elim s fun j : Fin (deodharCount st₂) => q₂ j))).toRingHom =
      deodharLower 1 w₁ st₁ q₁ * spaceElem s * adjugate (deodharLower 1 w₂ st₂ q₂) := by
  set φ := (aeval (R := k) (Sum.elim (fun j : Fin (deodharCount st₁) => q₁ j)
    (Sum.elim s fun j : Fin (deodharCount st₂) => q₂ j))).toRingHom
  rw [genericTarget, Matrix.map_mul, Matrix.map_mul, deodharLower_map, spaceElem_map]
  rw [show ∀ M : Matrix (Fin n) (Fin n) _, M.adjugate.map φ = (M.map φ).adjugate from
    fun M => RingHom.map_adjugate φ M, deodharLower_map]
  congr 2
  · exact deodharLower_congr _ _ _ fun j hj => by simp [genericFirst, hj, φ]
  · congr 1
    funext f
    simp [φ]
  · exact deodharLower_congr _ _ _ fun j hj => by simp [hj, φ]

/-- **The incidence equation (2.10)**: for representatives `F = L₁ P_z c₁` and `G = L₂ P_z c₂` of a
solution of `F• = g G•`, with `L₁`, `L₂` lower unitriangular and `g` lower triangular, the matrix
`S = L₁⁻¹ g L₂` lies in `𝒮` and `g = L₁ S L₂⁻¹`. -/
theorem exists_spaceElem_of_solution {K : Type*} [Field K] {z : Equiv.Perm (Fin n)}
    {T L₁ L₂ c₁ c₂ b : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0)
    (hL₁ : IsLowerUni L₁) (hL₂ : IsLowerUni L₂) (hc₁ : InUpperBorel c₁)
    (hc₂ : InUpperBorel c₂) (hb : InUpperBorel b)
    (h : L₁ * permBlock z * c₁ = T * (L₂ * permBlock z * c₂) * b) :
    ∃ s : AllowedPos z → K, T = L₁ * spaceElem s * adjugate L₂ := by
  obtain ⟨Y, hY, hYL⟩ := hL₁.exists_lower_inv
  have hLY : L₁ * Y = 1 := mul_eq_one_comm.1 hYL
  obtain ⟨e, he, -, hce⟩ := (hc₂.mul hb).exists_inv
  have hadj : L₂ * adjugate L₂ = 1 := by
    rw [Matrix.mul_adjugate, hL₂.det_eq_one, one_smul]
  set S := Y * T * L₂
  have hSP : S * permBlock z = permBlock z * (c₁ * e) := by
    calc S * permBlock z = Y * (T * (L₂ * permBlock z * c₂) * b) * e := by
          simp only [S, Matrix.mul_assoc, hce, Matrix.mul_one]
      _ = permBlock z * (c₁ * e) := by
          rw [← h]; simp only [← Matrix.mul_assoc, hYL, Matrix.one_mul]
  have hSl : ∀ r c, r < c → S r c = 0 := lower_mul (lower_mul hY hT) hL₂.1
  have hSu : ∀ i j, j < i → S (z i) (z j) = 0 := by
    intro i j hji
    have := congrFun (congrFun hSP (z i)) j
    rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_apply_apply] at this
    rw [this]
    exact (hc₁.mul he).1 i j hji
  refine ⟨fun f => S f.1.row f.1.col, ?_⟩
  rw [← eq_spaceElem hSl hSu]
  simp only [S, ← Matrix.mul_assoc, hLY, Matrix.one_mul]
  rw [Matrix.mul_assoc, hadj, Matrix.mul_one]

/-- **At a general target every solution lies in both charts** (Proposition 2.28): if the lower
entries of a lower triangular `g` are algebraically independent over a field `k`, every
solution `(F•, G•)` of (2.7) is `(X(x) P_z E•, Y(y) P_z E•)` at nonzero parameters. -/
theorem pairSolution_mem_charts {k K : Type} [Field k] [Field K] [Algebra k K]
    {a a' z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    {F G : Matrix (Fin n) (Fin n) K} (hs : IsPairSolution a a' z T F G) :
    ∃ x y : ℕ → K, (∀ j, x j ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
      SameFlagPair (chartMatrix a z x, chartMatrix a' z y) (F, G) := by
  obtain ⟨hF, hG, b, hb, hFG⟩ := hs
  obtain ⟨st₁, q₁, c₁, hc₁, hv₁, hF1, hcnt₁, hch₁⟩ := richardson_deodhar hz hF
  obtain ⟨st₂, q₂, c₂, hc₂, hv₂, hG1, hcnt₂, hch₂⟩ := richardson_deodhar hz' hG
  by_cases h0 : st₁.count .down = 0 ∧ st₂.count .down = 0
  · obtain ⟨x, hx, hFx⟩ := hch₁ h0.1
    obtain ⟨y, hy, hGy⟩ := hch₂ h0.2
    exact ⟨x, y, hx, hy, ⟨c₁, hc₁, hFx⟩, ⟨c₂, hc₂, hGy⟩⟩
  exfalso
  have hL₁ := isLowerUni_deodharLower hv₁ q₁
  have hL₂ := isLowerUni_deodharLower hv₂ q₂
  obtain ⟨s, hTs⟩ := exists_spaceElem_of_solution hT hL₁ hL₂ hc₁ hc₂ hb
    (by rw [← hF1, ← hG1]; exact hFG)
  have hmap := genericTarget_map (k := k) z (insertionWord a) (insertionWord a') st₁ st₂ q₁ q₂ s
  rw [← hTs] at hmap
  have hcard : Fintype.card (Fin (deodharCount st₁) ⊕ (AllowedPos z ⊕ Fin (deodharCount st₂))) <
      Fintype.card (LowerPos n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have : Fintype.card (LowerPos n) = numLower n := rfl
    unfold numParams at hdim
    omega
  apply not_algebraicIndependent_of_card_lt hcard (fun e => (genericTarget (k := k) z
    (insertionWord a) (insertionWord a') st₁ st₂) e.row e.col)
    (Sum.elim (fun j => q₁ j) (Sum.elim s fun j => q₂ j))
  convert hind using 2 with e
  rw [← hmap]
  rfl

end Counting
