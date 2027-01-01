module

public import SchubertCounting.Paper.CountingColumnExchangeForms
public import SchubertCounting.Paper.CountingTriangleLatticeTheorems
public import SchubertCounting.Paper.CountingTriangleLatticeDivisionColumnChange

/-! # The three-matrix identity

For a lower triangular `g = U P_{w₀} Λ V` as in (4.3) and a representative `X_G = A P_τ`
obtained by permuting the columns of an upper unitriangular matrix, put `X_F = g X_G` and
`X_H = U⁻¹ X_F`. This file proves Lemma 4.34: the four pivot identities (4.35) and the
identity (4.36)
`Θ = Θ_ex(X_F) - Θ_ex(X_G) - Θ_ex(X_H) + ∑ δ_i ⊗ d_id(X_F)_i`, where
`Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i` and `δ = d_id(g)`, over a valued division ring. The proof
follows the text: the right side of (4.36) is invariant under simultaneous adjacent column
exchanges, which reduces it to the triple `(g, I, P_{w₀} Λ)`.
-/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)

/-- A matrix `P_σ B` with `B` invertible upper triangular has the same pivot valuations in
every row order: the pivot of row `i` is the entry of `B` in row and column `σ⁻¹(i)`. -/
theorem pivotValues_perm_mul_upper (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {B : U} (hB : InUpperBorel B.val) (σ π : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ (Pm σ * B) π =
      fun i => ψ (val0 ν (B.val (σ.symm i) (σ.symm i))) := by
  let F : LowerBruhatForm ((Pm π)⁻¹ * (Pm σ * B)) :=
    ⟨1, π⁻¹ * σ, B, isLowerUni_one, hB, by rw [map_mul, map_inv, one_mul, mul_assoc]⟩
  rw [divisionRingOrderedPivotValues_eq ν ψ _ π F]
  funext i
  simp only [Function.comp_apply, LowerBruhatForm.pivotValues, F, Equiv.Perm.mul_def,
    Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The reversing permutation matrix is its own inverse. -/
theorem permMatrixUnit_revPerm_inv :
    (Pm Fin.revPerm)⁻¹ = Pm Fin.revPerm := by
  rw [← map_inv, inv_eq_of_mul_eq_one_right revPerm_mul_revPerm]

/-- **(4.35).** For `g = U P_{w₀} Λ V` lower triangular and `X_G = A P_τ` with `A` upper
unitriangular, put `X_F = g X_G` and `X_H = U⁻¹ X_F`. Then `d_{w₀}(X_G) = 0`,
`d_{w₀}(X_F) = d_{w₀}(X_H)`, `d_id(X_H) = d_{w₀}(g)` and `d_id(X_F) = δ + d_id(X_G)`. -/
theorem three_matrix_shared_orders (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv A : U} (hg : ∀ i j, i < j → g.val i j = 0) (hU : IsUpperUni Uu.val)
    (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (hA : IsUpperUni A.val)
    (τ : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ (A * Pm τ) Fin.revPerm = 0 ∧
      divisionRingOrderedPivotValues ν ψ (g * (A * Pm τ)) Fin.revPerm =
        divisionRingOrderedPivotValues ν ψ (Uu⁻¹ * (g * (A * Pm τ))) Fin.revPerm ∧
      divisionRingOrderedPivotValues ν ψ (Uu⁻¹ * (g * (A * Pm τ))) 1 =
        divisionRingOrderedPivotValues ν ψ g Fin.revPerm ∧
      divisionRingOrderedPivotValues ν ψ (g * (A * Pm τ)) 1 =
        divisionRingOrderedPivotValues ν ψ g 1 +
          divisionRingOrderedPivotValues ν ψ (A * Pm τ) 1 := by
  set XG := A * Pm τ with hXG
  have hG : divisionRingOrderedPivotValues ν ψ XG Fin.revPerm = 0 := by
    rw [hXG, divisionRingPivotValues_rev_mul_upper ν ψ hA.1,
      divisionRingOrderedPivotValues_upperUni ν ψ hA, divisionRingOrderedPivotValues_perm,
      add_zero]
  have hZ : InUpperBorel (Λ * Vv).val := hΛ.inUpperBorel.mul hV.inUpperBorel
  have hH : Uu⁻¹ * (g * XG) = Pm Fin.revPerm * (Λ * Vv * XG) := by
    rw [hfac]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hgZ : g = Uu * (Pm Fin.revPerm * (Λ * Vv)) := by
    rw [hfac]
    simp only [mul_assoc]
  refine ⟨hG, ?_, ?_, divisionRingOrderedPivotValues_mul_lower ν ψ hg⟩
  · conv_lhs => rw [← mul_inv_cancel_left Uu (g * XG)]
    rw [divisionRingPivotValues_rev_mul_upper ν ψ hU.1,
      divisionRingOrderedPivotValues_upperUni ν ψ hU, zero_add]
  · rw [hH, ← permMatrixUnit_revPerm_inv, divisionRingOrderedPivotValues_perm_left, mul_one,
      divisionRingPivotValues_rev_mul_upper ν ψ hZ.1, hG, add_zero,
      divisionRingOrderedPivotValues_upper ν ψ hZ, hgZ,
      divisionRingPivotValues_rev_mul_upper ν ψ hU.1,
      divisionRingOrderedPivotValues_upperUni ν ψ hU, zero_add,
      pivotValues_perm_mul_upper ν ψ hZ]
    funext i
    simp only [Function.comp_apply, Fin.revPerm_symm]

variable [Module ℚ V]

/-- The edge contribution `θ(a, a)` of a constant edge vanishes. -/
theorem pivotStepCost_self {ι : Type*} [Fintype ι] (a : ι → V) : pivotStepCost a a = 0 := by
  rw [pivotStepCost, sub_self, pivotPairing_zero_right, smul_zero]

/-- Right multiplication by an upper unitriangular matrix preserves the exchange tensor. -/
theorem divisionRingExchangeTensor_mul_upperUni (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {X N : U} (hN : IsUpperUni N.val) :
    divisionRingExchangeTensor ν ψ (X * N) = divisionRingExchangeTensor ν ψ X := by
  have h (π : Equiv.Perm (Fin (m + 1))) :
      divisionRingOrderedPivotValues ν ψ (X * N) π = divisionRingOrderedPivotValues ν ψ X π :=
    divisionRingPivotValues_mul_upperUni ν ψ π hN
  simp only [divisionRingExchangeTensor, divisionRingExchangeTensorAlong, h]

/-- If the pivot valuations do not depend on the row order, the exchange tensor vanishes. -/
theorem exchangeTensor_eq_zero_of_const (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {X : U} {c : Fin (m + 1) → V}
    (h : ∀ π, divisionRingOrderedPivotValues ν ψ X π = c) :
    divisionRingExchangeTensor ν ψ X = 0 := by
  simp only [divisionRingExchangeTensor, divisionRingExchangeTensorAlong, h, pivotStepCost_self,
    Finset.sum_const_zero]

/-- The right side of (4.36) as a function of the representative `X_G`. -/
private noncomputable def threeMatrixSide (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (g Uu Y : U) : V ⊗[ℚ] V :=
  divisionRingExchangeTensor ν ψ (g * Y) - divisionRingExchangeTensor ν ψ Y -
    divisionRingExchangeTensor ν ψ (Uu⁻¹ * (g * Y)) +
    pivotPairing (divisionRingOrderedPivotValues ν ψ g 1)
      (divisionRingOrderedPivotValues ν ψ (g * Y) 1)

/-- Exchanging the same two adjacent columns of `X_F, X_G, X_H` leaves the right side of
(4.36) unchanged, as soon as (4.35) holds before and after the exchange. -/
private theorem threeMatrixSide_swap (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Y : U} (j : Fin m) {c : Fin (m + 1) → V}
    (hG : divisionRingOrderedPivotValues ν ψ Y Fin.revPerm = 0)
    (hFH : divisionRingOrderedPivotValues ν ψ (g * Y) Fin.revPerm =
      divisionRingOrderedPivotValues ν ψ (Uu⁻¹ * (g * Y)) Fin.revPerm)
    (hH : divisionRingOrderedPivotValues ν ψ (Uu⁻¹ * (g * Y)) 1 = c)
    (hF : divisionRingOrderedPivotValues ν ψ (g * Y) 1 =
      divisionRingOrderedPivotValues ν ψ g 1 + divisionRingOrderedPivotValues ν ψ Y 1)
    (hG' : divisionRingOrderedPivotValues ν ψ (Y * Pm (adjSwap (n := m + 1) j)) Fin.revPerm = 0)
    (hFH' : divisionRingOrderedPivotValues ν ψ (g * (Y * Pm (adjSwap (n := m + 1) j)))
        Fin.revPerm =
      divisionRingOrderedPivotValues ν ψ (Uu⁻¹ * (g * (Y * Pm (adjSwap (n := m + 1) j))))
        Fin.revPerm)
    (hH' : divisionRingOrderedPivotValues ν ψ
      (Uu⁻¹ * (g * (Y * Pm (adjSwap (n := m + 1) j)))) 1 = c)
    (hF' : divisionRingOrderedPivotValues ν ψ (g * (Y * Pm (adjSwap (n := m + 1) j))) 1 =
      divisionRingOrderedPivotValues ν ψ g 1 +
        divisionRingOrderedPivotValues ν ψ (Y * Pm (adjSwap (n := m + 1) j)) 1) :
    threeMatrixSide ν ψ g Uu (Y * Pm (adjSwap (n := m + 1) j)) = threeMatrixSide ν ψ g Uu Y := by
  set P := Pm (adjSwap (n := m + 1) j)
  have e1 : g * (Y * P) = g * Y * P := (mul_assoc _ _ _).symm
  have e2 : Uu⁻¹ * (g * Y * P) = Uu⁻¹ * (g * Y) * P := (mul_assoc _ _ _).symm
  rw [e1] at hFH' hH' hF'
  rw [e2] at hFH' hH'
  unfold threeMatrixSide
  rw [e1, e2]
  have cF := divisionRing_matrix_column_change ν ψ (g * Y) j
  have cG := divisionRing_matrix_column_change ν ψ Y j
  have cH := divisionRing_matrix_column_change ν ψ (Uu⁻¹ * (g * Y)) j
  dsimp only at cF cG cH
  rw [sub_eq_iff_eq_add] at cF cG cH
  rw [cF, cG, cH, hFH, hFH', hF, hF', hG, hG', hH, hH', pivotStepCost_translate]
  simp only [pivotStepCost_self, pivotPairing_add_right, pivotPairing_sub_right]
  abel

/-- The right side of (4.36) at `X_G = A P_τ` equals its value at `X_G = A`. -/
private theorem threeMatrixSide_perm (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv A : U} (hg : ∀ i j, i < j → g.val i j = 0) (hU : IsUpperUni Uu.val)
    (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (hA : IsUpperUni A.val)
    (word : List (Fin m)) :
    threeMatrixSide ν ψ g Uu (A * Pm (wordPerm (n := m + 1) word)) =
      threeMatrixSide ν ψ g Uu A := by
  induction word using List.reverseRecOn with
  | nil =>
    change threeMatrixSide ν ψ g Uu (A * Pm (wordPerm (n := m + 1) [])) = _
    simp [wordPerm]
  | append_singleton word j ih =>
    have hw : A * Pm (wordPerm (n := m + 1) (word ++ [j])) =
        A * Pm (wordPerm (n := m + 1) word) * Pm (adjSwap (n := m + 1) j) := by
      rw [wordPerm_append, wordPerm_singleton, map_mul, mul_assoc]
    obtain ⟨h1, h2, h3, h4⟩ :=
      three_matrix_shared_orders ν ψ hg hU hΛ hV hfac hA (wordPerm (n := m + 1) word)
    obtain ⟨h1', h2', h3', h4'⟩ := three_matrix_shared_orders ν ψ hg hU hΛ hV hfac hA
      (wordPerm (n := m + 1) word * adjSwap (n := m + 1) j)
    have hw' : A * Pm (wordPerm (n := m + 1) word * adjSwap (n := m + 1) j) =
        A * Pm (wordPerm (n := m + 1) word) * Pm (adjSwap (n := m + 1) j) := by
      rw [map_mul, mul_assoc]
    rw [hw'] at h1' h2' h3' h4'
    rw [hw, threeMatrixSide_swap ν ψ j h1 h2 h3 h4 h1' h2' h3' h4', ih]

/-- **(4.36).** With `δ = d_id(g)` and `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i`, we have
`Θ = Θ_ex(X_F) - Θ_ex(X_G) - Θ_ex(X_H) + ∑ δ_i ⊗ d_id(X_F)_i` for `X_G = A P_τ`,
`X_F = g X_G` and `X_H = U⁻¹ X_F`. -/
theorem three_matrix_triangle (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv A : U} (hg : ∀ i j, i < j → g.val i j = 0) (hU : IsUpperUni Uu.val)
    (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (hA : IsUpperUni A.val)
    (τ : Equiv.Perm (Fin (m + 1))) :
    let δ := divisionRingOrderedPivotValues ν ψ g 1
    divisionRingExchangeTensor ν ψ g + pivotPairing δ δ =
      divisionRingExchangeTensor ν ψ (g * (A * Pm τ)) -
        divisionRingExchangeTensor ν ψ (A * Pm τ) -
        divisionRingExchangeTensor ν ψ (Uu⁻¹ * (g * (A * Pm τ))) +
        pivotPairing δ (divisionRingOrderedPivotValues ν ψ (g * (A * Pm τ)) 1) := by
  intro δ
  have hτ := threeMatrixSide_perm ν ψ hg hU hΛ hV hfac hA (insertionWord τ)
  rw [wordPerm_insertionWord] at hτ
  change _ = threeMatrixSide ν ψ g Uu (A * Pm τ)
  rw [hτ]
  have hVA : IsUpperUni (Vv * A).val := hV.mul hA
  have hH : Uu⁻¹ * (g * A) = Pm Fin.revPerm * Λ * (Vv * A) := by
    rw [hfac]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hΛu := hΛ.inUpperBorel
  unfold threeMatrixSide
  rw [hH, divisionRingExchangeTensor_mul_upperUni ν ψ hVA,
    divisionRingExchangeTensor_mul_upperUni ν ψ hA,
    exchangeTensor_eq_zero_of_const ν ψ
      (fun π => divisionRingOrderedPivotValues_upperUni ν ψ hA π),
    exchangeTensor_eq_zero_of_const ν ψ
      (fun π => pivotValues_perm_mul_upper ν ψ hΛu Fin.revPerm π),
    divisionRingPivotValues_mul_upperUni ν ψ 1 hA, sub_zero, sub_zero]

/-- **Lemma 4.34.** Let `g ∈ B⁻` be Monge-generic. Then `g = U P_{w₀} Λ V` as in (4.3), and
for every `X_G = A P_τ` with `A` upper unitriangular, `X_F = g X_G` and `X_H = U⁻¹ X_F`
satisfy the pivot identities (4.35) and the tensor identity (4.36). The factorization is
unique by `thirdFlag_factor_unique`. -/
theorem monge_three_matrix (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) {g : U}
    (hgl : ∀ i j, i < j → g.val i j = 0) (hgz : ∀ i j, j ≤ i → g.val i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g.val e.row e.col)))) :
    ∃ Uu Λ Vv : U, IsUpperUni Uu.val ∧ IsDiagUnit Λ.val ∧ IsUpperUni Vv.val ∧
      g = Uu * Pm Fin.revPerm * Λ * Vv ∧
      ∀ (A : U) (τ : Equiv.Perm (Fin (m + 1))), IsUpperUni A.val →
        let XG := A * Pm τ
        let XF := g * XG
        let XH := Uu⁻¹ * XF
        let δ := divisionRingOrderedPivotValues ν ψ g 1
        (divisionRingOrderedPivotValues ν ψ XG Fin.revPerm = 0 ∧
          divisionRingOrderedPivotValues ν ψ XF Fin.revPerm =
            divisionRingOrderedPivotValues ν ψ XH Fin.revPerm ∧
          divisionRingOrderedPivotValues ν ψ XH 1 =
            divisionRingOrderedPivotValues ν ψ g Fin.revPerm ∧
          divisionRingOrderedPivotValues ν ψ XF 1 = δ + divisionRingOrderedPivotValues ν ψ XG 1) ∧
        divisionRingExchangeTensor ν ψ g + pivotPairing δ δ =
          divisionRingExchangeTensor ν ψ XF - divisionRingExchangeTensor ν ψ XG -
            divisionRingExchangeTensor ν ψ XH +
            pivotPairing δ (divisionRingOrderedPivotValues ν ψ XF 1) := by
  obtain ⟨U₀, Λ₀, V₀, hU, hΛ, hV, he⟩ :=
    opposite_exists_thirdFlag_factor g.val (monge_upperOrbit_rev ν ψ hgl hgz hm hi)
  let unitOf (b : Matrix (Fin (m + 1)) (Fin (m + 1)) D) (hb : InUpperBorel b) : U :=
    ⟨b, hb.exists_inv.choose, hb.exists_inv.choose_spec.2.2, hb.exists_inv.choose_spec.2.1⟩
  let Uu := unitOf U₀ hU.inUpperBorel
  let Λ := unitOf Λ₀ hΛ.inUpperBorel
  let Vv := unitOf V₀ hV.inUpperBorel
  have hfac : g = Uu * Pm Fin.revPerm * Λ * Vv := Units.ext he
  refine ⟨Uu, Λ, Vv, hU, hΛ, hV, hfac, fun A τ hA => ?_⟩
  exact ⟨three_matrix_shared_orders ν ψ hgl hU hΛ hV hfac hA τ,
    three_matrix_triangle ν ψ hgl hU hΛ hV hfac hA τ⟩

end Counting
