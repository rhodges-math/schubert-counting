module

public import SchubertCounting.Paper.CountingOmissionTrace
public import SchubertCounting.Paper.CountingTriangleLatticeChart

/-! # The exchange tensor of a flag from its omitted positions

This file proves Lemma 4.41 over a valued division ring. For a reduced word and a flag
`X E = G_ℓ E` with distinguished subexpression `γ` and parameters `q_j` at the omitted
positions, the reflections `R_{ν(q_j)}` at the positions `γ_{(j-1)}(i_j), γ_{(j-1)}(i_j + 1)`
take `d_{w₀}(X)` to `d_id(X)`, the exchange tensor is
`Θ_ex(X) = -∑ ν(q_j) ⊗ η_j` (4.42), and the reflections applied in reverse order from
`d_id(X)` return to `d_{w₀}(X)` with second increments `-η_j`. It also proves the step
identities (4.43) and (4.44).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)
local notation "Id₁" => (1 : Equiv.Perm (Fin (m + 1)))

omit [Module ℚ V] in
/-- Permuting the columns of an invertible upper triangular matrix fixes its reverse-order
pivot valuations. -/
theorem pivotValues_upper_perm_rev (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) {A : U} (hA : InUpperBorel A.val) (σ : Equiv.Perm (Fin (m + 1))) :
    divisionRingOrderedPivotValues ν ψ (A * Pm σ) Fin.revPerm =
      divisionRingOrderedPivotValues ν ψ A Fin.revPerm := by
  rw [divisionRingPivotValues_rev_mul_upper ν ψ hA.1,
    divisionRingOrderedPivotValues_perm, add_zero]

/-- **(4.43).** For `X_{j-1} = A P_σ` with `A` invertible upper triangular and
`X_j = X_{j-1} P_{s_i}`, the change of the exchange tensor is
`θ(d_{w₀}(X_{j-1}), d_{w₀}(X_j)) - θ(d_id(X_{j-1}), d_id(X_j)) = -θ(d_id(X_{j-1}), d_id(X_j))`. -/
theorem exchangeTensor_step_change (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    divisionRingExchangeTensor ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) -
        divisionRingExchangeTensor ν ψ (A * Pm σ) =
      pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm σ) Fin.revPerm)
          (divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i))
            Fin.revPerm) -
        pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm σ) 1)
          (divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) 1) ∧
    pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm σ) Fin.revPerm)
          (divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i))
            Fin.revPerm) -
        pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm σ) 1)
          (divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) 1) =
      -pivotStepCost (divisionRingOrderedPivotValues ν ψ (A * Pm σ) 1)
          (divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) 1) := by
  refine ⟨divisionRing_matrix_column_change ν ψ (A * Pm σ) i, ?_⟩
  have h' : A * Pm σ * Pm (adjSwap (n := m + 1) i) = A * Pm (σ * adjSwap (n := m + 1) i) := by
    rw [map_mul, mul_assoc]
  rw [h', pivotValues_upper_perm_rev ν ψ hA,
    pivotValues_upper_perm_rev ν ψ hA, pivotStepCost_self, zero_sub]

/-- **(4.44).** At an omitted position, with `F` the Bruhat normal form of `X_{j-1} = A P_σ`,
`ρ(i) < ρ(i + 1)` and `B_{i,i+1} ≠ 0`, the change of the exchange tensor is
`-ν(t₋) ⊗ η` with `t₋ = B_{i+1,i+1} B_{i,i+1}⁻¹` and `η = b₂ - a₂` the second increment of
the reflection `R_{ν(t₋)}` at `ρ(i), ρ(i + 1)`. -/
theorem exchangeTensor_omission_change (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m)
    (F : LowerBruhatForm (A * Pm σ))
    (hρ : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (hB : F.upper.val (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) ≠ 0) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let x := ψ (val0 ν (F.upper.val r r * (F.upper.val l r)⁻¹))
    divisionRingExchangeTensor ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) -
        divisionRingExchangeTensor ν ψ (A * Pm σ) =
      -(x ⊗ₜ[ℚ] reflectIncrement (F.perm l) (F.perm r) x
        (divisionRingOrderedPivotValues ν ψ (A * Pm σ) 1)) := by
  intro l r x
  obtain ⟨hpair, hfix, -⟩ := F.column_exchange_omission ν ψ i hρ hB
  have hne : F.perm l ≠ F.perm r := F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i)
  have hb : divisionRingOrderedPivotValues ν ψ (A * Pm σ * Pm (adjSwap (n := m + 1) i)) 1 =
      reflectAt (F.perm l) (F.perm r) x (divisionRingOrderedPivotValues ν ψ (A * Pm σ) 1) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    funext k
    by_cases hl : k = F.perm l
    · subst k
      rw [reflectAt_left x _ hne]
      exact h1
    by_cases hr : k = F.perm r
    · subst k
      rw [reflectAt_right]
      exact h2
    rw [reflectAt_other x _ hl hr]
    exact hfix k hl hr
  obtain ⟨h1, h2⟩ := exchangeTensor_step_change ν ψ hA σ i
  rw [h1, h2, hb, pivotStepCost_reflectAt hne]

/-- For an invertible upper triangular `A`, the exchange tensor of `A P_word` is the negative
sum of the identity-order edge contributions along the column exchanges. -/
theorem divisionRingExchangeTensor_upper_word (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {A : U} (hA : InUpperBorel A.val) (word : List (Fin m)) :
    divisionRingExchangeTensor ν ψ (A * Pm (wordPerm (n := m + 1) word)) =
      -divisionRingColumnCost ν ψ A word := by
  let C := fun i => A * Pm (wordPerm (n := m + 1) (word.take i))
  let f := fun i => divisionRingExchangeTensor ν ψ (C i)
  have h0 : f 0 = 0 := by
    change divisionRingExchangeTensor ν ψ (A * Pm (wordPerm (n := m + 1) (word.take 0))) = 0
    rw [List.take_zero, show wordPerm (n := m + 1) ([] : List (Fin m)) = 1 from rfl, map_one,
      mul_one]
    exact exchangeTensor_eq_zero_of_const ν ψ
      (fun π => divisionRingOrderedPivotValues_upper ν ψ hA π)
  have hEnd : C word.length = A * Pm (wordPerm (n := m + 1) word) := by
    change A * Pm (wordPerm (n := m + 1) (word.take word.length)) = _
    rw [List.take_length]
  have hstep (i) (hi : i < word.length) :
      C (i + 1) = C i * Pm (adjSwap (n := m + 1) word[i]) := by
    change A * Pm (wordPerm (n := m + 1) (word.take (i + 1))) =
      A * Pm (wordPerm (n := m + 1) (word.take i)) * Pm (adjSwap (n := m + 1) word[i])
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append, wordPerm_singleton, map_mul,
      mul_assoc]
  have hd (i) (hi : i < word.length) :
      f (i + 1) - f i = -pivotStepCost (divisionRingOrderedPivotValues ν ψ (C i) 1)
        (divisionRingOrderedPivotValues ν ψ (C (i + 1)) 1) := by
    obtain ⟨h1, h2⟩ := exchangeTensor_step_change ν ψ hA (wordPerm (n := m + 1) (word.take i))
      word[i]
    change divisionRingExchangeTensor ν ψ (C (i + 1)) - divisionRingExchangeTensor ν ψ (C i) = _
    rw [hstep i hi]
    exact h1.trans h2
  rw [← hEnd]
  change f word.length = _
  calc
    _ = f word.length - f 0 := by rw [h0, sub_zero]
    _ = ∑ i ∈ Finset.range word.length, (f (i + 1) - f i) :=
      (Finset.sum_range_sub f word.length).symm
    _ = _ := by
      rw [divisionRingColumnCost, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.mp hi)

/-- **Lemma 4.41.** Fix a reduced word, and let `X E = G_ℓ E` be the flag with distinguished
subexpression `steps` and parameters `q`, that is `X = (Deodhar product) C` with `C`
invertible upper triangular. Let `xs = (ν(q_j))_{j omitted}` and `R` be the reflections
`R_{ν(q_j)}` at the positions `γ_{(j-1)}(i_j), γ_{(j-1)}(i_j + 1)`, applied in increasing
order of the omitted positions starting from `d_{w₀}(X)`, with second increments `η`. Then
`R` takes `d_{w₀}(X)` to `d_id(X)`, (4.42) `Θ_ex(X) = -∑ ν(q_j) ⊗ η_j` holds, and the
reflections applied in reverse order take `d_id(X)` back to `d_{w₀}(X)` with second
increments `-η_j`. -/
theorem omission_tensor_of_reduced_word (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (word : List (Fin m)) (hred : (permutationCoxeterSystem (m + 1)).IsReduced word)
    {steps : List DeodharStep} {q : ℕ → D} (hlen : steps.length = word.length)
    (hvalid : DeodharValid Id₁ word steps) (hstay : DeodharStayNonzero steps q)
    {X C : U} (hC : InUpperBorel C.val)
    (hX : X.val = deodharProd (n := m + 1) word steps q * C.val) :
    let xs := chartOmissionValues ν ψ steps q
    let R := omissionReflections Id₁ word steps xs
    let η := reflectIncrements R (divisionRingOrderedPivotValues ν ψ X Fin.revPerm)
    reflectSeq R (divisionRingOrderedPivotValues ν ψ X Fin.revPerm) =
        divisionRingOrderedPivotValues ν ψ X 1 ∧
      divisionRingExchangeTensor ν ψ X = -(List.zipWith (fun u v => u ⊗ₜ[ℚ] v) xs η).sum ∧
      reflectSeq R.reverse (divisionRingOrderedPivotValues ν ψ X 1) =
        divisionRingOrderedPivotValues ν ψ X Fin.revPerm ∧
      reflectIncrements R.reverse (divisionRingOrderedPivotValues ν ψ X 1) =
        (η.map (fun v => -v)).reverse := by
  intro xs R η
  have hasc := leftAscents_of_isReduced hred
  have hUp : InUpperOrbit (wordPerm (n := m + 1) word) X.val := by
    rw [hX]
    exact (inUpperOrbit_deodharProd hlen hstay hasc).mul_upper hC
  obtain ⟨A, N, hA, hN, hx⟩ := upperOrbit_unitriangular_tail_division hUp
  let F₀ : LowerBruhatForm A := ⟨1, 1, A, isLowerUni_one, hA, by simp⟩
  obtain ⟨s, q', B, hlen', hvalid', hstay', hB, hprod, hpiv, hcost⟩ :=
    F₀.exists_columnReflections ν ψ word
  change s.length = word.length at hlen'
  change DeodharValid Id₁ word s at hvalid'
  change A.val * permBlock (wordPerm (n := m + 1) word) =
    deodharProd (n := m + 1) word s q' * B.val at hprod
  change _ = reflectSeq (omissionReflections Id₁ word s (chartOmissionValues ν ψ s q')) _ at hpiv
  change _ = (List.zipWith _ _ (reflectIncrements
    (omissionReflections Id₁ word s (chartOmissionValues ν ψ s q')) _)).sum at hcost
  let Dm := B * N * C⁻¹
  have hD : InUpperBorel Dm.val := (hB.mul hN.inUpperBorel).mul hC.unit_inv_mem
  have he : deodharProd (n := m + 1) word s q' * Dm.val =
      deodharProd (n := m + 1) word steps q := calc
    _ = (A * Pm (wordPerm (n := m + 1) word) * N).val * C.inv := by
      change deodharProd (n := m + 1) word s q' * (B.val * N.val * C.inv) =
        (A.val * permBlock (wordPerm (n := m + 1) word) * N.val) * C.inv
      rw [hprod]
      simp only [Matrix.mul_assoc]
    _ = X.val * C.inv := by rw [← hx]
    _ = _ := by rw [hX, Matrix.mul_assoc, C.val_inv, Matrix.mul_one]
  obtain ⟨heq, hq⟩ := deodharProd_path_unique (n := m + 1) word hasc 1 hlen' hlen hvalid'
    hvalid hstay'
    hstay hD he
  have hvals : chartOmissionValues ν ψ s q' = xs := by
    unfold xs chartOmissionValues
    congr 1
    rw [← heq]
    exact omissionCoeffs_congr_of_count s q' q hq
  rw [hvals, heq] at hpiv hcost
  have hXπ (π : Equiv.Perm (Fin (m + 1))) : divisionRingOrderedPivotValues ν ψ X π =
      divisionRingOrderedPivotValues ν ψ (A * Pm (wordPerm (n := m + 1) word)) π := by
    rw [hx, divisionRingPivotValues_mul_upperUni ν ψ π hN]
  have hstart : divisionRingOrderedPivotValues ν ψ X Fin.revPerm =
      divisionRingOrderedPivotValues ν ψ A 1 := by
    rw [hXπ, pivotValues_upper_perm_rev ν ψ hA,
      divisionRingOrderedPivotValues_upper ν ψ hA, divisionRingOrderedPivotValues_upper ν ψ hA]
  have hR : R = omissionReflections Id₁ word steps xs := rfl
  have hfirst : reflectSeq R (divisionRingOrderedPivotValues ν ψ X Fin.revPerm) =
      divisionRingOrderedPivotValues ν ψ X 1 := by
    rw [hstart, hXπ, hpiv]
  have hrev := reflectSeq_reverse R (omissionReflections_distinct Id₁ word steps xs)
    (divisionRingOrderedPivotValues ν ψ X Fin.revPerm)
  rw [hfirst] at hrev
  refine ⟨hfirst, ?_, hrev.1, hrev.2⟩
  rw [hx, divisionRingExchangeTensor_mul_upperUni ν ψ hN,
    divisionRingExchangeTensor_upper_word ν ψ hA, hcost]
  change _ = -(List.zipWith _ xs (reflectIncrements R _)).sum
  rw [hstart]

/-- The sum `∑_{j omitted} ν(q_j) ⊗ η_j` of (4.42), for the reflections of Lemma 4.41 read
from `d_{w₀}(X)`. -/
noncomputable def omissionTensorSum (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (word : List (Fin m)) (steps : List DeodharStep) (q : ℕ → D) (X : U) : V ⊗[ℚ] V :=
  let xs := chartOmissionValues ν ψ steps q
  (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) xs (reflectIncrements
    (omissionReflections Id₁ word steps xs) (divisionRingOrderedPivotValues ν ψ X Fin.revPerm))).sum

/-- **(4.45).** Let `g = U P_{w₀} Λ V` as in (4.3), `X_G = A P_τ` with `A` upper
unitriangular, `X_F = g X_G` and `X_H = U⁻¹ X_F`, and suppose each of the three matrices is a
Deodhar product along a reduced word times an invertible upper triangular matrix. With
`δ = d_id(g)` and `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i`,
`Θ = -∑_{J_F°} ν(q_{F,j}) ⊗ η_{F,j} + ∑_{J_G°} ν(q_{G,j}) ⊗ η_{G,j}
  + ∑_{J_H°} ν(q_{H,j}) ⊗ η_{H,j} + ∑ δ_i ⊗ d_id(X_F)_i`. -/
theorem three_flag_decompositions (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv A : U} (hg : ∀ i j, i < j → g.val i j = 0) (hU : IsUpperUni Uu.val)
    (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (hA : IsUpperUni A.val)
    (τ : Equiv.Perm (Fin (m + 1)))
    {wF wG wH : List (Fin m)} {sF sG sH : List DeodharStep} {qF qG qH : ℕ → D}
    {CF CG CH : U}
    (hrF : (permutationCoxeterSystem (m + 1)).IsReduced wF)
    (hrG : (permutationCoxeterSystem (m + 1)).IsReduced wG)
    (hrH : (permutationCoxeterSystem (m + 1)).IsReduced wH)
    (hlF : sF.length = wF.length) (hlG : sG.length = wG.length) (hlH : sH.length = wH.length)
    (hvF : DeodharValid Id₁ wF sF) (hvG : DeodharValid Id₁ wG sG)
    (hvH : DeodharValid Id₁ wH sH)
    (hsF : DeodharStayNonzero sF qF) (hsG : DeodharStayNonzero sG qG)
    (hsH : DeodharStayNonzero sH qH)
    (hCF : InUpperBorel CF.val) (hCG : InUpperBorel CG.val) (hCH : InUpperBorel CH.val)
    (hF : (g * (A * Pm τ)).val = deodharProd (n := m + 1) wF sF qF * CF.val)
    (hG : (A * Pm τ).val = deodharProd (n := m + 1) wG sG qG * CG.val)
    (hH : (Uu⁻¹ * (g * (A * Pm τ))).val = deodharProd (n := m + 1) wH sH qH * CH.val) :
    let δ := divisionRingOrderedPivotValues ν ψ g 1
    divisionRingExchangeTensor ν ψ g + pivotPairing δ δ =
      -omissionTensorSum ν ψ wF sF qF (g * (A * Pm τ)) +
        omissionTensorSum ν ψ wG sG qG (A * Pm τ) +
        omissionTensorSum ν ψ wH sH qH (Uu⁻¹ * (g * (A * Pm τ))) +
        pivotPairing δ (divisionRingOrderedPivotValues ν ψ (g * (A * Pm τ)) 1) := by
  intro δ
  rw [three_matrix_triangle ν ψ hg hU hΛ hV hfac hA τ,
    (omission_tensor_of_reduced_word ν ψ wF hrF hlF hvF hsF hCF hF).2.1,
    (omission_tensor_of_reduced_word ν ψ wG hrG hlG hvG hsG hCG hG).2.1,
    (omission_tensor_of_reduced_word ν ψ wH hrH hlH hvH hsH hCH hH).2.1]
  simp only [omissionTensorSum, sub_neg_eq_add]
  rfl

end Counting
