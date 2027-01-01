module

public import SchubertCounting.Paper.CountingOmissionTensor
public import SchubertCounting.Paper.CountingMarshRietschBijection

/-! # The three decompositions from the Marsh–Rietsch charts

In the proof of Theorem 4.5, Lemma 4.41 is applied to `X_F`, `X_G`, `X_H` along the reduced
words fixed in Section 4.4. By Lemma 4.38 each of these flags is a Marsh–Rietsch product
`G_ℓ E•` for a distinguished subexpression, so its representative is a Deodhar product along
the word times an invertible upper triangular matrix, with the parameters of the chart at the
omitted positions. This gives (4.45) for the flags of the given open Richardson varieties.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch
open scoped TensorProduct

section Chart

variable {n : ℕ} {D : Type*} [DivisionRing D]

local notation "cs" => permutationCoxeterSystem n

/-- `steps` and `q` are the steps and the parameters of a Marsh–Rietsch chart of the flag
`X E•` along `word` (Lemma 4.38): a distinguished subexpression for `γ` with parameters in `Dˣ`
at the omissions and in `D` at the descents, whose product `G_ℓ` represents `X E•`. -/
def IsMarshRietschChart (word : List (Fin (n - 1))) (γ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) D) (steps : List DeodharStep) (q : ℕ → D) : Prop :=
  ∃ (e : Subexpression word) (_ : IsDistinguished cs e) (_ : e.prefixProd cs word.length = γ)
    (qq : subexprOmissions e → Dˣ) (cc : subexprDescents e → D),
    steps = subexprSteps e ∧ q = compressParams (subexprSteps e) (marshRietschParams e qq cc) ∧
      SameFlag (marshRietschPrefix e qq cc word.length) X

/-- By Lemma 4.38, a representative of a flag of `R°_{γ,τ}` is the Deodhar product of a
Marsh–Rietsch chart along the word times an invertible upper triangular matrix. -/
theorem exists_marshRietschChart {word : List (Fin (n - 1))} {γ : Equiv.Perm (Fin n)}
    {X : Matrix (Fin n) (Fin n) D} (hX : InRichardson (wordPerm word) γ X) :
    ∃ (steps : List DeodharStep) (q : ℕ → D) (C : Matrix (Fin n) (Fin n) D),
      IsMarshRietschChart word γ X steps q ∧ steps.length = word.length ∧
      DeodharValid 1 word steps ∧ DeodharStayNonzero steps q ∧ InUpperBorel C ∧
      X = deodharProd word steps q * C := by
  obtain ⟨e, hd, hγ, qq, cc, hS⟩ := exists_marshRietsch_of_inRichardson hX
  obtain ⟨B, hB, hXB⟩ := hS
  refine ⟨subexprSteps e, compressParams (subexprSteps e) (marshRietschParams e qq cc), B,
    ⟨e, hd, hγ, qq, cc, rfl, rfl, ⟨B, hB, hXB⟩⟩, length_subexprSteps e,
    (isDistinguished_iff_deodharValid e).mp hd, marshRietsch_stayNonzero e qq cc, hB, ?_⟩
  rw [hXB, marshRietschPrefix_length]

end Chart

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "Pm" => permMatrixUnit D (m + 1)
local notation "Id₁" => (1 : Equiv.Perm (Fin (m + 1)))

/-- The chart of Lemma 4.38 for an invertible representative, with an invertible upper
triangular factor. -/
theorem exists_marshRietschChart_unit {word : List (Fin m)} {γ : Equiv.Perm (Fin (m + 1))}
    {X : U} (hX : InRichardson (wordPerm (n := m + 1) word) γ X.val) :
    ∃ (steps : List DeodharStep) (q : ℕ → D) (C : U),
      IsMarshRietschChart (n := m + 1) word γ X.val steps q ∧ steps.length = word.length ∧
      DeodharValid Id₁ word steps ∧ DeodharStayNonzero steps q ∧ InUpperBorel C.val ∧
      X.val = deodharProd (n := m + 1) word steps q * C.val := by
  obtain ⟨steps, q, C, hc, hl, hv, hs, hC, hX⟩ := exists_marshRietschChart hX
  obtain ⟨C', -, h1, h2⟩ := hC.exists_inv
  exact ⟨steps, q, ⟨C, C', h2, h1⟩, hc, hl, hv, hs, hC, hX⟩

/-- **(4.45)** for the flags of the given open Richardson varieties. Let `g = U P_{w₀} Λ V` as
in (4.3), `X_G = A P_τ` with `A` upper unitriangular, `X_F = g X_G` and `X_H = U⁻¹ X_F`, and
suppose `X_F E•`, `X_G E•`, `X_H E•` lie in `R°_{γ_F,τ_F}`, `R°_{γ_G,τ_G}`, `R°_{γ_H,τ_H}` for
reduced words of `τ_F`, `τ_G`, `τ_H`. With the steps and parameters of their Marsh–Rietsch
charts (Lemma 4.38), `δ = d_id(g)` and `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i`,
`Θ = -∑_{J_F°} ν(q_{F,j}) ⊗ η_{F,j} + ∑_{J_G°} ν(q_{G,j}) ⊗ η_{G,j}
  + ∑_{J_H°} ν(q_{H,j}) ⊗ η_{H,j} + ∑ δ_i ⊗ d_id(X_F)_i`. -/
theorem three_flag_decompositions_of_charts (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g Uu Λ Vv A : U} (hg : ∀ i j, i < j → g.val i j = 0) (hU : IsUpperUni Uu.val)
    (hΛ : IsDiagUnit Λ.val) (hV : IsUpperUni Vv.val)
    (hfac : g = Uu * Pm Fin.revPerm * Λ * Vv) (hA : IsUpperUni A.val)
    (τ : Equiv.Perm (Fin (m + 1))) {wF wG wH : List (Fin m)}
    (hrF : (permutationCoxeterSystem (m + 1)).IsReduced wF)
    (hrG : (permutationCoxeterSystem (m + 1)).IsReduced wG)
    (hrH : (permutationCoxeterSystem (m + 1)).IsReduced wH)
    {γF γG γH : Equiv.Perm (Fin (m + 1))}
    (hRF : InRichardson (wordPerm (n := m + 1) wF) γF (g * (A * Pm τ)).val)
    (hRG : InRichardson (wordPerm (n := m + 1) wG) γG (A * Pm τ).val)
    (hRH : InRichardson (wordPerm (n := m + 1) wH) γH (Uu⁻¹ * (g * (A * Pm τ))).val) :
    ∃ (sF sG sH : List DeodharStep) (qF qG qH : ℕ → D),
      IsMarshRietschChart (n := m + 1) wF γF (g * (A * Pm τ)).val sF qF ∧
      IsMarshRietschChart (n := m + 1) wG γG (A * Pm τ).val sG qG ∧
      IsMarshRietschChart (n := m + 1) wH γH (Uu⁻¹ * (g * (A * Pm τ))).val sH qH ∧
      let δ := divisionRingOrderedPivotValues ν ψ g 1
      divisionRingExchangeTensor ν ψ g + pivotPairing δ δ =
        -omissionTensorSum ν ψ wF sF qF (g * (A * Pm τ)) +
          omissionTensorSum ν ψ wG sG qG (A * Pm τ) +
          omissionTensorSum ν ψ wH sH qH (Uu⁻¹ * (g * (A * Pm τ))) +
          pivotPairing δ (divisionRingOrderedPivotValues ν ψ (g * (A * Pm τ)) 1) := by
  obtain ⟨sF, qF, CF, hcF, hlF, hvF, hsF, hCF, hF⟩ := exists_marshRietschChart_unit hRF
  obtain ⟨sG, qG, CG, hcG, hlG, hvG, hsG, hCG, hG⟩ := exists_marshRietschChart_unit hRG
  obtain ⟨sH, qH, CH, hcH, hlH, hvH, hsH, hCH, hH⟩ := exists_marshRietschChart_unit hRH
  exact ⟨sF, sG, sH, qF, qG, qH, hcF, hcG, hcH,
    three_flag_decompositions ν ψ hg hU hΛ hV hfac hA τ hrF hrG hrH hlF hlG hlH hvF hvG hvH
      hsF hsG hsH hCF hCG hCH hF hG hH⟩

end Counting
