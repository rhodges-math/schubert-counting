module

public import SchubertCounting.Paper.CountingMarshRietschExamples

/-! # The intermediate flags of Example 2.21

For `F• = A P_{w_0} E•` in `S_3`, read along `s_1 s_2 s_1`, the intermediate flags are
`(E_1 ⊂ E_2) → (E_2 ∩ F_2 ⊂ E_2) → (E_2 ∩ F_2 ⊂ F_2) → (F_1 ⊂ F_2)`. For `F• ∈ R°_{1,w_0}`
the line `E_2 ∩ F_2` is `D e_2` on the component of `s_1 1 s_1` and `D(e_1 + t e_2)` with
`t ≠ 0` on the component of `1 1 1`. Indices are counted from `0`, so `e_1, e_2` are the
columns `0, 1` of the identity.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {D : Type*} [DivisionRing D]

local notation "cs3" => permutationCoxeterSystem 3

private theorem coord_eq_zero {X Xi : Matrix (Fin 3) (Fin 3) D} (hX : Xi * X = 1) {k : ℕ}
    {v : Fin 3 → D} (hv : v ∈ flagSubspace X k) {a : Fin 3} (ha : k ≤ a.val) :
    ∑ b, Xi a b * v b = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨d, hd, rfl⟩ := hv
    have hda : a ≠ d := fun h => by rw [h] at ha; omega
    have := congrFun (congrFun hX a) d
    rwa [Matrix.mul_apply, Matrix.one_apply_ne hda] at this
  | zero => simp
  | add v w _ _ hv hw => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero]
  | smul m v _ hv =>
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ← mul_assoc, ← Finset.sum_mul, hv,
      zero_mul]

private theorem prefix_perm_one : wordPerm (exWordS3.take 1) = adjSwap 0 := by
  simp [exWordS3, wordPerm]

private theorem prefix_perm_two : wordPerm (exWordS3.take 2) = adjSwap 0 * adjSwap 1 := by
  simp [exWordS3, wordPerm]

private theorem flagSubspace_first (X : Matrix (Fin 3) (Fin 3) D) :
    flagSubspace X 1 = Submodule.span Dᵐᵒᵖ {fun a => X a 0} := by
  rw [flagSubspace]
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain rfl : c = 0 := Fin.ext (by omega)
    rfl
  · rintro rfl
    exact ⟨0, by decide, rfl⟩

private theorem flagSubspace_two (X : Matrix (Fin 3) (Fin 3) D) :
    flagSubspace X 2 = Submodule.span Dᵐᵒᵖ {fun a => X a 0, fun a => X a 1} := by
  rw [flagSubspace]
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hc
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- `E_2 ∩ F_2` is the line spanned by the second column of `A` when `F• = A P_{w_0} E•`. -/
private theorem inter_eq_span {A : Matrix (Fin 3) (Fin 3) D} (hA : InUpperBorel A) :
    flagSubspace 1 2 ⊓ flagSubspace (A * permBlock exLongestS3) 2 =
      Submodule.span Dᵐᵒᵖ {fun a => A a 1} := by
  obtain ⟨Ai, hAi, hAiA, hAAi⟩ := hA.exists_inv
  have hcol : (fun a => A a 1) =
      fun a => (A * permBlock exLongestS3 : Matrix (Fin 3) (Fin 3) D) a 1 := by
    funext a
    rw [mul_permBlock_apply]
    rfl
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr ?_)
  · have hE := coord_eq_zero (Matrix.one_mul (1 : Matrix (Fin 3) (Fin 3) D)) hv.1
      (a := 2) le_rfl
    have hF := coord_eq_zero (X := A * permBlock exLongestS3)
      (Xi := permBlock exLongestS3⁻¹ * Ai) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ai, hAiA, Matrix.one_mul, permBlock_mul,
          inv_mul_cancel, permBlock_one]) hv.2 (a := 2) le_rfl
    simp only [Matrix.one_apply, Fin.sum_univ_three] at hE
    simp only [permBlock_mul_apply, Fin.sum_univ_three] at hF
    have h20 : (exLongestS3⁻¹).symm 2 = 0 := by decide
    rw [h20] at hF
    have hE' : v 2 = 0 := by simpa using hE
    set w1 := ∑ b, Ai 1 b * v b
    have hv' : v = MulOpposite.op w1 • fun a => A a 1 := by
      funext a
      have hva : v a = ∑ c, A a c * ∑ b, Ai c b * v b := by
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← Matrix.mul_apply, hAAi, Matrix.one_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hw2 : ∑ b, Ai 2 b * v b = 0 := by
        simp only [Fin.sum_univ_three, hAi.1 2 0 (by decide), hAi.1 2 1 (by decide), hE',
          zero_mul, mul_zero, add_zero]
      rw [hva, Fin.sum_univ_three, Fin.sum_univ_three, hw2, mul_zero, add_zero]
      simp only [Fin.sum_univ_three] at hF ⊢
      rw [hF, mul_zero, zero_add, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      simp only [w1, Fin.sum_univ_three]
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro v rfl
    refine ⟨?_, ?_⟩
    · rw [flagSubspace_two]
      have : (fun a => A a 1) =
          MulOpposite.op (A 0 1) • (fun a => (1 : Matrix (Fin 3) (Fin 3) D) a 0) +
            MulOpposite.op (A 1 1) • (fun a => (1 : Matrix (Fin 3) (Fin 3) D) a 1) := by
        funext a
        fin_cases a <;> simp [Matrix.one_apply, hA.1 2 1 (by decide)]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · rw [flagSubspace_two, hcol]
      exact Submodule.subset_span (Or.inr rfl)

/-- **Example 2.21**, intermediate flags. For `A ∈ B⁺` and `F• = A P_{w_0} E•` in `S_3`, the
intermediate flags `A P_{s_1} E•` and `A P_{s_1 s_2} E•` along `s_1 s_2 s_1` are
`(E_2 ∩ F_2 ⊂ E_2)` and `(E_2 ∩ F_2 ⊂ F_2)`. -/
theorem ex_intermediate_flags {A : Matrix (Fin 3) (Fin 3) D} (hA : InUpperBorel A) :
    flagSubspace (A * permBlock (wordPerm (exWordS3.take 1))) 1 =
      flagSubspace 1 2 ⊓ flagSubspace (A * permBlock exLongestS3) 2 ∧
    flagSubspace (A * permBlock (wordPerm (exWordS3.take 1))) 2 = flagSubspace 1 2 ∧
    flagSubspace (A * permBlock (wordPerm (exWordS3.take 2))) 1 =
      flagSubspace 1 2 ⊓ flagSubspace (A * permBlock exLongestS3) 2 ∧
    flagSubspace (A * permBlock (wordPerm (exWordS3.take 2))) 2 =
      flagSubspace (A * permBlock exLongestS3) 2 := by
  obtain ⟨Ai, hAi, hAiA, hAAi⟩ := hA.exists_inv
  have hcol (σ : Equiv.Perm (Fin 3)) (c : Fin 3) :
      (fun a => (A * permBlock σ : Matrix (Fin 3) (Fin 3) D) a c) = fun a => A a (σ c) := by
    funext a
    rw [mul_permBlock_apply]
  rw [prefix_perm_one, prefix_perm_two, inter_eq_span hA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flagSubspace_first, hcol]
    rfl
  · refine le_antisymm ?_ ?_
    · conv_lhs => rw [← Matrix.one_mul (A * permBlock (adjSwap 0))]
      refine flagSubspace_mul_le fun a c hc ha => ?_
      rw [mul_permBlock_apply]
      refine hA.1 a _ ?_
      fin_cases c <;> fin_cases a <;> simp_all <;> decide
    · have h1 : (1 : Matrix (Fin 3) (Fin 3) D) =
          A * permBlock (adjSwap 0) * (permBlock (adjSwap 0)⁻¹ * Ai) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permBlock _), permBlock_mul, mul_inv_cancel,
          permBlock_one, Matrix.one_mul, hAAi]
      conv_lhs => rw [h1]
      refine flagSubspace_mul_le fun a c hc ha => ?_
      rw [permBlock_mul_apply]
      refine hAi.1 _ c ?_
      fin_cases c <;> fin_cases a <;> simp_all <;> decide
  · rw [flagSubspace_first, hcol]
    rfl
  · rw [flagSubspace_two, flagSubspace_two, hcol, hcol, hcol, hcol]
    have h0 : (adjSwap (0 : Fin (3 - 1)) * adjSwap 1 : Equiv.Perm (Fin 3)) 0 = exLongestS3 1 := by
      decide
    have h1 : (adjSwap (0 : Fin (3 - 1)) * adjSwap 1 : Equiv.Perm (Fin 3)) 1 = exLongestS3 0 := by
      decide
    rw [h0, h1, Set.pair_comm]

/-- **Example 2.21**, components. A flag `F• ∈ R°_{1,w_0}` of `S_3` lies either in the Deodhar
component of `s_1 1 s_1`, where `E_2 ∩ F_2 = D e_2`, or in that of `1 1 1`, where
`E_2 ∩ F_2 = D(e_1 + t e_2)` with `t ≠ 0`; so the first intermediate flag determines the
component. -/
theorem ex_intermediate_components {X : Matrix (Fin 3) (Fin 3) D}
    (hX : InRichardson exLongestS3 1 X) :
    (Quotient.mk _ X ∈ deodharComponentFlags exSubexprOuter ∧
      flagSubspace 1 2 ⊓ flagSubspace X 2 = Submodule.span Dᵐᵒᵖ {![0, 1, 0]}) ∨
    (Quotient.mk _ X ∈ deodharComponentFlags exSubexprOmitAll ∧ ∃ t : Dˣ,
      flagSubspace 1 2 ⊓ flagSubspace X 2 = Submodule.span Dᵐᵒᵖ {![1, (t : D), 0]}) := by
  obtain ⟨-, hred, hperm⟩ := exWordS3_reduced
  rw [← hperm] at hX
  obtain ⟨e, hd, hγ, q, c, hG⟩ := exists_marshRietsch_of_reduced hred hX
  obtain ⟨b₁, b₂, hb₁, hb₂, hXe⟩ := hX.1
  have hS : SameFlag (b₁ * permBlock (wordPerm exWordS3)) X := ⟨b₂, hb₂, hXe⟩
  have hint : IsIntermediateFlag exWordS3 (marshRietschPrefix e q c exWordS3.length)
      (b₁ * permBlock (wordPerm (exWordS3.take 1))) 1 :=
    ⟨b₁, hb₁, hS.trans hG.symm, ⟨1, inUpperBorel_one, (Matrix.mul_one _).symm⟩⟩
  have h1 := (isIntermediateFlag_marshRietsch_iff hred e hd q c 1 _).mp hint
  have hinter : flagSubspace 1 2 ⊓ flagSubspace X 2 =
      flagSubspace (marshRietschPrefix e q c 1) 1 := by
    rw [hS.flagSubspace_eq, hperm, ← (ex_intermediate_flags hb₁).1, h1.flagSubspace_eq]
  have hmem : Quotient.mk (matrixFlagSetoid 3 D) X ∈ deodharComponentFlags e := by
    have hmap := (marshRietsch_deodharComponent (D := D) hred e hd).1.1 (Set.mem_univ (q, c))
    simp only at hmap
    rw [← Quotient.sound hG]
    exact hmap
  rcases ex_intermediate_subexpressions.1 e hγ with rfl | rfl
  · exact Or.inr ⟨hmem, q ⟨⟨0, by decide⟩, rfl⟩, by
      rw [hinter, (ex_intermediate_parameters q c (fun _ => 1) (fun _ => 0)).2.2.1]⟩
  · exact Or.inl ⟨hmem, by
      rw [hinter, (ex_intermediate_parameters (fun _ => 1) (fun _ => 0) q c).2.2.2]⟩

end Counting
