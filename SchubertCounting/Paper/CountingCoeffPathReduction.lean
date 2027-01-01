module

public import SchubertCounting.Paper.CountingCoeffPathReachable
public import SchubertCounting.Paper.CountingCoeffPathHidden
public import SchubertCounting.Paper.CountingCoeffPathQuotient

/-!
# Quotienting invisible states and targets

A full pencil induces a full quotient pencil on its invisible pair. Every output
path descends through the quotient. The image of the old path columns spans the
new source, and the new path rows have no common kernel.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E k ι : Type*} [DivisionRing E] [Field k] [Algebra k E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s h : ℕ}

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffInclude" => (MNSeries.C : E →+* S)

/-- For a reachable system, quotienting the invisible source and target preserves the
output and gives a full reachable and observable presentation. The quotient maps
relate its paths to those of the original system. -/
theorem exists_observable_quotient_with_maps
    (C : Option ι → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (H : Option ι → Matrix (Fin h) (Fin h) k) (hh : 0 < h)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) E)ˣ) (hA : ↑A = tensMat C H)
    (hCols : pathColumns C (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) v = ⊤)
    {G : Matrix (Fin s) (Fin s) S} (hG : evalDivisionPencil coeffInclude C magnusLetter * G = 1) :
    ∃ (n : ℕ) (D : Option ι → Matrix (Fin n) (Fin n) E) (u' v' : Fin n → E)
      (G' : Matrix (Fin n) (Fin n) S) (A' : (Matrix (Fin n × Fin h) (Fin n × Fin h) E)ˣ),
      n ≤ s ∧ evalDivisionPencil coeffInclude D magnusLetter * G' = 1 ∧
      (replicateRow Unit u).map coeffInclude * G * (replicateCol Unit v).map coeffInclude =
        (replicateRow Unit u').map coeffInclude * G' * (replicateCol Unit v').map coeffInclude ∧
      (↑A' : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = tensMat D H ∧
      pathColumns D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v' = ⊤ ∧
      pathRows D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) u' = ⊤ ∧
      ∃ Q P : Matrix (Fin n) (Fin s) E,
        Function.Surjective (mulVecRight Q) ∧ Function.Surjective (mulVecRight P) ∧
        (∀ f, D f * Q = P * C f) ∧ P *ᵥ v = v' ∧ u' ᵥ* Q = u ∧
        ∀ a b es, Q * affinePath C (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) a es b =
          affinePath D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) a es b * P := by
  let Ai : Matrix (Fin s × Fin h) (Fin s × Fin h) E := ↑A⁻¹
  let K := pathStateKernel C Ai u
  let L := pathOutputKernel C Ai u
  let n := finrank Eᵐᵒᵖ ((Fin s → E) ⧸ K)
  have hDim : finrank Eᵐᵒᵖ K = finrank Eᵐᵒᵖ L :=
    finrank_pathKernels C H u A hA (by simpa)
  have hCL (f : Option ι) : K.map (mulVecRight (C f)) ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((mem_pathStateKernel C Ai u x).mp hx).2 f
  obtain ⟨Q, P, D, hQ, hP, hQK, hPL, hD⟩ := exists_quotient_pencil C K L hDim hCL
  have hu : rightKer Q ≤ rowKernel u := by
    rw [hQK]
    intro x hx
    exact (mem_rowKernel u x).mpr ((mem_pathStateKernel C Ai u x).mp hx).1
  obtain ⟨u', hu'⟩ := row_factors_through_quotient Q hQ u hu
  let v' := P *ᵥ v
  let F : LetterCoefficients coeffInclude (costProj (0 : ι → ℤ)) MNSeries.of :=
    LetterCoefficients.costSeries (0 : ι → ℤ)
  have hGeneric := evalDivisionPencil_intertwines coeffInclude D C Q P magnusLetter F.commute hD
  have hFull : IsUnit (evalDivisionPencil coeffInclude C magnusLetter) :=
    ⟨⟨_, G, hG, mul_eq_one_comm_of_divisionRing hG⟩, rfl⟩
  obtain ⟨L', hL'⟩ := quotient_pencil_isUnit hFull (map_matrix_mulVec_surjective coeffInclude P hP)
    hGeneric
  let G' := (↑L'⁻¹ : Matrix (Fin n) (Fin n) S)
  have hG' : evalDivisionPencil coeffInclude D magnusLetter * G' = 1 := by
    rw [← hL']
    exact L'.mul_inv
  have hInv := quotient_pencil_inverse hG (mul_eq_one_comm_of_divisionRing hG') hGeneric
  let Y := fun f => (H f).map (algebraMap k E)
  have hY (f : Option ι) (a b : Fin h) (c : E) : Commute (Y f a b) ((RingHom.id E) c) :=
    Algebra.commute_algebraMap_left _ _
  have hTensor : tensMat D H * rankKronR (h := h) Q = rankKronR (h := h) P * tensMat C H := by
    have he := divisionPencilTensor_intertwines (RingHom.id E) D C Q P Y hY hD
    have hq : Q.map (RingHom.id E) = Q := Matrix.ext fun _ _ => rfl
    have hp : P.map (RingHom.id E) = P := Matrix.ext fun _ _ => rfl
    rw [hq, hp] at he
    exact he
  obtain ⟨A', hA'⟩ := quotient_pencil_isUnit ⟨A, hA⟩ (rankKronR_mulVec_surjective P hP) hTensor
  let Ai' : Matrix (Fin n × Fin h) (Fin n × Fin h) E := ↑A'⁻¹
  have hAinv : tensMat C H * Ai = 1 := by
    rw [← hA]
    exact A.mul_inv
  have hA'inv : Ai' * tensMat D H = 1 := by
    rw [← hA']
    exact A'.inv_mul
  have hBlocks := copyBlock_projects_of_repeat Ai Ai' Q P
    (quotient_pencil_inverse hAinv hA'inv hTensor)
  have huVec : u' ᵥ* Q = u := congrArg (fun M => M.row ()) hu'
  refine ⟨n, D, u', v', G', A', ?_, hG', ?_, hA', ?_, ?_, ?_⟩
  · have h := Submodule.finrank_quotient_add_finrank K
    rw [finrank_columns, Fintype.card_fin] at h
    change n + _ = _ at h
    omega
  · have hv : replicateCol Unit v' = P * replicateCol Unit v := rfl
    rw [← hu', hv, Matrix.map_mul, Matrix.map_mul]
    calc
      _ = (replicateRow Unit u').map coeffInclude * (Q.map coeffInclude * G) *
          (replicateCol Unit v).map coeffInclude := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hInv]; simp only [Matrix.mul_assoc]
  · let W' := pathColumns D Ai' v'
    have hW : (pathColumns C Ai v).map (mulVecRight Q) ≤ W' := by
      refine (Submodule.map_span_le _ _ _).mpr ?_
      rintro _ ⟨a, es, b, rfl⟩
      have he := affinePath_quotient_intertwines C D Ai Ai' Q P hD hBlocks a b es
      rw [mulVecRight_apply, Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec]
      exact pathColumn_mem D Ai' v' a es b
    have hFullCols : pathColumns C Ai v = ⊤ := hCols
    rw [hFullCols] at hW
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hQ x
    exact hW ⟨y, Submodule.mem_top, hy⟩
  · change pathRows D Ai' u' = ⊤
    apply pathRows_eq_top_of_outputKernel_eq_bot D Ai' u'
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨y, hy⟩ := hP x
    change P *ᵥ y = x at hy
    have hPath := (mem_pathOutputKernel D Ai' u' x).mp hx
    have hL : y ∈ L := by
      refine (mem_pathOutputKernel C Ai u y).mpr fun a es b => ?_
      rw [← huVec, affinePathValue_quotient C D Ai Ai' Q P hD hBlocks, hy]
      exact hPath a es b
    have hker : y ∈ rightKer P := (le_of_eq hPL.symm) hL
    rw [Submodule.mem_bot]
    exact hy.symm.trans (mem_rightKer.mp hker)

  · exact ⟨Q, P, hQ, hP, hD, rfl, huVec, fun a b es =>
      affinePath_quotient_intertwines C D Ai Ai' Q P hD hBlocks a b es⟩

/-- For a reachable system, quotienting the invisible source and target preserves the
output and gives a full reachable and observable presentation. -/
theorem exists_observable_affine_quotient
    (C : Option ι → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (H : Option ι → Matrix (Fin h) (Fin h) k) (hh : 0 < h)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) E)ˣ) (hA : ↑A = tensMat C H)
    (hCols : pathColumns C (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) v = ⊤)
    {G : Matrix (Fin s) (Fin s) S} (hG : evalDivisionPencil coeffInclude C magnusLetter * G = 1) :
    ∃ (n : ℕ) (D : Option ι → Matrix (Fin n) (Fin n) E) (u' v' : Fin n → E)
      (G' : Matrix (Fin n) (Fin n) S) (A' : (Matrix (Fin n × Fin h) (Fin n × Fin h) E)ˣ),
      n ≤ s ∧ evalDivisionPencil coeffInclude D magnusLetter * G' = 1 ∧
      (replicateRow Unit u).map coeffInclude * G * (replicateCol Unit v).map coeffInclude =
        (replicateRow Unit u').map coeffInclude * G' * (replicateCol Unit v').map coeffInclude ∧
      (↑A' : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = tensMat D H ∧
      pathColumns D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v' = ⊤ ∧
      pathRows D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) u' = ⊤ := by
  obtain ⟨n, D, u', v', G', A', hn, hG', hOut, hA', hCols', hRows', -⟩ :=
    exists_observable_quotient_with_maps C u v H hh A hA hCols hG
  exact ⟨n, D, u', v', G', A', hn, hG', hOut, hA', hCols', hRows'⟩

/-- Restriction to the reachable pair followed by the invisible quotient gives a reduced
presentation of no greater size at the same full point. -/
theorem exists_reduced_affine_system
    (C : Option ι → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (H : Option ι → Matrix (Fin h) (Fin h) k) (hh : 0 < h)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) E)ˣ) (hA : ↑A = tensMat C H)
    {G : Matrix (Fin s) (Fin s) S} (hG : evalDivisionPencil coeffInclude C magnusLetter * G = 1) :
    ∃ (n : ℕ) (D : Option ι → Matrix (Fin n) (Fin n) E) (u' v' : Fin n → E)
      (G' : Matrix (Fin n) (Fin n) S) (A' : (Matrix (Fin n × Fin h) (Fin n × Fin h) E)ˣ),
      n ≤ s ∧ evalDivisionPencil coeffInclude D magnusLetter * G' = 1 ∧
      (replicateRow Unit u).map coeffInclude * G * (replicateCol Unit v).map coeffInclude =
        (replicateRow Unit u').map coeffInclude * G' * (replicateCol Unit v').map coeffInclude ∧
      (↑A' : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = tensMat D H ∧
      pathColumns D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v' = ⊤ ∧
      pathRows D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) u' = ⊤ := by
  obtain ⟨m, C₀, u₀, v₀, G₀, A₀, hm, hG₀, hOut₀, hA₀, hCols₀⟩ :=
    exists_reachable_affine_restriction C u v H hh A hA hG
  obtain ⟨n, D, u', v', G', A', hn, hG', hOut', hA', hCols, hRows⟩ :=
    exists_observable_affine_quotient C₀ u₀ v₀ H hh A₀ hA₀ hCols₀ hG₀
  exact ⟨n, D, u', v', G', A', hn.trans hm, hG', hOut₀.trans hOut', hA', hCols, hRows⟩

end Counting
