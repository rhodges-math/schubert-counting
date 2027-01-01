module

public import SchubertCounting.Paper.CountingCoeffPathRestrict
public import SchubertCounting.Paper.CountingCoeffPathIntertwine

/-!
# Restricting to the reachable pair

The reachable source and target have equal dimension and contain the coefficient images
and the input. In coordinates the restricted pencil stays full, preserves the output and
has full path-column span.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E k ι : Type*} [DivisionRing E] [Field k] [Algebra k E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s h : ℕ}

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffInclude" => (MNSeries.C : E →+* S)

/-- Restricting a scalar affine presentation to its reachable source and target preserves
the scalar and produces a full pencil with spanning path columns. -/
theorem exists_reachable_restriction_with_maps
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
      ∃ Q P : Matrix (Fin s) (Fin n) E,
        (∀ x, Q *ᵥ x = 0 → x = 0) ∧
        LinearMap.range (mulVecRight Q) = pathColumns C
          (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) v ∧
        (∀ f, C f * Q = P * D f) ∧ P *ᵥ v' = v ∧ u ᵥ* Q = u' ∧
        ∀ a b es, affinePath C (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) a es b * P =
          Q * affinePath D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) a es b := by
  let W := pathColumns C (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) v
  let T := pathTarget C v W
  let n := finrank Eᵐᵒᵖ W
  have hDim : n = finrank Eᵐᵒᵖ T := finrank_pathTarget C H v A hA (by simpa)
  have hCV (i : Option ι) : W.map (mulVecRight (C i)) ≤ T := by
    apply le_trans (le_iSup (fun f => W.map (mulVecRight (C f))) i)
    exact le_sup_right
  obtain ⟨Q, P, D, hQ, -, hQW, hPT, hD⟩ := exists_restricted_pencil C W T hDim hCV
  have hV : v ∈ LinearMap.range (mulVecRight P) := by
    rw [hPT]
    exact mem_pathTarget C v W
  obtain ⟨v', hv'⟩ := hV
  change P *ᵥ v' = v at hv'
  let u' := u ᵥ* Q
  let F : LetterCoefficients coeffInclude (costProj (0 : ι → ℤ)) MNSeries.of :=
    LetterCoefficients.costSeries (0 : ι → ℤ)
  have hGeneric := evalDivisionPencil_intertwines coeffInclude C D Q P magnusLetter F.commute hD
  have hUnitG : IsUnit (evalDivisionPencil coeffInclude C magnusLetter) :=
    ⟨⟨_, G, hG, mul_eq_one_comm_of_divisionRing hG⟩, rfl⟩
  obtain ⟨L, hL⟩ := restricted_pencil_isUnit hUnitG (map_matrix_mulVec_eq_zero coeffInclude Q hQ)
    hGeneric
  let G' := (↑L⁻¹ : Matrix (Fin n) (Fin n) S)
  have hG' : evalDivisionPencil coeffInclude D magnusLetter * G' = 1 := by
    rw [← hL]
    exact L.mul_inv
  have hInv := restricted_pencil_inverse (mul_eq_one_comm_of_divisionRing hG) hG' hGeneric
  let Y := fun f => (H f).map (algebraMap k E)
  have hY (f : Option ι) (a b : Fin h) (c : E) : Commute (Y f a b) ((RingHom.id E) c) :=
    Algebra.commute_algebraMap_left _ _
  have hTensor : tensMat C H * rankKronR (h := h) Q = rankKronR (h := h) P * tensMat D H := by
    have he := divisionPencilTensor_intertwines (RingHom.id E) C D Q P Y hY hD
    have hq : Q.map (RingHom.id E) = Q := Matrix.ext fun _ _ => rfl
    have hp : P.map (RingHom.id E) = P := Matrix.ext fun _ _ => rfl
    rw [hq, hp] at he
    exact he
  obtain ⟨A', hA'⟩ :=
    restricted_pencil_isUnit ⟨A, hA⟩ (rankKronR_mulVec_eq_zero Q hQ) hTensor
  have hAinv : (↑A⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) E) * tensMat C H = 1 := by
    rw [← hA, Units.inv_mul]
  have hA'inv : tensMat D H * (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = 1 := by
    rw [← hA', Units.mul_inv]
  have hBlocks := copyBlock_intertwines_of_repeat _ _ P Q
    (restricted_pencil_inverse hAinv hA'inv hTensor)
  refine ⟨n, D, u', v', G', A', ?_, hG', ?_, hA', ?_, ?_⟩
  · have h := Submodule.finrank_mono (show W ≤ (⊤ : Submodule Eᵐᵒᵖ (Fin s → E)) from le_top)
    simpa only [n, finrank_top, finrank_columns, Fintype.card_fin] using h
  · have hu : replicateRow Unit u' = replicateRow Unit u * Q := rfl
    have hv : replicateCol Unit v = P * replicateCol Unit v' :=
      Matrix.ext fun i j => by cases j; exact (congrFun hv' i).symm
    rw [hu, hv, Matrix.map_mul, Matrix.map_mul]
    calc
      _ = (replicateRow Unit u).map coeffInclude * (G * P.map coeffInclude) *
            (replicateCol Unit v').map coeffInclude := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hInv]; simp only [Matrix.mul_assoc]
  · let W' := pathColumns D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v'
    have hW : W ≤ W'.map (mulVecRight Q) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, es, b, rfl⟩
      refine ⟨_, pathColumn_mem D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v' a es b, ?_⟩
      have he := affinePath_intertwines C D _ _ P Q hD hBlocks a b es
      rw [mulVecRight_apply, Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hv']
    apply top_unique
    intro x _
    have hxRange : Q *ᵥ x ∈ LinearMap.range (mulVecRight Q) := ⟨x, rfl⟩
    have hx : Q *ᵥ x ∈ W := (le_of_eq hQW) hxRange
    obtain ⟨x', hx', he⟩ := hW hx
    have hQinj : Function.Injective (mulVecRight Q) :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hQ)
    exact hQinj he ▸ hx'

  · exact ⟨Q, P, hQ, hQW, hD, hv', rfl, fun a b es =>
      affinePath_intertwines C D _ _ P Q hD hBlocks a b es⟩

/-- Restricting a scalar affine presentation to its reachable source and target preserves
the scalar and produces a full pencil with spanning path columns. -/
theorem exists_reachable_affine_restriction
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
      pathColumns D (↑A'⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) v' = ⊤ := by
  obtain ⟨n, D, u', v', G', A', hn, hG', hOut, hA', hCols, -⟩ :=
    exists_reachable_restriction_with_maps C u v H hh A hA hG
  exact ⟨n, D, u', v', G', A', hn, hG', hOut, hA', hCols⟩

end Counting
