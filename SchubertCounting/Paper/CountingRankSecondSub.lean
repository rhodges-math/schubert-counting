module

public import SchubertCounting.Paper.CountingRankSecondLeast

/-!
# Subspaces under a homomorphism of division rings

Ranks are preserved on extending constants by the rank formula for affine pencils, so the
descended subspace attains the same difference. Every maximizing subspace over `𝔻` contains it by
extension and the rank test for containment.

For a ring homomorphism `φ : R → R'` of division rings and a right subspace `S ⊆ Rⁿ`, `extSub φ S`
is the right span of `φ(S)` in `R'ⁿ` (the extension of `S`). Ranks are preserved by `φ`
(`rightNullity_map_ringHom`), hence:

* `finrank_extSub`: `dim φ(S) R' = dim S`;
* `le_of_extSub_le`: containment is reflected (the rank test for containment);
* `imgSum_extSub`, `defect_extSub`: `C(L)` and `dim L - dim C(L)` are preserved.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {R R' : Type*} [DivisionRing R] [DivisionRing R'] {m : Type*} [Fintype m]

omit [Fintype m] in
/-- The column span of a matrix is the image of `v ↦ A v`. -/
theorem range_mulVecRight_eq_span {d : Type*} [Fintype d] (A : Matrix m d R) :
    LinearMap.range (mulVecRight A) = Submodule.span Rᵐᵒᵖ (Set.range fun j i => A i j) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have : mulVecRight A x = ∑ j, MulOpposite.op (x j) • (fun i => A i j) := by
      funext i
      simp [mulVecRight_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        MulOpposite.smul_eq_mul_unop]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    classical
    exact ⟨Pi.single j 1, by funext i; simp [mulVecRight_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]⟩

/-- Every subspace is the column span of a matrix with trivial kernel. -/
theorem exists_basisMat (S : Submodule Rᵐᵒᵖ (m → R)) :
    ∃ A : Matrix m (Fin (finrank Rᵐᵒᵖ S)) R,
      LinearMap.range (mulVecRight A) = S ∧ rightNullity A = 0 := by
  let b := Module.finBasis Rᵐᵒᵖ S
  let A : Matrix m (Fin (finrank Rᵐᵒᵖ S)) R := fun i j => (b j : m → R) i
  have hr : LinearMap.range (mulVecRight A) = S := by
    rw [range_mulVecRight_eq_span]
    have : (Set.range fun j i => A i j) = ((↑) : S → m → R) '' Set.range b := by
      ext v; simp [A]
    rw [this]
    change Submodule.span _ (S.subtype '' _) = S
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨A, hr, ?_⟩
  have h := rightRank_add_rightNullity A
  have : rightRank A = finrank Rᵐᵒᵖ S := by rw [rightRank, hr]
  simp only [Fintype.card_fin] at h
  omega

variable (φ : R →+* R')

/-- **The extension `φ(S) R'`** of a right subspace `S ⊆ Rᵐ`. -/
noncomputable def extSub (S : Submodule Rᵐᵒᵖ (m → R)) : Submodule R'ᵐᵒᵖ (m → R') :=
  Submodule.span R'ᵐᵒᵖ ((fun v i => φ (v i)) '' (S : Set (m → R)))

omit [Fintype m] in
/-- The extension of a column span is the column span of the mapped matrix. -/
theorem extSub_range {d : Type*} [Fintype d] (A : Matrix m d R) :
    extSub φ (LinearMap.range (mulVecRight A)) = LinearMap.range (mulVecRight (A.map φ)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨fun j => φ (x j), ?_⟩
    funext i
    simp [mulVecRight_apply, Matrix.mulVec, dotProduct, map_sum]
  · rw [range_mulVecRight_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    classical
    exact Submodule.subset_span ⟨fun i => A i j, ⟨Pi.single j 1, by
      funext i; simp [mulVecRight_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩, rfl⟩

/-- **`dim φ(S) R' = dim S`.** -/
theorem finrank_extSub (S : Submodule Rᵐᵒᵖ (m → R)) :
    finrank R'ᵐᵒᵖ (extSub φ S) = finrank Rᵐᵒᵖ S := by
  obtain ⟨A, hA, hn⟩ := exists_basisMat S
  have h := rightRank_add_rightNullity (A.map φ)
  rw [rightNullity_map_ringHom, hn, Fintype.card_fin] at h
  rw [← hA, extSub_range]
  change rightRank (A.map φ) = _
  rw [hA]
  omega

omit [Fintype m] in
/-- Extension is monotone. -/
theorem extSub_mono {S T : Submodule Rᵐᵒᵖ (m → R)} (h : S ≤ T) : extSub φ S ≤ extSub φ T :=
  Submodule.span_mono (Set.image_mono h)

omit [Fintype m] in
/-- Extension commutes with sums. -/
theorem extSub_sup (S T : Submodule Rᵐᵒᵖ (m → R)) :
    extSub φ (S ⊔ T) = extSub φ S ⊔ extSub φ T := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    change (fun i => φ ((s + t) i)) ∈ _
    have : (fun i => φ ((s + t) i)) = (fun i => φ (s i)) + fun i => φ (t i) := by
      funext i; simp
    rw [this]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨s, hs, rfl⟩)
      (Submodule.subset_span ⟨t, ht, rfl⟩)
  · exact sup_le (extSub_mono φ le_sup_left) (extSub_mono φ le_sup_right)

/-- **Containment is reflected by extension** (the rank test). -/
theorem le_of_extSub_le {S T : Submodule Rᵐᵒᵖ (m → R)} (h : extSub φ S ≤ extSub φ T) :
    S ≤ T := by
  have h1 : extSub φ (S ⊔ T) = extSub φ T := by rw [extSub_sup, sup_eq_right.mpr h]
  have h2 : finrank R'ᵐᵒᵖ (extSub φ (S ⊔ T)) = finrank R'ᵐᵒᵖ (extSub φ T) := by rw [h1]
  simp only [finrank_extSub] at h2
  exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_eq le_sup_right h2.symm).symm

/-- The image of `φ(v)` under a mapped matrix. -/
theorem map_mulVec_vec {n : Type*} (A : Matrix n m R) (v : m → R) :
    A.map φ *ᵥ (fun i => φ (v i)) = fun i => φ ((A *ᵥ v) i) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum]

variable {F : Type*} {n : ℕ}

/-- **`C(φ(L) R') = φ(C(L)) R'`.** -/
theorem imgSum_extSub (C : F → Matrix (Fin n) (Fin n) R) (L : Submodule Rᵐᵒᵖ (Fin n → R)) :
    imgSum (fun i => (C i).map φ) (extSub φ L) = extSub φ (imgSum C L) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [extSub, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [mulVecRight_apply, map_mulVec_vec]
    exact Submodule.subset_span ⟨_, mulVec_mem_imgSum C i hv, rfl⟩
  · let T : Submodule Rᵐᵒᵖ (Fin n → R) :=
      { carrier := {v | (fun i => φ (v i)) ∈ imgSum (fun i => (C i).map φ) (extSub φ L)}
        add_mem' := fun {a b} ha hb => by
          have : (fun i => φ ((a + b) i)) = (fun i => φ (a i)) + fun i => φ (b i) := by
            funext i; simp
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [this]; exact Submodule.add_mem _ ha hb
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]
          exact Submodule.zero_mem _
        smul_mem' := fun c a ha => by
          have : (fun i => φ ((c • a) i)) = MulOpposite.op (φ c.unop) • fun i => φ (a i) := by
            funext i; simp [MulOpposite.smul_eq_mul_unop]
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [this]; exact Submodule.smul_mem _ _ ha }
    have : imgSum C L ≤ T := by
      refine iSup_le fun i => ?_
      rintro _ ⟨v, hv, rfl⟩
      change (fun j => φ ((C i *ᵥ v) j)) ∈ imgSum (fun i => (C i).map φ) (extSub φ L)
      rw [← map_mulVec_vec]
      exact mulVec_mem_imgSum _ i (Submodule.subset_span ⟨v, hv, rfl⟩)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact this hv

/-- **`dim L - dim C(L)` is preserved by extension.** -/
theorem defect_extSub (C : F → Matrix (Fin n) (Fin n) R) (L : Submodule Rᵐᵒᵖ (Fin n → R)) :
    defect (fun i => (C i).map φ) (extSub φ L) = defect C L := by
  rw [defect, defect, imgSum_extSub, finrank_extSub, finrank_extSub]

end Counting
