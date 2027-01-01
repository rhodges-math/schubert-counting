module

public import SchubertCounting.Paper.CountingRankSecondTens

/-!
# The smallest maximizing subspace

Let `L` be the right span of all the second-factor slices of the vectors of `X`. Then
`X ⊆ L^{⊕h}`. Since every matrix unit occurs, `C(L)^{⊕h} ⊆ Z`. It follows that
`(r-t)h = dim X - dim Z ≤ h(dim L - dim C(L)) ≤ (r-t)h`. For any other maximizing space,
its direct sum of `h` copies is a maximizing source for the directions and therefore contains
`X = L^{⊕h}`. This proves minimality of `L`.

* `sliceSum L = L^{⊕ι}` with `finrank_sliceSum : dim L^{⊕ι} = |ι| dim L`; `sliceSpan X`;
* `exists_least_of_noImprove`: **if `rank M(Y) = t |ι|` and there is no improving product, then
  `n - t` is the maximum of `dim L - dim C(L)` over the subspaces of `Eⁿ`, attained by a
  smallest subspace.**
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **`L^{⊕ι}`**: the vectors all of whose slices lie in `L`. -/
def sliceSum (ι : Type*) (L : Submodule Eᵐᵒᵖ (Fin n → E)) :
    Submodule Eᵐᵒᵖ (Fin n × ι → E) where
  carrier := {x | ∀ a, rkSlice x a ∈ L}
  add_mem' hx hy a := L.add_mem (hx a) (hy a)
  zero_mem' _ := L.zero_mem
  smul_mem' c _ hx a := L.smul_mem c (hx a)

omit [Fintype ι] [DecidableEq ι] in
/-- A column lies in `L^{⊕ι}` exactly when all its slices lie in `L`. -/
theorem mem_sliceSum {L : Submodule Eᵐᵒᵖ (Fin n → E)} {x : Fin n × ι → E} :
    x ∈ sliceSum ι L ↔ ∀ a, rkSlice x a ∈ L := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The right span of the slices of the vectors of `X`. -/
noncomputable def sliceSpan (X : Submodule Eᵐᵒᵖ (Fin n × ι → E)) :
    Submodule Eᵐᵒᵖ (Fin n → E) :=
  Submodule.span Eᵐᵒᵖ {v | ∃ x ∈ X, ∃ a, rkSlice x a = v}

omit [Fintype ι] [DecidableEq ι] in
/-- `X ⊆ (sliceSpan X)^{⊕ι}`. -/
theorem le_sliceSum_sliceSpan (X : Submodule Eᵐᵒᵖ (Fin n × ι → E)) :
    X ≤ sliceSum ι (sliceSpan X) := fun x hx a =>
  Submodule.subset_span ⟨x, hx, a, rfl⟩

omit [DecidableEq ι] in
/-- **`dim L^{⊕ι} = |ι| dim L`.** -/
theorem finrank_sliceSum (L : Submodule Eᵐᵒᵖ (Fin n → E)) :
    finrank Eᵐᵒᵖ (sliceSum ι L) = Fintype.card ι * finrank Eᵐᵒᵖ L := by
  let e : sliceSum ι L ≃ₗ[Eᵐᵒᵖ] (ι → L) :=
    { toFun := fun x a => ⟨rkSlice x.1 a, x.2 a⟩
      invFun := fun f => ⟨fun q => (f q.2).1 q.1, fun a => by
        change (fun p => (f a).1 p) ∈ L
        exact (f a).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

omit [Fintype F] [Fintype ι] in
/-- The directions take `L^{⊕ι}` into `C(L)^{⊕ι}`. -/
theorem dirSum_sliceSum_le [Fintype ι] (C : F → Matrix (Fin n) (Fin n) E)
    (L : Submodule Eᵐᵒᵖ (Fin n → E)) :
    dirSum (dirMat C) (sliceSum ι L) ≤ sliceSum ι (imgSum C L) := by
  refine iSup_le fun d => ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_sliceSum]
  intro a
  rw [mulVecRight_apply, dirMat_mulVec_eq]
  by_cases ha : a = d.2.1
  · have : rkSlice (rkPlace d.2.1 (C d.1 *ᵥ rkSlice x d.2.2)) a = C d.1 *ᵥ rkSlice x d.2.2 := by
      funext p; simp [rkSlice, rkPlace, ha]
    rw [this]
    exact mulVec_mem_imgSum C d.1 (hx d.2.2)
  · have : rkSlice (rkPlace d.2.1 (C d.1 *ᵥ rkSlice x d.2.2)) a = 0 := by
      funext p; simp [rkSlice, rkPlace, ha]
    rw [this]
    exact Submodule.zero_mem _

omit [Fintype F] in
/-- Since every matrix unit occurs, `C(L)^{⊕ι} ⊆ ∑_d (C_i ⊗ E_{ab}) X` for `L` the span of the
slices of `X`. -/
theorem sliceSum_imgSum_le (C : F → Matrix (Fin n) (Fin n) E)
    (X : Submodule Eᵐᵒᵖ (Fin n × ι → E)) :
    sliceSum ι (imgSum C (sliceSpan X)) ≤ dirSum (dirMat C) X := by
  let T : Submodule Eᵐᵒᵖ (Fin n → E) :=
    { carrier := {v | ∀ a, rkPlace a v ∈ dirSum (dirMat C) X}
      add_mem' := fun hv hw a => by rw [rkPlace_add]; exact Submodule.add_mem _ (hv a) (hw a)
      zero_mem' := fun a => by rw [rkPlace_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c _ hv a => by rw [rkPlace_smul]; exact Submodule.smul_mem _ c (hv a) }
  have hL : imgSum C (sliceSpan X) ≤ T := by
    refine iSup_le fun i => ?_
    let U : Submodule Eᵐᵒᵖ (Fin n → E) := T.comap (mulVecRight (C i))
    have : sliceSpan X ≤ U := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, b, rfl⟩ a
      change rkPlace a (C i *ᵥ rkSlice x b) ∈ _
      have := mulVec_mem_dirSum (dirMat C) (i, a, b) hx
      rwa [dirMat_mulVec_eq] at this
    exact Submodule.map_le_iff_le_comap.mpr this
  intro x hx
  rw [← sum_rkPlace_rkSlice x]
  exact Submodule.sum_mem _ fun a _ => hL (hx a) a

omit [Fintype F] in
/-- `|ι| (dim L - dim C(L)) ≤ dim L^{⊕ι} - dim ∑_d (C_i ⊗ E_{ab}) L^{⊕ι}`. -/
theorem card_mul_defect_le (C : F → Matrix (Fin n) (Fin n) E)
    (L : Submodule Eᵐᵒᵖ (Fin n → E)) :
    (Fintype.card ι : ℤ) * defect C L ≤ dDef (dirMat C) (sliceSum ι L) := by
  have h2 := Submodule.finrank_mono (dirSum_sliceSum_le (ι := ι) C L)
  rw [finrank_sliceSum] at h2
  have h2' : (finrank Eᵐᵒᵖ (dirSum (dirMat C) (sliceSum ι L)) : ℤ) ≤
      Fintype.card ι * finrank Eᵐᵒᵖ (imgSum C L) := by exact_mod_cast h2
  unfold dDef defect
  rw [finrank_sliceSum]
  push_cast
  rw [mul_sub]
  linarith

/-- **The smallest maximizing subspace.** If `rank M(Y) = t |ι|` and no chain of the
directions leaves the image of `M(Y)` (no improving product), then every `L` has
`dim L - dim C(L) ≤ n - t`, and the span of the slices of the chains attains `n - t` and is
contained in every subspace attaining it. -/
theorem sliceSpan_least_of_noImprove (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    {t : ℕ} (hι : 0 < Fintype.card ι) (hrank : rightRank (tensMat C Y) = t * Fintype.card ι)
    (hno : ∀ js x d, WongChain (tensMat C Y) (dirMat C) js x →
      dirMat C d *ᵥ x ∈ LinearMap.range (mulVecRight (tensMat C Y))) :
    let L := sliceSpan (chainSpan (tensMat C Y) (dirMat C))
    defect C L = n - t ∧ (∀ L', defect C L' ≤ n - t) ∧
      ∀ L', defect C L' = n - t → L ≤ L' := by
  have hc : (0 : ℤ) < Fintype.card ι := by exact_mod_cast hι
  have hnull : (rightNullity (tensMat C Y) : ℤ) = (n - t) * Fintype.card ι := by
    have := rightRank_add_rightNullity (tensMat C Y)
    rw [Fintype.card_prod, Fintype.card_fin, hrank] at this
    have : (t * Fintype.card ι + rightNullity (tensMat C Y) : ℤ) = n * Fintype.card ι := by
      exact_mod_cast this
    linarith
  have hM := map_le_dirSum (K := K) C Y
  have hup : ∀ L', defect C L' ≤ n - t := fun L' => by
    have h1 := card_mul_defect_le (ι := ι) C L'
    have h2 := dDef_le hM (sliceSum ι L')
    rw [hnull] at h2
    exact le_of_mul_le_mul_left (by linarith) hc
  have hX := dDef_chainSpan hM hno
  refine ⟨le_antisymm (hup _) ?_, hup,
    fun L' hL' => ?_⟩
  · have h1 := Submodule.finrank_mono (le_sliceSum_sliceSpan (chainSpan (tensMat C Y)
      (dirMat C)))
    rw [finrank_sliceSum] at h1
    have h2 := Submodule.finrank_mono (sliceSum_imgSum_le C (chainSpan (tensMat C Y)
      (dirMat C)))
    rw [finrank_sliceSum] at h2
    unfold dDef at hX
    unfold defect
    rw [hnull] at hX
    have h1' : (finrank Eᵐᵒᵖ (chainSpan (tensMat C Y) (dirMat C)) : ℤ) ≤
        Fintype.card ι * finrank Eᵐᵒᵖ (sliceSpan (chainSpan (tensMat C Y) (dirMat C))) := by
      exact_mod_cast h1
    have h2' : (Fintype.card ι * finrank Eᵐᵒᵖ (imgSum C (sliceSpan (chainSpan (tensMat C Y)
        (dirMat C)))) : ℤ) ≤ finrank Eᵐᵒᵖ (dirSum (dirMat C) (chainSpan (tensMat C Y)
          (dirMat C))) := by exact_mod_cast h2
    refine le_of_mul_le_mul_left ?_ hc
    have hX' := hX
    rw [show ((n : ℤ) - t) * Fintype.card ι = Fintype.card ι * n - Fintype.card ι * t by ring]
      at hX'
    rw [mul_sub]
    linarith
  · have heq : dDef (dirMat C) (sliceSum ι L') = rightNullity (tensMat C Y) := by
      refine le_antisymm (dDef_le hM _) ?_
      have := card_mul_defect_le (ι := ι) C L'
      rw [hL'] at this
      rw [hnull]
      linarith
    have hle := chainSpan_le hM heq
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, a, rfl⟩
    exact hle hx a

/-- At a stopped substitution, there is a smallest maximizing source. -/
theorem exists_least_of_noImprove (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    {t : ℕ} (hι : 0 < Fintype.card ι) (hrank : rightRank (tensMat C Y) = t * Fintype.card ι)
    (hno : ∀ js x d, WongChain (tensMat C Y) (dirMat C) js x →
      dirMat C d *ᵥ x ∈ LinearMap.range (mulVecRight (tensMat C Y))) :
    ∃ L, defect C L = n - t ∧ (∀ L', defect C L' ≤ n - t) ∧
      ∀ L', defect C L' = n - t → L ≤ L' :=
  ⟨_, sliceSpan_least_of_noImprove C Y hι hrank hno⟩

end Counting
