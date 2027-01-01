module

public import SchubertCounting.Paper.CountingCompletionRep
public import SchubertCounting.Paper.CountingCompletionCanon
public import SchubertCounting.SkewFields.InverseCollect
public import SchubertCounting.SkewFields.CanonicalCompute

/-!
# The canonical completion as a group series

Let the ordered old basis `b₁, …, b_m` consist of coefficient functions of series `gᵢ ∈ 𝕜((F))`
given by full canonical representations `Bᵢ`. The old summand is the direct sum of the `Bᵢ`
(`Counting.oldSum`, block diagonal transitions); the old function `bᵢ` is read from the start row
of the block `i` (`Counting.oldStart`).

* `Counting.canonRep`: the representation of the completion (`Counting.complRep`) with one new
  state for each retained prefix (`Counting.retainedList`) and the canonical expressions
  (`Counting.canonCoef`).
* `Counting.canonRep_positiveCycles`: it has positive cycles.
* `Counting.canonSeries`: the series of this representation (`SkewFields.LinRep.seriesOf`), a
  well-defined group series, and `Counting.wordCoeff_canonSeries`: its coefficient function is the
  canonical completion `Counting.canonCompletion` (the reduction filter of the representation).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Sum

variable {k L : Type*} [Field k] {m : ℕ} (B : Fin m → CanonData L k)

/-- The direct sum of the representations `Bᵢ` (block diagonal transitions, stacked terminal
column). -/
def oldSum : LinRep k L (Σ i, Fin (B i).dim) where
  start := 0
  trans ℓ := blockDiagonal' fun i => (B i).rep.trans ℓ
  term z := (B z.1).rep.term z.2

/-- The start row of the block `i` in the direct sum. -/
def oldStart (i : Fin m) (z : Σ i, Fin (B i).dim) : k :=
  if h : z.1 = i then (B i).rep.start (Fin.cast (by rw [h]) z.2) else 0

/-- The transition products of the direct sum are block diagonal. -/
theorem oldSum_mat (s : List L) :
    (oldSum B).mat s = blockDiagonal' fun i => (B i).rep.mat s := by
  induction s with
  | nil => exact blockDiagonal'_one.symm
  | cons ℓ s ih =>
    rw [LinRep.mat_cons, ih]
    simp only [LinRep.mat_cons]
    exact (blockDiagonal'_mul (fun i => (B i).rep.trans ℓ) fun i => (B i).rep.mat s).symm

/-- The old function of the block `i` is the function represented by `Bᵢ`. -/
theorem oldFun_oldStart (i : Fin m) (s : List L) :
    oldStart B i ⬝ᵥ ((oldSum B).mat s *ᵥ (oldSum B).term) = (B i).rep.eval s := by
  rw [oldSum_mat, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [oldStart, Fin.cast_eq_self, LinRep.eval, dotProduct, mulVec,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [blockDiagonal'_apply, oldSum]
    · intro j _ hj
      exact Finset.sum_eq_zero fun y _ => by simp [blockDiagonal'_apply, Ne.symm hj]
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun y _ => by simp [oldStart, hj]
  · simp

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (a : ι → ℤ)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- Walks of the direct sum stay in one block. -/
theorem oldSum_walk {B : Fin m → CanonData (ι × Bool) k} {i : Fin m} {x : Fin (B i).dim}
    {w : Word ι} {z : Σ i, Fin (B i).dim} (h : LWalk (oldSum B).Edge ⟨i, x⟩ w z) :
    ∃ y, z = ⟨i, y⟩ ∧ LWalk (B i).rep.Edge x w y := by
  generalize hu : (⟨i, x⟩ : Σ i, Fin (B i).dim) = u at h
  induction h generalizing x with
  | nil v => exact ⟨x, hu.symm, .nil x⟩
  | @cons u v z ℓ s e _ ih =>
    subst hu
    obtain ⟨j, y⟩ := v
    have hij : i = j := by
      by_contra hne
      exact e (by simp [oldSum, blockDiagonal'_apply, hne])
    subst hij
    obtain ⟨y', rfl, hw⟩ := ih rfl
    refine ⟨y', rfl, .cons ?_ hw⟩
    simpa [LinRep.Edge, oldSum, blockDiagonal'_apply] using e

/-- The direct sum of representations with positive cycles has positive cycles. -/
theorem oldSum_positiveCycles {B : Fin m → CanonData (ι × Bool) k}
    (hB : ∀ i, (B i).rep.PositiveCycles a) : (oldSum B).PositiveCycles a := by
  rintro ⟨i, x⟩ w hw hc
  obtain ⟨y, hy, hw'⟩ := oldSum_walk hc
  cases hy
  exact hB i x w hw hw'

end Sum

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*} [Field k]
variable (a : ι → ℤ) (δ : ℤ) (f : SeriesField k ι a) {n : ℕ} {p : Fin n → Word ι}
  {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
  {m : ℕ} (B : Fin m → CanonData (ι × Bool) k)

/-- The old basis read from the old summand: `bᵢ = (s ↦ oᵢ O_s β_O)`. -/
abbrev oldBasis (i : Fin m) : Word ι → k := oldFun (oldSum B) (oldStart B i)

/-- **The representation of the canonical completion**: new states the retained prefixes in
increasing order, the canonical expressions, and the old summand `⊕ Bᵢ`. -/
noncomputable def canonRep
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ Submodule.span k (Set.range (oldBasis B)), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range (oldBasis B))) :
    LinRep k (ι × Bool) (Fin (retainedList a δ f (oldBasis B) hf hV).length ⊕
      Σ i, Fin (B i).dim) :=
  complRep (oldSum B) (oldStart B) (retainedList a δ f (oldBasis B) hf hV).get
    (canonCoef a δ f (oldBasis B) (retainedList a δ f (oldBasis B) hf hV)) (wordRho a) δ
    ((CentralCoeffs.free k a).wordCoeff f)

variable {a δ f B}

omit [Fintype ι] in
/-- The canonical expressions use only old functions and earlier retained prefixes. -/
theorem canonCoef_inr_ne_zero {ps : List (Word ι)} {q p' : Word ι}
    (h : canonCoef a δ f (oldBasis B) ps q (Sum.inr p') ≠ 0) : p' ∈ ps ∧ wordPrec a p' q := by
  classical
  unfold canonCoef at h
  split_ifs at h with hex
  · have hsel := (Finsupp.mem_supported _ _).1 hex.choose_spec.1
      (Finsupp.mem_support_iff.2 h)
    have hl := (firstIndep_sublist _ _ _).subset hsel
    simpa [itemList] using hl
  · exact absurd rfl h

variable (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
  (hV : ∀ v ∈ Submodule.span k (Set.range (oldBasis B)), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range (oldBasis B)))

/-- The retained list is strictly increasing and consists of the retained prefixes. -/
theorem retainedList_spec :
    (retainedList a δ f (oldBasis B) hf hV).Pairwise (wordPrec a) ∧
      ∀ q, q ∈ retainedList a δ f (oldBasis B) hf hV ↔
        retainedAt a δ f hf (Submodule.span k (Set.range (oldBasis B))) q :=
  (exists_sorted_list (r := wordPrec a) (retainedAt_finite a δ f _ hf hV)).choose_spec

/-- The new states of the representation are the retained prefixes. -/
theorem isNewState_retainedList (q : Word ι) :
    IsNewState (retainedList a δ f (oldBasis B) hf hV).get q ↔
      retainedAt a δ f hf (Submodule.span k (Set.range (oldBasis B))) q := by
  rw [← (retainedList_spec hf hV).2, List.mem_iff_get]
  rfl

/-- The retained list has no repetitions. -/
theorem injective_retainedList : Function.Injective (retainedList a δ f (oldBasis B) hf hV).get :=
  List.nodup_iff_injective_get.1
    ((retainedList_spec hf hV).1.imp fun {x y} h hxy => by subst hxy; exact irrefl_of _ x h)

/-- **The representation of the canonical completion has positive cycles**, when the
old representations do. -/
theorem canonRep_positiveCycles (hB : ∀ i, (B i).rep.PositiveCycles a) :
    (canonRep a δ f B hf hV).PositiveCycles a :=
  complRep_positiveCycles a (oldSum_positiveCycles a hB) fun _ _ h =>
    (canonCoef_inr_ne_zero h).2

/-- Before the reduction filter, the representation computes the completion. -/
theorem canonRep_eval (w : Word ι) :
    (canonRep a δ f B hf hV).eval w =
      completionVal (wordRho a) δ ((CentralCoeffs.free k a).wordCoeff f) (oldBasis B)
        (retainedAt a δ f hf (Submodule.span k (Set.range (oldBasis B))))
        (canonCoef a δ f (oldBasis B) (retainedList a δ f (oldBasis B) hf hV)) w := by
  have e : IsNewState (retainedList a δ f (oldBasis B) hf hV).get =
      retainedAt a δ f hf (Submodule.span k (Set.range (oldBasis B))) :=
    funext fun q => propext (isNewState_retainedList hf hV q)
  rw [canonRep, complRep_eval (injective_retainedList hf hV), e]
  intro q p' h
  rw [isNewState_retainedList, ← (retainedList_spec hf hV).2]
  exact (canonCoef_inr_ne_zero h).1

/-- The reduction filter of the representation is the canonical completion. -/
theorem filter_canonRep_eval :
    (LinRep.filter (canonRep a δ f B hf hV)).eval = canonCompletion a δ f (oldBasis B) hf hV := by
  classical
  funext w
  rw [LinRep.eval_filter, canonCompletion, canonRep_eval]

variable (a δ f B) in
/-- **The canonical completion as a group series**: the series of the representation
`Counting.canonRep`, which has positive cycles. -/
noncomputable def canonSeries (hB : ∀ i, (B i).rep.PositiveCycles a) : SeriesField k ι a :=
  (canonRep a δ f B hf hV).seriesOf (canonRep_positiveCycles hf hV hB)

/-- **The canonical completion is a well-defined group series**: the coefficient
function of `Counting.canonSeries` is `Counting.canonCompletion`. -/
theorem wordCoeff_canonSeries (hB : ∀ i, (B i).rep.PositiveCycles a) :
    (CentralCoeffs.free k a).wordCoeff (canonSeries a δ f B hf hV hB) =
      canonCompletion a δ f (oldBasis B) hf hV := by
  rw [canonSeries, LinRep.wordCoeff_seriesOf, filter_canonRep_eval]

end Counting
