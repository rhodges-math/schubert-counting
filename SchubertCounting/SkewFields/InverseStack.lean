module

public import SchubertCounting.SkewFields.ProductCanon

/-! # The stack recursion

Let `N_ℓ` be the transitions of a linear representation whose nonempty closed walks have group
product greater than the identity. A *return at top `h`* (`h` a letter, or `*` for the empty
stack) is a path that starts with top `h` and returns to the same stack without removing `h`.
Splitting a return at its last excursion gives the recursion
`C_h = I + ∑_{ℓ ≠ h⁻¹} C_h N_ℓ C_ℓ N_{ℓ⁻¹}` for the return sums.

* `SkewFields.LinRep.stackIter`: the simultaneous iteration from zero.
* `SkewFields.LinRep.ret_of_stackIter`: a nonzero entry `(C_h)_{ij}` comes from a walk from `i`
  to `j` with identity product.
* `SkewFields.LinRep.stackMat`: the iterate after `r₀²` steps; it solves the recursion
  (`SkewFields.LinRep.stackStep_stackMat`). The increments vanish from step `r₀²` on, since an
  increment at depth `t` gives a chain of `t` returns, each nested in the previous one, whose
  pairs of initial and final states are distinct (`SkewFields.LinRep.Nest`): equal pairs would
  give closed walks with products multiplying to the identity.

Cost: `r₀²` iterations, each with `(1 + |𝒜|) |𝒜|` products of four `r₀ × r₀` matrices.
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {K ι σ : Type*} [Field K] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ]
  (R : LinRep K (ι × Bool) σ)

/-- One step of the stack recursion: `C_h ↦ I + ∑_{ℓ ≠ h⁻¹} C_h N_ℓ C_ℓ N_{ℓ⁻¹}`. -/
def stackStep (C : Option (ι × Bool) → Matrix σ σ K) (h : Option (ι × Bool)) : Matrix σ σ K :=
  1 + ∑ ℓ ∈ Finset.univ.filter (fun ℓ => h ≠ some (letterInv ℓ)),
    C h * R.trans ℓ * C (some ℓ) * R.trans (letterInv ℓ)

/-- The simultaneous iteration of the stack recursion from zero. -/
def stackIter : ℕ → Option (ι × Bool) → Matrix σ σ K
  | 0 => fun _ => 0
  | t + 1 => R.stackStep (stackIter t)

/-- The increment of the iteration at step `t`. -/
def stackDiff (t : ℕ) (h : Option (ι × Bool)) : Matrix σ σ K :=
  R.stackIter (t + 1) h - R.stackIter t h

/-- **The return sums**: the iterate after `r₀²` steps. -/
def stackMat : Option (ι × Bool) → Matrix σ σ K := R.stackIter (Fintype.card (σ × σ))

/-- The increment of the stack recursion at step `t + 1`, in terms of the increments at step `t`. -/
theorem stackDiff_succ (t : ℕ) (h : Option (ι × Bool)) :
    R.stackDiff (t + 1) h = ∑ ℓ ∈ Finset.univ.filter (fun ℓ => h ≠ some (letterInv ℓ)),
      (R.stackDiff t h * R.trans ℓ * R.stackIter (t + 1) (some ℓ) * R.trans (letterInv ℓ) +
        R.stackIter t h * R.trans ℓ * R.stackDiff t (some ℓ) * R.trans (letterInv ℓ)) := by
  have e₁ : R.stackIter (t + 1 + 1) h = R.stackStep (R.stackIter (t + 1)) h := rfl
  have e₂ : R.stackIter (t + 1) h = R.stackStep (R.stackIter t) h := rfl
  simp only [stackDiff]
  conv_lhs => rw [e₁, e₂, stackStep, stackStep, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [sub_mul, mul_sub]
  abel

omit [DecidableEq ι] [Fintype ι] [DecidableEq σ] in
/-- A nonzero entry of a product comes from nonzero entries of the factors. -/
theorem exists_of_mul_ne_zero {A B : Matrix σ σ K} {i j : σ}
    (h : (A * B) i j ≠ 0) : ∃ a, A i a ≠ 0 ∧ B a j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

omit [DecidableEq ι] [Fintype ι] [DecidableEq σ] in
/-- A nonzero entry of a product of four matrices comes from nonzero entries of the factors. -/
theorem exists_of_mul4_ne_zero {A B C D : Matrix σ σ K} {i j : σ}
    (h : (A * B * C * D) i j ≠ 0) :
    ∃ a b c, A i a ≠ 0 ∧ B a b ≠ 0 ∧ C b c ≠ 0 ∧ D c j ≠ 0 := by
  obtain ⟨c, h₁, h₄⟩ := exists_of_mul_ne_zero h
  obtain ⟨b, h₂, h₃⟩ := exists_of_mul_ne_zero h₁
  obtain ⟨a, h₅, h₆⟩ := exists_of_mul_ne_zero h₂
  exact ⟨a, b, c, h₅, h₆, h₃, h₄⟩

omit [Fintype σ] [DecidableEq σ] in
/-- A nonzero entry of a finite sum comes from a nonzero entry of a summand. -/
theorem exists_of_stackSum_ne_zero {h : Option (ι × Bool)} {i j : σ}
    {F : ι × Bool → Matrix σ σ K}
    (hs : (∑ ℓ ∈ Finset.univ.filter (fun ℓ => h ≠ some (letterInv ℓ)), F ℓ) i j ≠ 0) :
    ∃ ℓ, h ≠ some (letterInv ℓ) ∧ F ℓ i j ≠ 0 := by
  rw [Matrix.sum_apply] at hs
  obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨ℓ, (Finset.mem_filter.mp hℓ).2, hne⟩

omit [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- A letter, a word of identity product and the inverse letter have identity product. -/
theorem mk_loop (ℓ : ι × Bool) (W : Word ι) (hW : FreeGroup.mk W = 1) :
    FreeGroup.mk (ℓ :: W ++ [letterInv ℓ]) = 1 := by
  rw [List.cons_append, ← List.singleton_append, ← mul_mk, ← mul_mk, hW, one_mul,
    mk_letterInv, mul_inv_cancel]

/-- A nonzero entry `(C_h)_{ij}` of an iterate comes from a walk from `i` to `j` with identity
product. -/
theorem ret_of_stackIter {t : ℕ} {h : Option (ι × Bool)} {i j : σ}
    (hne : R.stackIter t h i j ≠ 0) : ∃ W : Word ι, LWalk R.Edge i W j ∧ FreeGroup.mk W = 1 := by
  induction t generalizing h i j with
  | zero => exact absurd rfl hne
  | succ t ih =>
    change (R.stackStep (R.stackIter t) h) i j ≠ 0 at hne
    rw [stackStep, Matrix.add_apply] at hne
    by_cases hij : (1 : Matrix σ σ K) i j = 0
    · rw [hij, zero_add] at hne
      obtain ⟨ℓ, -, hℓ⟩ := exists_of_stackSum_ne_zero hne
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄⟩ := exists_of_mul4_ne_zero hℓ
      obtain ⟨W₂, w₂, m₂⟩ := ih h₁
      obtain ⟨W₁, w₁, m₁⟩ := ih h₃
      refine ⟨W₂ ++ (ℓ :: W₁ ++ [letterInv ℓ]), w₂.append ?_, ?_⟩
      · exact .cons h₂ (w₁.append (.singleton h₄))
      · rw [← mul_mk, m₂, one_mul, mk_loop ℓ W₁ m₁]
    · by_cases e : i = j
      · subst e; exact ⟨[], .nil _, rfl⟩
      · exact absurd (one_apply_ne e) hij

variable [LinearOrder ι]

/-- Nesting of returns, on pairs of initial and final states: `x` is nested in `y` if there are
walks `P` from `y.1` to `x.1` and `Q` from `x.2` to `y.2`, not both empty, with `[P][Q] = 1`. -/
def Nest (x y : σ × σ) : Prop :=
  ∃ P Q : Word ι, LWalk R.Edge y.1 P x.1 ∧ LWalk R.Edge x.2 Q y.2 ∧ P ++ Q ≠ [] ∧
    FreeGroup.mk P * FreeGroup.mk Q = 1

omit [Fintype σ] [DecidableEq σ] [Fintype ι] [LinearOrder ι] [DecidableEq ι] in
/-- Nesting of returns is transitive. -/
theorem Nest.trans {x y z : σ × σ} (h₁ : R.Nest x y) (h₂ : R.Nest y z) : R.Nest x z := by
  obtain ⟨P₁, Q₁, p₁, q₁, n₁, m₁⟩ := h₁
  obtain ⟨P₂, Q₂, p₂, q₂, n₂, m₂⟩ := h₂
  refine ⟨P₂ ++ P₁, Q₁ ++ Q₂, p₂.append p₁, q₁.append q₂, ?_, ?_⟩
  · intro e
    simp only [List.append_assoc, List.append_eq_nil_iff] at e
    exact n₁ (by simp [e.2.1, e.2.2.1])
  · rw [← mul_mk, ← mul_mk, mul_assoc, ← mul_assoc (FreeGroup.mk P₁), m₁, one_mul, m₂]

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
/-- With positive cycles, no pair is nested in itself. -/
theorem Nest.irrefl {a : ι → ℤ} (hc : R.PositiveCycles a) (x : σ × σ) : ¬R.Nest x x := by
  rintro ⟨P, Q, p, q, n, m⟩
  have hm : CostGroup.ofFreeGroup a (FreeGroup.mk P) *
      CostGroup.ofFreeGroup a (FreeGroup.mk Q) = 1 := by
    rw [← _root_.map_mul, m, _root_.map_one]
  by_cases hP : P = []
  · subst hP
    have hQ : Q ≠ [] := by simpa using n
    have := hc _ Q hQ q
    rw [show FreeGroup.mk ([] : Word ι) = 1 from rfl, _root_.map_one, one_mul] at hm
    exact absurd hm (ne_of_gt this)
  · have h₁ := hc _ P hP p
    have h₂ : 1 ≤ CostGroup.ofFreeGroup a (FreeGroup.mk Q) := by
      by_cases hQ : Q = []
      · subst hQ
        exact le_of_eq (by rw [show FreeGroup.mk ([] : Word ι) = 1 from rfl, _root_.map_one])
      · exact le_of_lt (hc _ Q hQ q)
    exact absurd hm (ne_of_gt (lt_of_lt_of_le h₁ (le_mul_of_one_le_right' h₂)))

open Classical in
/-- The pairs nested in `y`. -/
noncomputable def nestSet (y : σ × σ) : Finset (σ × σ) := Finset.univ.filter fun x => R.Nest x y

omit [DecidableEq σ] [DecidableEq ι] in
/-- With positive cycles, pairs nested in `y` have fewer nested pairs than `y`. -/
theorem card_nestSet_lt {a : ι → ℤ} (hc : R.PositiveCycles a) {x y : σ × σ}
    (h : R.Nest x y) : (R.nestSet x).card < (R.nestSet y).card := by
  classical
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact Nest.trans R hz h
  · have : x ∈ R.nestSet x := hsub (by simp [nestSet, h])
    simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Nest.irrefl R hc x this

omit [DecidableEq σ] [DecidableEq ι] in
/-- With positive cycles, the pairs nested in `y` do not exhaust all pairs. -/
theorem card_nestSet_lt_card {a : ι → ℤ} (hc : R.PositiveCycles a) (y : σ × σ) :
    (R.nestSet y).card < Fintype.card (σ × σ) := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have : y ∈ R.nestSet y := hsub (Finset.mem_univ y)
  simp only [nestSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact Nest.irrefl R hc y this

/-- An increment at step `t` gives a chain of `t` nested returns. -/
theorem le_card_of_stackDiff {a : ι → ℤ} (hc : R.PositiveCycles a) {t : ℕ}
    {h : Option (ι × Bool)} {i j : σ} (hne : R.stackDiff t h i j ≠ 0) :
    t ≤ (R.nestSet (i, j)).card := by
  induction t generalizing h i j with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [stackDiff_succ] at hne
    obtain ⟨ℓ, -, hℓ⟩ := exists_of_stackSum_ne_zero hne
    rw [Matrix.add_apply] at hℓ
    by_cases h₁ : (R.stackDiff t h * R.trans ℓ * R.stackIter (t + 1) (some ℓ) *
        R.trans (letterInv ℓ)) i j = 0
    · rw [h₁, zero_add] at hℓ
      obtain ⟨a', b, c, e₁, e₂, e₃, e₄⟩ := exists_of_mul4_ne_zero hℓ
      obtain ⟨W, w, m⟩ := R.ret_of_stackIter e₁
      have hn : R.Nest (b, c) (i, j) := ⟨W ++ [ℓ], [letterInv ℓ],
        w.append (.singleton e₂), .singleton e₄, by simp, by
          rw [← mul_mk, m, one_mul, mul_mk, List.singleton_append]
          exact mk_loop ℓ [] rfl⟩
      exact Nat.succ_le_of_lt ((ih e₃).trans_lt (R.card_nestSet_lt hc hn))
    · obtain ⟨a', b, c, e₁, e₂, e₃, e₄⟩ := exists_of_mul4_ne_zero h₁
      obtain ⟨W, w, m⟩ := R.ret_of_stackIter e₃
      have hn : R.Nest (i, a') (i, j) := ⟨[], ℓ :: W ++ [letterInv ℓ], .nil _,
        .cons e₂ (w.append (.singleton e₄)), by simp, by
          rw [mk_loop ℓ W m]; rfl⟩
      exact Nat.succ_le_of_lt ((ih e₁).trans_lt (R.card_nestSet_lt hc hn))

/-- With positive cycles, `stackMat` solves the stack recursion. -/
theorem stackStep_stackMat {a : ι → ℤ} (hc : R.PositiveCycles a) :
    R.stackStep R.stackMat = R.stackMat := by
  funext h
  ext i j
  have : R.stackDiff (Fintype.card (σ × σ)) h i j = 0 := by
    by_contra hne
    exact absurd (R.le_card_of_stackDiff hc hne) (not_le.mpr (R.card_nestSet_lt_card hc _))
  rw [stackDiff, Matrix.sub_apply, sub_eq_zero] at this
  exact this

end LinRep

end SkewFields
