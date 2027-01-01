module

public import SchubertCounting.Paper.CountingFlagSubspaces

/-! # Predecessors of flags along a reduced word (Lemma 4.37)

Replacing the `i`-dimensional subspace of a flag `X E•` by a different subspace, keeping all
other subspaces, gives exactly the flags `X x_i(r) P_{s_i} E•`, `r ∈ D`, each once. Along a
reduced word `τ = s_{i_1} ⋯ s_{i_ℓ}`, these flags lie in the next upper orbit, and every flag
`A P_{τ_(j)} E•` has the unique predecessor `A P_{τ_(j-1)} E•`. Letters and positions are
counted from `0`: the letter `i` exchanges columns `letterLeft i` and `letterRight i`, and the
subspace it changes has dimension `(letterRight i).val`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- The flag `Y E•` differs from `X E•` only in dimension `k`: their subspaces agree in every
other dimension and differ in dimension `k`. -/
def DiffersOnlyIn (X Y : Matrix (Fin n) (Fin n) D) (k : ℕ) : Prop :=
  (∀ m, m ≠ k → flagSubspace Y m = flagSubspace X m) ∧ flagSubspace Y k ≠ flagSubspace X k

/-- Differing only in one dimension is symmetric. -/
theorem DiffersOnlyIn.symm {X Y : Matrix (Fin n) (Fin n) D} {k : ℕ} (h : DiffersOnlyIn X Y k) :
    DiffersOnlyIn Y X k :=
  ⟨fun m hm => (h.1 m hm).symm, fun hk => h.2 hk.symm⟩

/-- Matrices vanishing below the diagonal except possibly at `(i+1, i)`. -/
private def AlmostUpper (i : Fin (n - 1)) (M : Matrix (Fin n) (Fin n) D) : Prop :=
  ∀ a c : Fin n, c < a → ¬(a = letterRight i ∧ c = letterLeft i) → M a c = 0

private theorem letterRight_val (i : Fin (n - 1)) :
    (letterRight i).val = (letterLeft i).val + 1 := rfl

private theorem almostUpper_of_le {i : Fin (n - 1)} {X Xi M : Matrix (Fin n) (Fin n) D}
    (hX : Xi * X = 1)
    (h : ∀ m, m ≠ (letterRight i).val → flagSubspace (X * M) m ≤ flagSubspace X m) :
    AlmostUpper i M := by
  intro a c hca hne
  have hr := letterRight_val i
  by_cases hc : c.val + 1 = (letterRight i).val
  · have hcl : c = letterLeft i := Fin.ext (by omega)
    have har : a.val ≠ (letterRight i).val := fun h => hne ⟨Fin.ext h, hcl⟩
    exact eq_zero_of_flagSubspace_mul_le hX (h a.val har) hca le_rfl
  · exact eq_zero_of_flagSubspace_mul_le hX (h (c.val + 1) hc) (Nat.lt_succ_self _) hca

private theorem le_of_almostUpper {i : Fin (n - 1)} {X M : Matrix (Fin n) (Fin n) D}
    (hM : AlmostUpper i M) (m : ℕ) (hm : m ≠ (letterRight i).val) :
    flagSubspace (X * M) m ≤ flagSubspace X m := by
  refine flagSubspace_mul_le fun a c hc ha => hM a c (by rw [Fin.lt_def]; omega) ?_
  rintro ⟨rfl, rfl⟩
  have := letterRight_val i
  omega

private theorem shear_perm_mul_apply (i : Fin (n - 1)) (t : D) (B : Matrix (Fin n) (Fin n) D)
    (a c : Fin n) :
    (shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B :
      Matrix (Fin n) (Fin n) D) a c =
      B (adjSwap i a) c + if a = letterLeft i then t * B (letterLeft i) c else 0 := by
  rw [Matrix.mul_assoc, shear_mul_apply, permBlock_mul_apply, permBlock_mul_apply, adjSwap,
    Equiv.symm_swap, Equiv.swap_apply_right]

private theorem mul_shear_apply' (A : Matrix (Fin n) (Fin n) D) (l r : Fin n) (x : D)
    (a c : Fin n) : (A * shear l r x) a c = A a c + if c = r then A a l * x else 0 := by
  rw [shear, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  split_ifs with h
  · rw [h]; exact mul_single_apply_same (c := x) l r a A
  · exact mul_single_apply_of_ne (c := x) l r a c h A

private theorem isUnit_shear (l r : Fin n) (h : l ≠ r) (t : D) :
    IsUnit (shear l r t : Matrix (Fin n) (Fin n) D) :=
  ⟨⟨shear l r t, shear l r (-t), by rw [shear_mul_shear h, add_neg_cancel, shear_zero],
    by rw [shear_mul_shear h, neg_add_cancel, shear_zero]⟩, rfl⟩

private theorem isUnit_permBlock' (σ : Equiv.Perm (Fin n)) :
    IsUnit (permBlock σ : Matrix (Fin n) (Fin n) D) :=
  ⟨⟨permBlock σ, permBlock σ⁻¹, by rw [permBlock_mul, mul_inv_cancel, permBlock_one],
    by rw [permBlock_mul, inv_mul_cancel, permBlock_one]⟩, rfl⟩

private theorem almostUpper_shear_perm (i : Fin (n - 1)) (t : D) {B : Matrix (Fin n) (Fin n) D}
    (hB : IsUpper B) :
    AlmostUpper i (shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B) := by
  intro a c hca hne
  have hr := letterRight_val i
  rw [shear_perm_mul_apply]
  by_cases hal : a = letterLeft i
  · subst hal
    rw [adjSwap, Equiv.swap_apply_left, ite_eq_left rfl, hB _ _ hca, hB _ _ (by
      rw [Fin.lt_def] at hca ⊢; omega), mul_zero, add_zero]
  · rw [ite_eq_right hal, add_zero]
    by_cases har : a = letterRight i
    · subst har
      rw [adjSwap, Equiv.swap_apply_right]
      have hcl : c ≠ letterLeft i := fun h => hne ⟨rfl, h⟩
      exact hB _ _ (by rw [Fin.lt_def] at hca ⊢; have := Fin.val_ne_of_ne hcl; omega)
    · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hal har]
      exact hB _ _ hca

private theorem almostUpper_perm_shear (i : Fin (n - 1)) (t : D) {B : Matrix (Fin n) (Fin n) D}
    (hB : IsUpper B) :
    AlmostUpper i (B * permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) t) := by
  intro a c hca hne
  have hr := letterRight_val i
  rw [mul_shear_apply', mul_permBlock_apply, mul_permBlock_apply]
  by_cases hcr : c = letterRight i
  · subst hcr
    rw [ite_eq_left rfl, adjSwap, Equiv.swap_apply_right, Equiv.swap_apply_left,
      hB _ _ (by rw [Fin.lt_def] at hca ⊢; omega), hB _ _ hca, zero_mul, add_zero]
  · rw [ite_eq_right hcr, add_zero]
    by_cases hcl : c = letterLeft i
    · subst hcl
      rw [adjSwap, Equiv.swap_apply_left]
      have har : a ≠ letterRight i := fun h => hne ⟨h, rfl⟩
      exact hB _ _ (by rw [Fin.lt_def] at hca ⊢; have := Fin.val_ne_of_ne har; omega)
    · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hcl hcr]
      exact hB _ _ hca

/-- Right multiplication by `x_i(t) P_{s_i}` changes exactly the subspace of dimension `i`. -/
theorem differsOnlyIn_shear_perm (i : Fin (n - 1)) {X Y : Matrix (Fin n) (Fin n) D}
    (hX : IsUnit X) (t : D)
    (h : SameFlag (X * shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i)) Y) :
    DiffersOnlyIn X Y (letterRight i).val := by
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨Bi, hBi, hBiB, hBBi⟩ := hB.exists_inv
  have hlr := letterLeft_ne_letterRight i
  set M := shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B
  have hY : X * shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B = X * M := by
    simp only [M, Matrix.mul_assoc]
  have hX' : X = X * M * (Bi * permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t))
      := by
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B, hBBi, Matrix.one_mul, ← Matrix.mul_assoc (permBlock _),
      permBlock_adjSwap_mul_self, Matrix.one_mul, shear_mul_shear hlr, add_neg_cancel,
      shear_zero, Matrix.mul_one]
  rw [hY]
  have hoff : ∀ m, m ≠ (letterRight i).val → flagSubspace (X * M) m = flagSubspace X m := by
    intro m hm
    refine le_antisymm (le_of_almostUpper (almostUpper_shear_perm i t hB.1) m hm) ?_
    conv_lhs => rw [hX']
    exact le_of_almostUpper (almostUpper_perm_shear i (-t) hBi.1) m hm
  refine ⟨hoff, fun hk => ?_⟩
  have hMu : IsUnit M := ((isUnit_shear _ _ hlr t).mul (isUnit_permBlock' _)).mul
    ⟨⟨B, Bi, hBBi, hBiB⟩, rfl⟩
  have hall : ∀ m, flagSubspace (X * M) m = flagSubspace X m := fun m => by
    by_cases hm : m = (letterRight i).val
    · rw [hm, hk]
    · exact hoff m hm
  obtain ⟨C, hC, hXC⟩ := (sameFlag_iff_flagSubspace_eq hX (hX.mul hMu)).mpr hall
  obtain ⟨u, rfl⟩ := hX
  have hMC : M = C := by
    have := congrArg (fun Z => (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ).val * Z) hXC
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this
  have hrl := congrFun (congrFun hMC (letterRight i)) (letterLeft i)
  have hMrl : M (letterRight i) (letterLeft i) = B (letterLeft i) (letterLeft i) := by
    change (shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B :
      Matrix (Fin n) (Fin n) D) _ _ = _
    rw [shear_perm_mul_apply, adjSwap, Equiv.swap_apply_right, ite_eq_right hlr.symm, add_zero]
  rw [hC.1 _ _ (letterLeft_lt_letterRight i), hMrl] at hrl
  exact (hB.2 _).ne_zero hrl

/-- Every flag differing from `X E•` only in dimension `i` is `X x_i(t) P_{s_i} E•` for some
`t ∈ D`. -/
theorem exists_shear_perm_of_differsOnlyIn (i : Fin (n - 1)) {X Y : Matrix (Fin n) (Fin n) D}
    (hX : IsUnit X) (hY : IsUnit Y) (h : DiffersOnlyIn X Y (letterRight i).val) :
    ∃ t : D, SameFlag (X * shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i)) Y := by
  have hlr := letterLeft_ne_letterRight i
  have hlt := letterLeft_lt_letterRight i
  have hr := letterRight_val i
  obtain ⟨u, rfl⟩ := hX
  set Ui : Matrix (Fin n) (Fin n) D := (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ).val
  set M := Ui * Y
  have hYM : Y = u * M := by
    simp only [M, Ui, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hMu : IsUnit M := (Units.isUnit u⁻¹).mul hY
  have hM : AlmostUpper i M := almostUpper_of_le (Units.inv_mul u) fun m hm => by
    rw [← hYM, h.1 m hm]
  have hrl : M (letterRight i) (letterLeft i) ≠ 0 := by
    intro h0
    have hup : IsUpper M := fun a c hca => by
      by_cases hac : a = letterRight i ∧ c = letterLeft i
      · rw [hac.1, hac.2]; exact h0
      · exact hM a c hca hac
    refine h.2 ?_
    exact SameFlag.flagSubspace_eq ⟨M, inUpperBorel_of_upper_unit hMu hup, hYM⟩ _
  set t := M (letterLeft i) (letterLeft i) * (M (letterRight i) (letterLeft i))⁻¹
  set b := permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t) * M
  have hb_apply (a c : Fin n) : b a c = M (adjSwap i a) c +
      if adjSwap i a = letterLeft i then -t * M (letterRight i) c else 0 := by
    change (permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t) * M :
      Matrix (Fin n) (Fin n) D) a c = _
    rw [Matrix.mul_assoc, permBlock_mul_apply, adjSwap, Equiv.symm_swap, shear_mul_apply]
  have hbup : IsUpper b := by
    intro a c hca
    rw [hb_apply]
    by_cases hal : a = letterLeft i
    · subst hal
      rw [adjSwap, Equiv.swap_apply_left, ite_eq_right hlr.symm, add_zero]
      exact hM _ _ (lt_trans hca hlt) fun hh => (lt_irrefl _) (hh.2 ▸ hca)
    · by_cases har : a = letterRight i
      · subst har
        rw [adjSwap, Equiv.swap_apply_right, ite_eq_left rfl]
        by_cases hcl : c = letterLeft i
        · subst hcl
          rw [neg_mul, mul_assoc, inv_mul_cancel₀ hrl, mul_one, add_neg_cancel]
        · have hcl' : c < letterLeft i := by
            rw [Fin.lt_def] at hca ⊢; have := Fin.val_ne_of_ne hcl; omega
          rw [hM _ _ hcl' fun hh => hlr hh.1, hM _ _ hca fun hh => hcl hh.2, mul_zero,
            add_zero]
      · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hal har, ite_eq_right hal, add_zero]
        exact hM _ _ hca fun hh => har hh.1
  have hbu : IsUnit b := ((isUnit_permBlock' _).mul (isUnit_shear _ _ hlr _)).mul hMu
  refine ⟨t, b, inUpperBorel_of_upper_unit hbu hbup, ?_⟩
  rw [hYM]
  simp only [b, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permBlock _), permBlock_adjSwap_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (shear _ _ _), shear_mul_shear hlr, add_neg_cancel, shear_zero,
    Matrix.one_mul]

/-- The flags `X x_i(t) P_{s_i} E•` are distinct for distinct `t`. -/
theorem eq_of_sameFlag_shear_perm (i : Fin (n - 1)) {X : Matrix (Fin n) (Fin n) D}
    (hX : IsUnit X) {t t' : D}
    (h : SameFlag (X * shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i))
      (X * shear (letterLeft i) (letterRight i) t' * permBlock (adjSwap i))) : t = t' := by
  have hlr := letterLeft_ne_letterRight i
  obtain ⟨B, hB, hBe⟩ := h
  obtain ⟨u, rfl⟩ := hX
  have he : shear (letterLeft i) (letterRight i) t' * permBlock (adjSwap i) * 1 =
      shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * B := by
    have := congrArg (fun Z => (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ).val * Z) hBe
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] using this
  have hrl := congrFun (congrFun he (letterRight i)) (letterLeft i)
  have hll := congrFun (congrFun he (letterLeft i)) (letterLeft i)
  rw [shear_perm_mul_apply, shear_perm_mul_apply, adjSwap, Equiv.swap_apply_right,
    ite_eq_right hlr.symm, ite_eq_right hlr.symm, add_zero, add_zero, Matrix.one_apply_eq] at hrl
  rw [shear_perm_mul_apply, shear_perm_mul_apply, adjSwap, Equiv.swap_apply_left,
    ite_eq_left rfl, ite_eq_left rfl, Matrix.one_apply_eq, Matrix.one_apply_ne hlr.symm,
    hB.1 _ _ (letterLeft_lt_letterRight i), ← hrl, zero_add, zero_add, mul_one, mul_one] at hll
  exact hll.symm

private theorem prefix_ascent (hred : (cs).IsReduced word) (j : Fin word.length) :
    wordPerm (word.take j.val) (letterLeft word[j.val]) <
      wordPerm (word.take j.val) (letterRight word[j.val]) := by
  have htake : word.take (j.val + 1) = word.take j.val ++ [word[j.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some]
  have hnd : ¬(cs).IsRightDescent ((cs).wordProd (word.take j.val)) word[j.val] := by
    rw [(cs).not_isRightDescent_iff, (hred.take j.val).eq]
    have h := (hred.take (j.val + 1)).eq
    rw [htake, (cs).wordProd_append, (cs).wordProd_singleton, List.length_append,
      List.length_singleton] at h
    exact h
  rw [wordProd_eq_wordPerm, isRightDescent_iff_letters] at hnd
  have hne : wordPerm (word.take j.val) (letterLeft word[j.val]) ≠
      wordPerm (word.take j.val) (letterRight word[j.val]) :=
    fun h => letterLeft_ne_letterRight _ ((wordPerm _).injective h)
  exact lt_of_le_of_ne (not_lt.mp hnd) hne

private theorem wordPerm_take_succ (j : Fin word.length) :
    wordPerm (word.take (j.val + 1)) = wordPerm (word.take j.val) * adjSwap word[j.val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some, wordPerm_append,
    wordPerm_singleton]

/-- **Lemma 4.37(i).** Let `τ = s_{i_1} ⋯ s_{i_ℓ}` be a reduced word and let `X E•` lie in
`B⁺P_{τ_(j)}E•` (positions counted from `0`, so the next letter is `word[j]`). The flags obtained
by replacing the subspace of `X E•` of dimension `i_{j+1}` by a different subspace, keeping all
other subspaces, are precisely the flags `X x_{i_{j+1}}(r) P_{s_{i_{j+1}}} E•`, `r ∈ D`, each
occurring exactly once, and all of them lie in `B⁺P_{τ_(j+1)}E•`. -/
theorem predecessor_replacements (hred : (cs).IsReduced word) (j : Fin word.length)
    {X : Matrix (Fin n) (Fin n) D} (hX : InUpperOrbit (wordPerm (word.take j.val)) X) :
    (∀ Y, IsUnit Y → (DiffersOnlyIn X Y (letterRight word[j.val]).val ↔
      ∃ r : D, SameFlag (X * shear (letterLeft word[j.val]) (letterRight word[j.val]) r *
        permBlock (adjSwap word[j.val])) Y)) ∧
    (∀ r r' : D, SameFlag
      (X * shear (letterLeft word[j.val]) (letterRight word[j.val]) r *
        permBlock (adjSwap word[j.val]))
      (X * shear (letterLeft word[j.val]) (letterRight word[j.val]) r' *
        permBlock (adjSwap word[j.val])) → r = r') ∧
    ∀ r : D, InUpperOrbit (wordPerm (word.take (j.val + 1)))
      (X * shear (letterLeft word[j.val]) (letterRight word[j.val]) r *
        permBlock (adjSwap word[j.val])) := by
  have hXu := hX.isUnit
  refine ⟨fun Y hY => ⟨exists_shear_perm_of_differsOnlyIn _ hXu hY,
    fun ⟨r, hr⟩ => differsOnlyIn_shear_perm _ hXu r hr⟩,
    fun r r' => eq_of_sameFlag_shear_perm _ hXu, fun r => ?_⟩
  set ρ := wordPerm (word.take j.val)
  set i := word[j.val]
  have hlr := letterLeft_ne_letterRight i
  obtain ⟨C, C', hC, hC', hXe⟩ := hX
  have hCρ : InUpperOrbit ρ (C * permBlock ρ) := ⟨C, 1, hC, inUpperBorel_one, by rw [mul_one]⟩
  have hd : DiffersOnlyIn (C * permBlock ρ)
      (X * shear (letterLeft i) (letterRight i) r * permBlock (adjSwap i)) (letterRight i).val := by
    have h0 := differsOnlyIn_shear_perm i hXu r ⟨1, inUpperBorel_one, (Matrix.mul_one _).symm⟩
    have hsub (m : ℕ) : flagSubspace X m = flagSubspace (C * permBlock ρ) m :=
      SameFlag.flagSubspace_eq ⟨C', hC', hXe⟩ m
    exact ⟨fun m hm => (h0.1 m hm).trans (hsub m), fun hk => h0.2 (hk.trans (hsub _).symm)⟩
  obtain ⟨t, ht⟩ := exists_shear_perm_of_differsOnlyIn i hCρ.isUnit
    ((hXu.mul (isUnit_shear _ _ hlr r)).mul (isUnit_permBlock' _)) hd
  refine InUpperOrbit.of_sameFlag ?_ ht
  rw [wordPerm_take_succ]
  refine ⟨C * shear (ρ (letterLeft i)) (ρ (letterRight i)) t, 1,
    hC.mul (inUpperBorel_shear (prefix_ascent hred j) t), inUpperBorel_one, ?_⟩
  simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [← Matrix.mul_assoc (permBlock ρ), permBlock_mul_shear, Matrix.mul_assoc, permBlock_mul]

/-- The flag `Y E• ∈ B⁺P_{τ_(j)}E•` is a predecessor at step `j` (positions counted from `0`) of
the flag `Z E• ∈ B⁺P_{τ_(j+1)}E•`: the two flags differ only in dimension `i_{j+1}`. -/
def IsPredecessor (word : List (Fin (n - 1))) (j : Fin word.length)
    (Y Z : Matrix (Fin n) (Fin n) D) : Prop :=
  InUpperOrbit (wordPerm (word.take j.val)) Y ∧
    InUpperOrbit (wordPerm (word.take (j.val + 1))) Z ∧
    DiffersOnlyIn Z Y (letterRight word[j.val]).val

/-- **Lemma 4.37(ii).** Along a reduced word, every flag `A P_{τ_(j+1)} E•` with `A ∈ B⁺` has a
unique predecessor in `B⁺P_{τ_(j)}E•`, namely `A P_{τ_(j)} E•`. -/
theorem predecessor_unique (hred : (cs).IsReduced word) (j : Fin word.length)
    {A : Matrix (Fin n) (Fin n) D} (hA : InUpperBorel A) :
    IsPredecessor word j (A * permBlock (wordPerm (word.take j.val)))
      (A * permBlock (wordPerm (word.take (j.val + 1)))) ∧
    ∀ Y, IsPredecessor word j Y (A * permBlock (wordPerm (word.take (j.val + 1)))) →
      SameFlag (A * permBlock (wordPerm (word.take j.val))) Y := by
  set ρ := wordPerm (word.take j.val)
  set i := word[j.val]
  have hlr := letterLeft_ne_letterRight i
  have hρ : InUpperOrbit ρ (A * permBlock ρ) := ⟨A, 1, hA, inUpperBorel_one, by rw [mul_one]⟩
  have hρs : InUpperOrbit (wordPerm (word.take (j.val + 1)))
      (A * permBlock (wordPerm (word.take (j.val + 1)))) :=
    ⟨A, 1, hA, inUpperBorel_one, by rw [mul_one]⟩
  have hdiff : DiffersOnlyIn (A * permBlock ρ) (A * permBlock (wordPerm (word.take (j.val + 1))))
      (letterRight i).val := by
    refine differsOnlyIn_shear_perm i hρ.isUnit 0 ⟨1, inUpperBorel_one, ?_⟩
    rw [shear_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, permBlock_mul,
      wordPerm_take_succ]
  refine ⟨⟨hρ, hρs, hdiff.symm⟩, ?_⟩
  rintro Y ⟨hY, -, hYd⟩
  have hoff (m : ℕ) (hm : m ≠ (letterRight i).val) :
      flagSubspace Y m = flagSubspace (A * permBlock ρ) m :=
    (hYd.1 m hm).trans (hdiff.1 m hm)
  by_cases hk :
      flagSubspace Y (letterRight i).val = flagSubspace (A * permBlock ρ) (letterRight i).val
  · refine (sameFlag_iff_flagSubspace_eq hρ.isUnit hY.isUnit).mpr fun m => ?_
    by_cases hm : m = (letterRight i).val
    · rw [hm, hk]
    · exact hoff m hm
  · exfalso
    obtain ⟨t, ht⟩ := exists_shear_perm_of_differsOnlyIn i hρ.isUnit hY.isUnit ⟨hoff, hk⟩
    have h1 := ((predecessor_replacements hred j hρ).2.2 t).of_sameFlag ht
    have he := upperOrbit_perm_eq hY h1
    rw [wordPerm_take_succ] at he
    have h2 : adjSwap i = 1 := (mul_left_cancel (a := ρ) (by rw [mul_one]; exact he.symm))
    have h3 := congrArg (fun σ : Equiv.Perm (Fin n) => σ (letterLeft i)) h2
    simp only [adjSwap, Equiv.swap_apply_left, Equiv.Perm.one_apply] at h3
    exact hlr h3.symm

end Counting
