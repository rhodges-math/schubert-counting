module

public import SchubertCounting.Paper.CountingChartsRecoverMain

/-!
# One letter of the inverse of the chart (recovery of the chart parameters)

Matrix identities used to remove one factor of the product of the factors of Construction 2.22
from a flag, in the proof that the chart is onto the flags of both orbits with invertible prefix
squares and observations:

* conjugating an upper matrix by the shear of an omitted letter (`isUpper_shear_conj`);
* the row of the inserted letter in the upper orbit (`upperOrbit_row_apply`);
* removing a selected or an omitted letter from the upper description keeps the upper orbit
  of the shorter word once the new pivot entry vanishes (`inUpperOrbit_of_sel`,
  `inUpperOrbit_of_omit`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- Left multiplication by a shear adds a multiple of row `j` to row `i`. -/
theorem shear_mul_entry (i j : Fin n) (x : Q) (M : Matrix (Fin n) (Fin n) Q) (r k : Fin n) :
    (shear i j x * M) r k = M r k + if r = i then x * M j k else 0 := by
  rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h
    exact single_mul_apply_same x r j k M
  · exact single_mul_apply_of_ne x i j r k h M

/-- Right multiplication by a shear adds a multiple of column `i` to column `j`. -/
theorem mul_shear_entry (i j : Fin n) (x : Q) (M : Matrix (Fin n) (Fin n) Q) (r k : Fin n) :
    (M * shear i j x) r k = M r k + if k = j then M r i * x else 0 := by
  rw [shear, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h
    exact mul_single_apply_same x i k r M
  · exact mul_single_apply_of_ne x i j r k h M

/-- The position `i` is below `i + 1`. -/
theorem letterLeft_lt_letterRight (i : Fin (n - 1)) : letterLeft i < letterRight i := by
  simp [letterLeft, letterRight, Fin.lt_def]

/-- **Conjugating by the shear of an omitted letter.** If `b` is upper with vanishing entry at
`(i, i + 1)` and `b_{i+1,i+1} t = t' b_{i,i}`, then `(I - E_{i+1,i}(t')) b (I + E_{i+1,i}(t))` is
upper with the diagonal of `b`. -/
theorem isUpper_shear_conj (i : Fin (n - 1)) {b : Matrix (Fin n) (Fin n) Q} (hb : IsUpper b)
    (hLR : b (letterLeft i) (letterRight i) = 0) {t t' : Q}
    (ht : b (letterRight i) (letterRight i) * t = t' * b (letterLeft i) (letterLeft i)) :
    IsUpper (shear (letterRight i) (letterLeft i) (-t') * b *
        shear (letterRight i) (letterLeft i) t) ∧
      ∀ k, (shear (letterRight i) (letterLeft i) (-t') * b *
        shear (letterRight i) (letterLeft i) t) k k = b k k := by
  have hne := letterLeft_ne_letterRight i
  have hlt := letterLeft_lt_letterRight i
  have e : ∀ r c, (shear (letterRight i) (letterLeft i) (-t') * b *
      shear (letterRight i) (letterLeft i) t) r c = b r c +
        (if r = letterRight i then -t' * b (letterLeft i) c else 0) +
        if c = letterLeft i then (b r (letterRight i) +
          if r = letterRight i then -t' * b (letterLeft i) (letterRight i) else 0) * t
        else 0 := by
    intro r c
    rw [mul_shear_entry, shear_mul_entry, shear_mul_entry]
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [e, hb r c hcr, hLR]
    simp only [mul_zero, ite_self, add_zero]
    split_ifs with h1 h2 h2
    · subst h1 h2
      rw [ht, zero_add, neg_mul, neg_add_cancel]
    · subst h1
      have : c < letterLeft i := by
        simp only [letterLeft, letterRight, Fin.lt_def, Fin.ext_iff] at hcr h2 ⊢
        omega
      rw [hb _ _ this, mul_zero, add_zero, add_zero]
    · subst h2
      rw [hb _ _ (letterRight_lt_of i hcr h1), zero_mul, add_zero, add_zero]
    · simp
  · rw [e]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hne.symm
    · subst h1
      rw [hLR, mul_zero, add_zero, add_zero]
    · subst h2
      rw [hLR, zero_add, zero_mul, add_zero, add_zero]
    · simp

/-- **The row of the inserted letter.** If `a` fixes the positions above `m`, `b₁` is upper and
`M` vanishes below row `m` in column `t`, then the entry of `b₁ P_a M` at `(m, t)` is
`b₁ m m · M (a⁻¹ m) t`. -/
theorem upperOrbit_row_apply {a : Equiv.Perm (Fin n)} {b₁ M : Matrix (Fin n) (Fin n) Q}
    (hb₁ : IsUpper b₁) (m t : Fin n) (ha : ∀ x : Fin n, m < x → a x = x)
    (hM : ∀ x : Fin n, m < x → M x t = 0) :
    (b₁ * permBlock a * M : Matrix (Fin n) (Fin n) Q) m t = b₁ m m * M (a.symm m) t := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [permBlock_mul_apply]
  · intro x _ hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [hb₁ m x h, zero_mul]
    · have hax : a.symm x = x := by rw [Equiv.symm_apply_eq]; exact (ha x h).symm
      rw [permBlock_mul_apply, hax, hM x h, mul_zero]
  · simp

/-- A matrix of `B⁺` factors as `(I + E_{i,i+1}(u)) β` with `β ∈ B⁺` vanishing at `(i, i + 1)`. -/
theorem exists_shear_mul_upper (i : Fin (n - 1)) {β : Matrix (Fin n) (Fin n) Q}
    (hβ : InUpperBorel β) : ∃ (u : Q) (β' : Matrix (Fin n) (Fin n) Q), InUpperBorel β' ∧
      β' (letterLeft i) (letterRight i) = 0 ∧ β = shear (letterLeft i) (letterRight i) u * β' := by
  have hne := letterLeft_ne_letterRight i
  set u : Q := β (letterLeft i) (letterRight i) * ↑(hβ.2 (letterRight i)).unit⁻¹
  refine ⟨u, shear (letterLeft i) (letterRight i) (-u) * β,
    (inUpperBorel_shear (letterLeft_lt_letterRight i) _).mul hβ, ?_, ?_⟩
  · rw [shear_mul_entry, ite_eq_left rfl, neg_mul, mul_assoc, IsUnit.val_inv_mul, mul_one,
      add_neg_cancel]
  · rw [← Matrix.mul_assoc, shear_mul_shear hne, add_neg_cancel, shear_zero, Matrix.one_mul]

/-- **Removing a selected letter.** Let `g ∈ B⁺ P_a B⁺` where `a` carries `i` to `m` and fixes
the positions above `m ≥ i + 1`. If `g' = g (I + E_{i,i+1}(x)) P_{s_i}` vanishes at `(m, i)`, then
`g' ∈ B⁺ P_{a s_i} B⁺`. -/
theorem inUpperOrbit_of_sel (i : Fin (n - 1)) {a : Equiv.Perm (Fin n)} {m : Fin n}
    (ham : a (letterLeft i) = m) (hRm : letterRight i ≤ m) (ha : ∀ x : Fin n, m < x → a x = x)
    {g : Matrix (Fin n) (Fin n) Q} (hg : InUpperOrbit a g) (x : Q)
    (h0 : (g * shear (letterLeft i) (letterRight i) x * permBlock (adjSwap i) :
      Matrix (Fin n) (Fin n) Q) m (letterLeft i) = 0) :
    InUpperOrbit (a * adjSwap i)
      (g * shear (letterLeft i) (letterRight i) x * permBlock (adjSwap i)) := by
  obtain ⟨b₁, β, hb₁, hβ, rfl⟩ := hg
  have hne := letterLeft_ne_letterRight i
  have hlt := letterLeft_lt_letterRight i
  set S : Matrix (Fin n) (Fin n) Q := permBlock (adjSwap i)
  have hSS : S * S = 1 := permBlock_adjSwap_mul_self i
  have hβ' := hβ.mul (inUpperBorel_shear hlt x)
  obtain ⟨u, β'', hβ'', hz, hsplit⟩ := exists_shear_mul_upper i hβ'
  have hγ := inUpperBorel_conj_adjSwap i hβ'' hz
  have hSL : S * shear (letterLeft i) (letterRight i) u * S =
      shear (letterRight i) (letterLeft i) u := by
    rw [permBlock_mul_shear, Matrix.mul_assoc, hSS, Matrix.mul_one, adjSwap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hPa : permBlock (a * adjSwap i) * S = (permBlock a : Matrix (Fin n) (Fin n) Q) := by
    rw [permBlock_mul, mul_assoc, adjSwap, Equiv.swap_mul_self, mul_one]
  have key : b₁ * permBlock a * β * shear (letterLeft i) (letterRight i) x * S =
      b₁ * permBlock (a * adjSwap i) *
        (shear (letterRight i) (letterLeft i) u * (S * β'' * S)) := by
    rw [← hSL, ← hPa]
    have e1 : b₁ * (permBlock (a * adjSwap i) * S) * β * shear (letterLeft i) (letterRight i) x *
        S = b₁ * permBlock (a * adjSwap i) * S * (β * shear (letterLeft i) (letterRight i) x) * S :=
      by simp only [Matrix.mul_assoc]
    rw [e1, hsplit]
    have e2 : S * (S * (β'' * S)) = β'' * S := by rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e2]
  rw [key] at h0 ⊢
  have hram : (a * adjSwap i).symm m = letterRight i := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_right, ham]
  rw [upperOrbit_row_apply hb₁.1 m _ (fun z hz => by
      rw [Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne
        (lt_trans (lt_of_lt_of_le hlt hRm) hz).ne' (lt_of_le_of_lt hRm hz).ne', ha z hz])
      (fun z hz => by
        rw [shear_mul_entry, ite_eq_right (lt_of_le_of_lt hRm hz).ne', add_zero]
        exact hγ.1 _ _ (lt_trans (lt_of_lt_of_le hlt hRm) hz)), hram, shear_mul_entry,
      ite_eq_left rfl, hγ.1 _ _ hlt, zero_add] at h0
  have hu : u = 0 := by
    have h1 := (hb₁.2 m).mul_right_eq_zero.1 h0
    exact (hγ.2 (letterLeft i)).mul_left_eq_zero.1 h1
  rw [hu, shear_zero, Matrix.one_mul]
  exact ⟨b₁, S * β'' * S, hb₁, hγ, rfl⟩

/-- `s_i` exchanges the positions `i, i + 1` and fixes the others. -/
theorem adjSwap_apply_of_ne (i : Fin (n - 1)) {x : Fin n} (h₁ : x ≠ letterLeft i)
    (h₂ : x ≠ letterRight i) : adjSwap i x = x :=
  Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- **Removing an omitted letter.** Let `g ∈ B⁺ P_a B⁺` where `a` carries `i` to `m` and fixes
the positions above `m ≥ i + 1`. If `x` is invertible and `g' = g (I + E_{i+1,i}(x))` vanishes at
`(m, i)`, then `g' ∈ B⁺ P_{a s_i} B⁺`. -/
theorem inUpperOrbit_of_omit (i : Fin (n - 1)) {a : Equiv.Perm (Fin n)} {m : Fin n}
    (ham : a (letterLeft i) = m) (hRm : letterRight i ≤ m) (ha : ∀ x : Fin n, m < x → a x = x)
    {g : Matrix (Fin n) (Fin n) Q} (hg : InUpperOrbit a g) {x : Q} (hx : IsUnit x)
    (h0 : (g * shear (letterRight i) (letterLeft i) x) m (letterLeft i) = 0) :
    InUpperOrbit (a * adjSwap i) (g * shear (letterRight i) (letterLeft i) x) := by
  have hne := letterLeft_ne_letterRight i
  have hlt := letterLeft_lt_letterRight i
  set S : Matrix (Fin n) (Fin n) Q := permBlock (adjSwap i)
  have hSS : S * S = 1 := permBlock_adjSwap_mul_self i
  set xi : Q := ↑hx.unit⁻¹
  set D := S * shear (letterLeft i) (letterRight i) (-xi) * shear (letterRight i) (letterLeft i) x
  have hD : InUpperBorel D := inUpperBorel_swap_shears i hx
  have hfac : shear (letterRight i) (letterLeft i) x =
      shear (letterLeft i) (letterRight i) xi * S * D := by
    simp only [D, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ S S, hSS, Matrix.mul_one, shear_mul_shear hne, add_neg_cancel,
      shear_zero, Matrix.one_mul]
  -- the row `m` of `g` vanishes before `i`
  have hrow : ∀ k : Fin n, k < letterLeft i → g m k = 0 := by
    obtain ⟨b₁, β, hb₁, hβ, rfl⟩ := hg
    intro k hk
    rw [upperOrbit_row_apply hb₁.1 m k ha (fun z hz => hβ.1 _ _ (lt_of_lt_of_le
      (lt_trans hk hlt) (hRm.trans hz.le))), (Equiv.symm_apply_eq a).2 ham.symm, hβ.1 _ _ hk,
      mul_zero]
  set g₀ := g * shear (letterLeft i) (letterRight i) xi * S
  have hg' : g * shear (letterRight i) (letterLeft i) x = g₀ * D := by
    rw [hfac]; simp only [g₀, Matrix.mul_assoc]
  have hcol : ∀ k : Fin n, k < letterLeft i → g₀ m k = 0 := by
    intro k hk
    have hkR : k ≠ letterRight i := (lt_trans hk hlt).ne
    simp only [g₀]
    rw [mul_permBlock_apply, adjSwap_apply_of_ne i hk.ne hkR, mul_shear_entry, ite_eq_right hkR,
      add_zero, hrow k hk]
  have h0' : g₀ m (letterLeft i) = 0 := by
    rw [hg', Matrix.mul_apply, Finset.sum_eq_single (letterLeft i)] at h0
    · exact (hD.2 _).mul_left_eq_zero.1 h0
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hcol k h, zero_mul]
      · rw [hD.1 _ _ h, mul_zero]
    · simp
  obtain ⟨b₁, β, hb₁, hβ, he⟩ := inUpperOrbit_of_sel i ham hRm ha hg xi h0'
  rw [hg']
  exact ⟨b₁, β * D, hb₁, hβ.mul hD, (congrArg (· * D) he).trans (Matrix.mul_assoc _ _ _)⟩

end Counting
