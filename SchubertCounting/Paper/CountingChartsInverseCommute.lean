module

public import SchubertCounting.Paper.CountingChartsInverseFactor

/-!
# Moving the upper factor of a lower representative (recovery of the chart parameters)

Two lower representatives `X P_y` and `X₀ P_y` of one flag differ by `b ∈ B⁺` with `P_y b P_y⁻¹`
lower unitriangular. Such a `b` moves to the right through the product of the factors of
Construction 2.22 of a word read by the backwards scan ending at `y`, keeping the same shape for the
starting permutation (`upper_mul_factorProd_scan`). At a selected letter the entry of `b` at
`(i, i + 1)` vanishes because the scan selects exactly at a descent; at an omitted letter it
vanishes because the scan omits exactly at an ascent. This lets the induction of the recovery of the
chart parameters replace the shorter flag by the shorter product of the chart.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The entries of `b` with `P_e b = N P_e` are the entries of `N` at the permuted positions. -/
theorem entry_of_permBlock_mul_eq {e : Equiv.Perm (Fin n)} {b N : Matrix (Fin n) (Fin n) Q}
    (h : permBlock e * b = N * permBlock e) (r c : Fin n) : b r c = N (e r) (e c) := by
  have := congrFun (congrFun h (e r)) c
  rwa [permBlock_mul_apply, mul_permBlock_apply, Equiv.symm_apply_apply] at this

/-- **One letter of the commutation.** If `b` is upper with `P_e b = N P_e`, `N` lower
unitriangular, where `e` is the permutation after the scan step at `s_i` from `st`, then `b` moves
through the factor of `s_i` to a matrix of the same shape for `st`. -/
theorem upper_mul_factor_step (i : Fin (n - 1)) (st : Equiv.Perm (Fin n)) (x : Q)
    {b N : Matrix (Fin n) (Fin n) Q} (hb : IsUpper b) (hN : IsLowerUni N)
    (h : permBlock (scanStep i (st, ([] : List Bool))).1 * b =
      N * permBlock (scanStep i (st, ([] : List Bool))).1) :
    ∃ b₁ N₁ : Matrix (Fin n) (Fin n) Q, IsUpper b₁ ∧ IsLowerUni N₁ ∧
      permBlock st * b₁ = N₁ * permBlock st ∧
      b * factor i (scanStep i (st, ([] : List Bool))).2.head! x =
        factor i (scanStep i (st, ([] : List Bool))).2.head! x * b₁ := by
  have hne := letterLeft_ne_letterRight i
  have hdiag : ∀ k, b k k = 1 := fun k => by rw [entry_of_permBlock_mul_eq h, hN.2]
  have hS : (permBlock (adjSwap i) * permBlock (adjSwap i) : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_adjSwap_mul_self i
  by_cases hsel : st (letterRight i) < st (letterLeft i)
  · have hstep : scanStep i (st, ([] : List Bool)) = (st * adjSwap i, [true]) := by
      simp [scanStep, hsel]
    rw [hstep] at h ⊢
    simp only at h
    have hz : b (letterLeft i) (letterRight i) = 0 := by
      rw [entry_of_permBlock_mul_eq h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hN.1 _ _ hsel
    refine ⟨permBlock (adjSwap i) * b * permBlock (adjSwap i), N,
      (inUpperBorel_conj_adjSwap i ⟨hb, fun k => by rw [hdiag]; exact isUnit_one⟩ hz).1, hN,
      ?_, ?_⟩
    · simp only [← Matrix.mul_assoc]
      rw [permBlock_mul, h, Matrix.mul_assoc, permBlock_mul, mul_assoc st, adjSwap,
        Equiv.swap_mul_self, mul_one]
    · simp only [List.head!_cons, factor, ite_true, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  · have hstep : scanStep i (st, ([] : List Bool)) = (st, [false]) := by simp [scanStep, hsel]
    rw [hstep] at h ⊢
    simp only at h
    have hlt : st (letterLeft i) < st (letterRight i) :=
      lt_of_le_of_ne (not_lt.1 hsel) (fun e => hne (st.injective e))
    have hz : b (letterLeft i) (letterRight i) = 0 := by
      rw [entry_of_permBlock_mul_eq h]; exact hN.1 _ _ hlt
    obtain ⟨hcu, -⟩ := isUpper_shear_conj i hb hz (t := x) (t' := x)
      (by rw [hdiag, hdiag, one_mul, mul_one])
    refine ⟨shear (letterRight i) (letterLeft i) (-x) * b * shear (letterRight i) (letterLeft i) x,
      shear (st (letterRight i)) (st (letterLeft i)) (-x) * N *
        shear (st (letterRight i)) (st (letterLeft i)) x, hcu,
      ((isLowerUni_shear hlt _).mul hN).mul (isLowerUni_shear hlt _), ?_, ?_⟩
    · simp only [← Matrix.mul_assoc]
      rw [permBlock_mul_shear, Matrix.mul_assoc _ (permBlock st), h, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (permBlock st), permBlock_mul_shear, ← Matrix.mul_assoc]
    · simp only [List.head!_cons, factor, Bool.false_eq_true, ite_false]
      rw [← Matrix.mul_assoc (shear _ _ x), ← Matrix.mul_assoc (shear _ _ x),
        shear_mul_shear hne.symm, add_neg_cancel, shear_zero, Matrix.one_mul]

/-- **Commuting through the product of the factors of Construction 2.22.** If `b` is upper with
`P_e b = N P_e`, `N` lower unitriangular, where `e` ends the backwards scan of a word from `y`, then
`b` moves to the right through the product of the word along the scan, to a matrix of the same shape
for `y`. -/
theorem upper_mul_factorProd_scan (word : List (Fin (n - 1))) (y : Equiv.Perm (Fin n)) :
    ∀ (q : ℕ → Q) (b N : Matrix (Fin n) (Fin n) Q), IsUpper b → IsLowerUni N →
      permBlock (backwardScan word y).1 * b = N * permBlock (backwardScan word y).1 →
      ∃ b' N' : Matrix (Fin n) (Fin n) Q, IsUpper b' ∧ IsLowerUni N' ∧
        permBlock y * b' = N' * permBlock y ∧
        b * factorProd word (backwardScan word y).2 q =
          factorProd word (backwardScan word y).2 q * b' := by
  induction word with
  | nil => exact fun q b N hb hN h => ⟨b, N, hb, hN, h, by simp [factorProd]⟩
  | cons i w ih =>
    intro q b N hb hN h
    rw [backwardScan_cons] at h ⊢
    set st := (backwardScan w y).1
    set cs := (backwardScan w y).2
    have hsc : scanStep i (st, cs) = ((scanStep i (st, ([] : List Bool))).1,
        (scanStep i (st, ([] : List Bool))).2.head! :: cs) := by
      unfold scanStep; split_ifs <;> rfl
    rw [hsc] at h ⊢
    have hfac : ∀ ch : Bool, factorProd (i :: w) (ch :: cs) q =
        factor i ch (q 0) * factorProd w cs (if ch then q else fun j => q (j + 1)) := by
      intro ch; cases ch <;> simp [factorProd, factor]
    rw [hfac]
    obtain ⟨b₁, N₁, hb₁, hN₁, h₁, e₁⟩ := upper_mul_factor_step i st (q 0) hb hN h
    obtain ⟨b', N', hb', hN', h', e'⟩ := ih _ b₁ N₁ hb₁ hN₁ h₁
    refine ⟨b', N', hb', hN', h', ?_⟩
    rw [← Matrix.mul_assoc, e₁, Matrix.mul_assoc, e', Matrix.mul_assoc]

end Counting
