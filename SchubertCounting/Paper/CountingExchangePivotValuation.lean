module

public import SchubertCounting.Paper.CountingPivotTensorExchange
public import SchubertCounting.Paper.CountingFullDifferentialReversingRows

/-! # The second pivot valuation at each exchange of a Monge-generic matrix

In the proof of Lemma 4.21, let `g` be lower triangular over a valued division ring, nonzero
on and below the diagonal, with strictly Monge entry valuations. Gaussian elimination on the
rows `i + 1, …, i + 1 + p` of `g` produces its pivots along the diagonal, and every entry
remaining after a pivot row and column are discarded keeps its original valuation.
Immediately after row `i` passes row `j` in the reversal of Construction 4.16, the row order
begins with the rows `i + 1, …, j`, so row `j` has pivot valuation `b₂ = ω_{j,j-i}` (4.22).
Rows and columns are numbered from zero here, so this reads `ν(g_{j, j-i-1})`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

section Gaussian

variable {n : ℕ}

private theorem clearRow_zero_cols (B : Matrix (Fin n) (Fin n) D) (j : Fin n) :
    gaussianClearRow B 0 j = B.row j := by
  have hSpan : gaussianRowSpan B 0 = ⊥ := by simp [gaussianRowSpan]
  have h := (clearRow_spec (gaussianRowSpan B 0) (B.row j)).1
  rw [hSpan, Submodule.mem_bot] at h
  change clearRow (gaussianRowSpan B 0) (B.row j) = B.row j
  rw [hSpan]
  exact (sub_eq_zero.mp h).symm

/-- The claim in the proof of Lemma 4.21: on rows `s, …, s + p` of `g`, after the first `k`
pivot columns are cleared the remaining entries keep their zero pattern and valuations. -/
private theorem staircase_clear (ν : AddValuation D (WithTop Γ))
    {g B : Matrix (Fin n) (Fin n) D} (hB : IsUnit B)
    (hZ : ∀ r c : Fin n, r < c → g r c = 0) (hN : ∀ r c : Fin n, c ≤ r → g r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos n => val0 ν (g e.row e.col)))
    {s p : ℕ} (hsp : s + p < n)
    (hrow : ∀ a : Fin n, ∀ ha : a.val ≤ p, ∀ c, B a c = g ⟨s + a.val, by omega⟩ c)
    (k : ℕ) (hk : k ≤ p) (a : Fin n) (hka : k ≤ a.val) (hap : a.val ≤ p) (c : Fin n) :
    (c.val < k → gaussianClearRow B k a c = 0) ∧
      (k ≤ c.val → (gaussianClearRow B k a c = 0 ↔ g ⟨s + a.val, by omega⟩ c = 0) ∧
        val0 ν (gaussianClearRow B k a c) = val0 ν (g ⟨s + a.val, by omega⟩ c)) := by
  induction k generalizing a c with
  | zero =>
    rw [clearRow_zero_cols]
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩
    change (B a c = 0 ↔ _) ∧ val0 ν (B a c) = _
    rw [hrow a hap c]
    exact ⟨Iff.rfl, rfl⟩
  | succ k ih =>
    let kk : Fin n := ⟨k, by omega⟩
    have hkk := ih (by omega) kk le_rfl (by change k ≤ p; omega)
    have hq0 : gaussianClearRow B k kk kk ≠ 0 := by
      intro h0
      exact hN _ _ (show kk ≤ ⟨s + k, by omega⟩ from by
        change k ≤ s + k; omega) (((hkk kk).2 le_rfl).1.mp h0)
    have hBeg : RowBegins (gaussianClearRow B k kk) kk := ⟨hq0, fun j hj => (hkk j).1 hj⟩
    have hPiv : gaussianPivotColumn B hB kk = kk :=
      (gaussianPivotColumn_begins B hB kk).unique hBeg
    have hStep : gaussianClearRow B (k + 1) a = gaussianClearRow B k a -
        (gaussianClearRow B k a kk * (gaussianClearRow B k kk kk)⁻¹) •
          gaussianClearRow B k kk := by
      have h := gaussianClearRow_step B hB kk a
      simp only [hPiv] at h
      exact h
    have ha := ih (by omega) a (by omega) hap
    rw [hStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
      · rw [(ha c).1 hc, (hkk c).1 hc, mul_zero, sub_zero]
      · have hce : c = kk := Fin.ext hc
        rw [hce, mul_assoc, inv_mul_cancel₀ hq0, mul_one, sub_self]
    · intro hc
      obtain ⟨hzI, hzV⟩ := (ha c).2 (by omega)
      obtain ⟨hxI, hxV⟩ := (hkk c).2 (by omega)
      by_cases hx : gaussianClearRow B k kk c = 0
      · rw [hx, mul_zero, sub_zero]
        exact ⟨hzI, hzV⟩
      have hcs : c.val ≤ s + k := by
        by_contra hcs
        exact hx (hxI.mpr (hZ _ _ (show (⟨s + k, by omega⟩ : Fin n) < c from by
          change s + k < c.val; omega)))
      have hgz : g ⟨s + a.val, by omega⟩ c ≠ 0 :=
        hN _ _ (show c ≤ ⟨s + a.val, by omega⟩ from by change c.val ≤ s + a.val; omega)
      have hz : gaussianClearRow B k a c ≠ 0 := fun h => hgz (hzI.mp h)
      have hgy : g ⟨s + a.val, by omega⟩ kk ≠ 0 :=
        hN _ _ (show kk ≤ ⟨s + a.val, by omega⟩ from by change k ≤ s + a.val; omega)
      obtain ⟨hyI, hyV⟩ := (ha kk).2 le_rfl
      have hy : gaussianClearRow B k a kk ≠ 0 := fun h => hgy (hyI.mp h)
      have hqV := ((hkk kk).2 le_rfl).2
      have hMon : val0 ν (g ⟨s + k, by omega⟩ kk) + val0 ν (g ⟨s + a.val, by omega⟩ c) <
          val0 ν (g ⟨s + k, by omega⟩ c) + val0 ν (g ⟨s + a.val, by omega⟩ kk) :=
        hM ⟨s + k, by omega⟩ ⟨s + a.val, by omega⟩ kk c (by change k < c.val; omega)
          (by change c.val ≤ s + k; exact hcs) (by change s + k < s + a.val; omega)
      have hyq : gaussianClearRow B k a kk * (gaussianClearRow B k kk kk)⁻¹ ≠ 0 :=
        mul_ne_zero hy (inv_ne_zero hq0)
      have hlt : val0 ν (gaussianClearRow B k a c) <
          val0 ν (gaussianClearRow B k a kk * (gaussianClearRow B k kk kk)⁻¹ *
            gaussianClearRow B k kk c) := by
        rw [val0_mul ν hyq hx, val0_mul ν hy (inv_ne_zero hq0), val0_inv ν hq0, hzV, hxV,
          hyV, hqV, show ∀ y q x : Γ, y + -q + x = (x + y) - q from fun y q x => by abel,
          lt_sub_iff_add_lt, add_comm]
        exact hMon
      obtain ⟨hne, hv⟩ := val0_sub_of_lt ν hz (mul_ne_zero hyq hx) hlt
      exact ⟨⟨fun h => (hne h).elim, fun h => (hgz h).elim⟩, hv.trans hzV⟩

end Gaussian

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- **(4.22), pivot form.** Let `g` be lower triangular over a valued division ring, nonzero on
and below the diagonal, with strictly Monge entry valuations. If the first `p + 1` positions of
the row order `π` hold the consecutive rows `s, …, s + p`, then row `s + p` has pivot valuation
`ν(g_{s+p, p})`. -/
theorem monge_consecutive_pivot_value (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (hZ : ∀ r c, r < c → g.val r c = 0) (hN : ∀ r c, c ≤ r → g.val r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col)))
    (π : Equiv.Perm (Fin (m + 1))) {s p : ℕ} (h : s + p < m + 1)
    (hπ : ∀ x : Fin (m + 1), x.val ≤ p → (π x).val = s + x.val) :
    divisionRingOrderedPivotValues ν ψ g π ⟨s + p, h⟩ =
      ψ (val0 ν (g.val ⟨s + p, h⟩ ⟨p, by omega⟩)) := by
  let B := (permMatrixUnit D (m + 1) π)⁻¹ * g
  have hEnt (a c : Fin (m + 1)) : B.val a c = g.val (π a) c := by
    change ((permMatrixUnit D (m + 1) π)⁻¹ * g).val a c = _
    rw [← map_inv]
    exact permBlock_mul_apply π⁻¹ g.val a c
  have hrow (a : Fin (m + 1)) (ha : a.val ≤ p) (c : Fin (m + 1)) :
      B.val a c = g.val ⟨s + a.val, by omega⟩ c := by
    rw [hEnt, show π a = ⟨s + a.val, by omega⟩ from Fin.ext (hπ a ha)]
  let q : Fin (m + 1) := ⟨p, by omega⟩
  have hq : π.symm ⟨s + p, h⟩ = q := (Equiv.symm_apply_eq π).mpr (Fin.ext (hπ q le_rfl).symm)
  have hcl := staircase_clear ν B.isUnit hZ hN hM h hrow p le_rfl q le_rfl le_rfl
  have hq0 : gaussianClearRow B.val p q q ≠ 0 := by
    intro h0
    exact hN _ _ (show q ≤ ⟨s + p, h⟩ from by change p ≤ s + p; omega)
      (((hcl q).2 le_rfl).1.mp h0)
  have hBeg : RowBegins (gaussianClearRow B.val p q) q := ⟨hq0, fun j hj => (hcl j).1 hj⟩
  have hPiv : gaussianPivotColumn B.val B.isUnit q = q :=
    (gaussianPivotColumn_begins B.val B.isUnit q).unique hBeg
  change ψ (val0 ν (gaussianClearRow B.val (π.symm ⟨s + p, h⟩).val (π.symm ⟨s + p, h⟩)
    (gaussianPivotColumn B.val B.isUnit (π.symm ⟨s + p, h⟩)))) = _
  rw [hq, hPiv]
  exact congrArg ψ ((hcl q).2 le_rfl).2

section Order

variable {n : ℕ}

local notation "revWord" => insertionWord (Fin.revPerm : Equiv.Perm (Fin n))
local notation "revPrefix" => insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n))

private theorem wordPerm_reverse_inv (s : List (Fin (n - 1))) :
    wordPerm (n := n) s.reverse = (wordPerm s)⁻¹ := by
  induction s with
  | nil => simp [wordPerm]
  | cons i s ih =>
    rw [List.reverse_cons, wordPerm_append, wordPerm_singleton, ih]
    change (wordPerm s)⁻¹ * adjSwap i = (adjSwap i * wordPerm s)⁻¹
    rw [_root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

private theorem reversalOrder_forward (s : ℕ) :
    pivotReversalOrder n s =
      Fin.revPerm * wordPerm (n := n) ((revWord).take ((revWord).length - s)) := by
  let u := wordPerm (n := n) ((revWord).take ((revWord).length - s))
  let v := wordPerm (n := n) ((revWord).drop ((revWord).length - s))
  have h : u * v = Fin.revPerm := by
    dsimp only [u, v]
    rw [← wordPerm_append, List.take_append_drop, wordPerm_insertionWord]
  have hv : pivotReversalOrder n s = v⁻¹ := by
    rw [pivotReversalOrder, pivotReversalWord, List.take_reverse, wordPerm_reverse_inv]
  change _ = Fin.revPerm * u
  calc
    pivotReversalOrder n s = v⁻¹ := hv
    _ = (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ * u := by
      rw [← h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    _ = Fin.revPerm * u := rfl

/-- At each exchange of the reversal of Construction 4.16, the two rows exchanged are `i < j`,
and immediately afterwards the first `j - i` positions hold the rows `i + 1, …, j`. -/
theorem pivotReversalRows_consecutive (i : Fin (pivotReversalWord n).length) :
    ∃ c, (pivotReversalRows i).2.val = (pivotReversalRows i).1.val + 1 + c ∧
      ∀ x : Fin n, x.val ≤ c →
        (pivotReversalOrder n (i.val + 1) x).val = (pivotReversalRows i).1.val + 1 + x.val := by
  have hLen : (pivotReversalWord n).length = (revWord).length := List.length_reverse
  have hiL : i.val < (revWord).length := hLen ▸ i.isLt
  let jf : Fin (revWord).length := ⟨(revWord).length - 1 - i.val, by omega⟩
  let e := (strictLowerReversalEquiv n).symm jf
  have he : strictLowerReversalEquiv n e = jf := Equiv.apply_symm_apply _ jf
  let J := e.val.row
  have hJn := J.isLt
  have hcJ : e.val.col.val < J.val := e.property
  set t := J.val - 1 - e.val.col.val with ht_def
  have ht : t < J.val := by omega
  have hjf : (revWord).length - 1 - i.val = (revPrefix J.val).length + t :=
    (congrArg Fin.val he).symm
  obtain ⟨hlt, hkv⟩ := reversalStage_letter J ⟨t, ht⟩
  let k := (pivotReversalWord n)[i.val]
  have hk : k.val = J.val - 1 - t := by
    have h1 : k = (revWord)[(revWord).length - 1 - i.val] := by
      change (revWord).reverse[i.val] = _
      rw [List.getElem_reverse]
    rw [h1, ← hkv]
    exact congrArg Fin.val (getElem_congr_idx hjf)
  have hπ1 : pivotReversalOrder n (i.val + 1) = Fin.revPerm *
      wordPerm (n := n) ((revWord).take ((revPrefix J.val).length + t)) := by
    rw [reversalOrder_forward,
      show (revWord).length - (i.val + 1) = (revPrefix J.val).length + t by omega]
  have hπ0 (x : Fin n) :
      pivotReversalOrder n i.val x = pivotReversalOrder n (i.val + 1) (adjSwap k x) := by
    rw [pivotReversalOrder_succ i, Equiv.Perm.mul_apply]
    change _ = pivotReversalOrder n i.val (adjSwap k (adjSwap k x))
    rw [adjSwap, Equiv.swap_apply_self]
  have hρ (x : Fin n) (hx : x.val ≤ J.val - t) :
      (pivotReversalOrder n (i.val + 1) x).val + 1 =
        n - (if x.val = J.val - t then J.val else J.val - 1 - x.val) := by
    rw [hπ1, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev,
      ← reversalStage_perm_apply J t ht.le x hx]
    have := (wordPerm (n := n) ((revWord).take ((revPrefix J.val).length + t)) x).isLt
    omega
  have hLeft : (letterLeft (n := n) k).val = J.val - 1 - t := hk
  have hRight : (letterRight (n := n) k).val = J.val - t := by
    change k.val + 1 = _
    omega
  have hr1 : (pivotReversalRows i).1.val + 1 = n - J.val := by
    change (pivotReversalOrder n i.val (letterLeft k)).val + 1 = _
    rw [hπ0, show adjSwap k (letterLeft k) = letterRight k from Equiv.swap_apply_left _ _,
      hρ _ (by omega), ite_eq_left hRight]
  have hr2 : (pivotReversalRows i).2.val + 1 = n - t := by
    change (pivotReversalOrder n i.val (letterRight k)).val + 1 = _
    rw [hπ0, show adjSwap k (letterRight k) = letterLeft k from Equiv.swap_apply_right _ _,
      hρ _ (by omega), ite_eq_right (by omega)]
    omega
  refine ⟨J.val - 1 - t, by omega, fun x hx => ?_⟩
  have h := hρ x (by omega)
  rw [ite_eq_right (by omega)] at h
  omega

end Order

/-- **(4.22).** Let `g` be lower triangular over a valued division ring, nonzero on and below
the diagonal, with strictly Monge entry valuations. At every exchange of rows `i < j` in the
reversal `(insertionWord Fin.revPerm).reverse` that defines the exchange tensor, the new
pivot valuation of row `j` is `b₂ = ν(g_{j, c})` with `j = i + 1 + c`, i.e. `ω_{j,j-i}`
in the one-based numbering of the text. -/
theorem monge_exchange_pivot_value (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (hZ : ∀ r c, r < c → g.val r c = 0) (hN : ∀ r c, c ≤ r → g.val r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col)))
    (i : Fin (pivotReversalWord (m + 1)).length) :
    ∃ c, ∃ hc : c < m + 1,
      (pivotReversalRows i).2.val = (pivotReversalRows i).1.val + 1 + c ∧
      divisionRingOrderedPivotValues ν ψ g (pivotReversalOrder (m + 1) (i.val + 1))
        (pivotReversalRows i).2 = ψ (val0 ν (g.val (pivotReversalRows i).2 ⟨c, hc⟩)) := by
  obtain ⟨c, hc2, hπ⟩ := pivotReversalRows_consecutive i
  have h : (pivotReversalRows i).1.val + 1 + c < m + 1 := hc2 ▸ (pivotReversalRows i).2.isLt
  refine ⟨c, by omega, hc2, ?_⟩
  rw [show (pivotReversalRows i).2 = ⟨_, h⟩ from Fin.ext hc2]
  exact monge_consecutive_pivot_value ν ψ g hZ hN hM _ h hπ

end Counting
