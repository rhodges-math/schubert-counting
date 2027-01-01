module

public import SchubertCounting.Paper.CountingLinearizeCodeRecords

/-!
# The positions, letters and symbols of the updates, read

On the code `y` of a triple, with `U` the updates of Construction 6.4 for the charts:

* `linCount_eq`: `linCount y` is the number of updates;
* `linTgtIdx_eq`, `linSrcIdx_eq`, `linLet_eq`: the two positions and the letter of each update;
* `hold_search`: the symbol `hold U t p` is the last of the first `t` updates replacing `p`, or
  `g_p` if there is none;
* `linHolder_eq`: **`linHolder` reads the number of `hold U t p`.**
-/

@[expose] public section

namespace Counting.LinearizeCode

open LinearProgramming PrimeChart OrderIncidenceCode VecVer Incidence Linearize

variable {n mF mG : ℕ}

private theorem firstIdx_succ_range (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    firstIdx p (t + 1) = if p 0 then 0 else firstIdx (fun j => p (j + 1)) t + 1 := by
  rw [firstIdx, List.range_succ_eq_map, List.findIdx_cons, List.findIdx_map]
  by_cases h : p 0
  · simp [h]
  · simp [h, firstIdx, Function.comp_def]

private theorem revFirst_succ (target : ℕ → ℕ) (e t : ℕ) :
    firstIdx (fun j => target (t + 1 - 1 - j) = e) (t + 1) =
      if target t = e then 0 else firstIdx (fun j => target (t - 1 - j) = e) t + 1 := by
  have hIdx : firstIdx (fun j => target (t + 1 - 1 - (j + 1)) = e) t =
      firstIdx (fun j => target (t - 1 - j) = e) t := by
    apply firstIdx_congr
    intro j _
    rw [show t + 1 - 1 - (j + 1) = t - 1 - j by omega]
  rw [firstIdx_succ_range, hIdx, Nat.sub_zero, Nat.add_sub_cancel]

/-- **The symbol `hold U t p`, by a backward search**: if `tgt k` is the index of the position
replaced by the update `k`, the last of the first `t` updates replacing `p` is found by searching
backwards, and its number is that of `hold U t p`. -/
theorem hold_search (U : List (Upd n mF mG)) (tgt : ℕ → ℕ)
    (hT : ∀ k (hk : k < U.length), tgt k = (posIdx n (U[k]'hk).tgt).val) (p : LowerPos n)
    {t : ℕ} (ht : t ≤ U.length) :
    (if firstIdx (fun j => tgt (t - 1 - j) = (posIdx n p).val) t < t then
      numLower n + (t - 1 - firstIdx (fun j => tgt (t - 1 - j) = (posIdx n p).val) t)
      else (posIdx n p).val) = unkNum U (hold U t p) := by
  induction t with
  | zero => simp [hold, unkNum]
  | succ t ih =>
    have ht' : t < U.length := ht
    rw [revFirst_succ, hold.eq_2, dite_eq_left ht']
    have he : tgt t = (posIdx n p).val ↔ (U[t]'ht').tgt = p := by
      rw [hT t ht']
      exact ⟨fun h => (posIdx n).injective (Fin.ext h), fun h => by rw [h]⟩
    by_cases h : tgt t = (posIdx n p).val
    · rw [ite_eq_left h, ite_eq_left (he.1 h), ite_eq_left (Nat.succ_pos t)]
      simp [unkNum]
    · rw [ite_eq_right h, ite_eq_right (mt he.2 h), ← ih ht'.le]
      by_cases hj : firstIdx (fun j => tgt (t - 1 - j) = (posIdx n p).val) t < t
      · rw [ite_eq_left (by omega), ite_eq_left hj]
        omega
      · rw [ite_eq_right (by omega), ite_eq_right hj]

variable (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)
include hy hn

local notation "U" => upds (chartFac (Fin.revPerm * u) (Fin.revPerm * w))
  (chartFac (Fin.revPerm * v) (Fin.revPerm * w))

/-- **The number of updates.** -/
theorem linCount_eq : linCount y = (U).length := by
  simpa using (congrArg List.length (upds_records u v w hy hn)).symm

/-- The keys and the letter read for the update `k` are those of `U[k]`. -/
theorem linRec_key {k : ℕ} (hk : k < (U).length) :
    linTgt y (linKey y k) = pidx ((U)[k]'hk).tgt ∧ linSrc y (linKey y k) = pidx ((U)[k]'hk).src ∧
      linLet y (linKey y k) =
        ((U)[k]'hk).letter.elim (fun i => i.val) (fun j => nPar y 0 + j.val) := by
  have h := List.getElem_of_eq (upds_records u v w hy hn) (by simpa using hk)
  simp only [List.getElem_map, List.getElem_range, linRec, updRecord, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- **The position replaced by the update `k`.** -/
theorem linTgtIdx_eq {k : ℕ} (hk : k < (U).length) :
    linTgtIdx y k = (posIdx n ((U)[k]'hk).tgt).val := by
  rw [linTgtIdx, nOf_of u v w hy hn, posIdx_val, (linRec_key u v w hy hn hk).1]

/-- **The other position read by the update `k`.** -/
theorem linSrcIdx_eq {k : ℕ} (hk : k < (U).length) :
    linSrcIdx y k = (posIdx n ((U)[k]'hk).src).val := by
  rw [linSrcIdx, nOf_of u v w hy hn, posIdx_val, (linRec_key u v w hy hn hk).2.1]

/-- **The letter of the update `k`**, numbered `i` for `xᵢ` and `m_F + j` for `yⱼ`. -/
theorem linLet_eq {k : ℕ} (hk : k < (U).length) :
    linLet y (linKey y k) =
      ((U)[k]'hk).letter.elim (fun i => i.val) (fun j => nPar y 0 + j.val) :=
  (linRec_key u v w hy hn hk).2.2

/-- **`linHolder` reads the number of the symbol `hold U t p`.** -/
theorem linHolder_eq (p : LowerPos n) {t : ℕ} (ht : t ≤ (U).length) :
    linHolder y t (posIdx n p).val = unkNum U (hold U t p) := by
  unfold linHolder linOffset
  rw [nOf_of u v w hy hn]
  exact hold_search U (linTgtIdx y) (fun k hk => linTgtIdx_eq u v w hy hn hk) p ht

end Counting.LinearizeCode
