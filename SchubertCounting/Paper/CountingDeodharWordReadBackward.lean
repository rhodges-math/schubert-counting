module

public import SchubertCounting.Paper.CountingDeodharWordReadPath
public import SchubertCounting.Paper.CountingDeodharWordReadForward

/-! # Readability forces the positive distinguished path in the Richardson stratum -/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA Matrix

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "cs" => permutationCoxeterSystem n

private theorem deodharWordRead_forces_no_down (word : List (Fin (n - 1)))
    (hred : (cs).IsReduced word) (ch : List Bool) (steps : List DeodharStep)
    (σ : Equiv.Perm (Fin n))
    (hGood : DeodharWordReadPath σ word ch) (hCh : ch.length = word.length)
    (hLen : steps.length = word.length) (hValid : DeodharValid σ word steps)
    (hPerm : deodharPerm word steps = selPerm word ch)
    (q : ℕ → K) (hStay : DeodharStayNonzero steps q)
    {A b : Mat K} (hA : InUpperBorel A) (hb : InUpperBorel b)
    (hFrame : A * permBlock (wordPerm word) = deodharProd word steps q * b)
    (hRead : ∀ p ∈ deodharWordReadPairs word ch A, IsUnit p.1 ∧ IsUnit p.2) :
    steps.count .down = 0 := by
  induction word generalizing ch steps σ q A b with
  | nil =>
    have hs : steps = [] := List.length_eq_zero_iff.mp hLen
    simp [hs]
  | cons i word ih =>
    cases ch with
    | nil => simp at hCh
    | cons keep ch =>
      cases steps with
      | nil => simp at hLen
      | cons step steps =>
        obtain ⟨hAsc, hForbidden, hGood⟩ := hGood
        obtain ⟨hLeft, hLeftTail⟩ := leftAscents_of_isReduced hred
        have hRedTail : (cs).IsReduced word := by simpa using hred.drop 1
        have hChTail : ch.length = word.length := by simpa using hCh
        have hLenTail : steps.length = word.length := by simpa using hLen
        cases step with
        | down => exact (lt_asymm hAsc hValid.1).elim
        | up =>
          let Y : Mat K := deodharProd word steps q
          have hY : InUpperOrbit (wordPerm word) Y :=
              inUpperOrbit_deodharProd hLenTail hStay hLeftTail
          have hF : A * permBlock (adjSwap i * wordPerm word) = permBlock (adjSwap i) * Y * b := by
            simpa only [wordPerm_cons, deodharProd, Y] using hFrame
          have ht : deodharWordHead i A = 0 :=
            deodharWordHead_eq_of_factor i hLeft hA hY hb true (q 0) (by simp) hF
          cases keep with
          | false =>
            have hmem : (A (letterLeft i) (letterRight i), A (letterRight i) (letterRight i)) ∈
                deodharWordReadPairs (i :: word) (false :: ch) A := List.mem_cons_self ..
            have hu := (hRead _ hmem).1.ne_zero
            exact (mul_ne_zero hu (inv_ne_zero (hA.2 (letterRight i)).ne_zero) ht).elim
          | true =>
            have hp : deodharPerm word steps = selPerm word ch := mul_left_cancel hPerm
            have hx := deodharStripSelected_inUpperBorel i hA ht
            have hT := deodharStripSelected_tail i _ hF
            simpa using ih hRedTail ch steps (σ * adjSwap i) hGood hChTail hLenTail hValid.2 hp
              q hStay hx hb hT hRead
        | stay =>
          cases keep with
          | true =>
            have hp : deodharPerm word steps = adjSwap i * selPerm word ch := hPerm
            exact (hForbidden rfl (hp ▸ deodharPerm_bruhatLE_wordPerm hRedTail hLenTail)).elim
          | false =>
            let q' (j : ℕ) := q (j+1)
            let Y : Mat K := deodharProd word steps q'
            have hY : InUpperOrbit (wordPerm word) Y :=
              inUpperOrbit_deodharProd hLenTail hStay.2 hLeftTail
            have hF : A * permBlock (adjSwap i * wordPerm word) =
                shear (letterRight i) (letterLeft i) (q 0) * Y * b := by
              simpa only [wordPerm_cons, deodharProd, Y, q'] using hFrame
            have ht : deodharWordHead i A = (q 0)⁻¹ :=
              deodharWordHead_eq_of_factor i hLeft hA hY hb false (q 0) (fun _ => hStay.1) hF
            have hUp := deodharStripOmitted_inUpperBorel i hA hStay.1 ht
            obtain ⟨hu, _, _, -⟩ := deodharStripOmitted_eq i hA hStay.1 ht
            have hT := deodharStripOmitted_tail i _ hA hStay.1 ht hF
            have hReadTail (p : K × K)
                (hp : p ∈ deodharWordReadPairs word ch (deodharStripOmitted i A)) :
                IsUnit p.1 ∧ IsUnit p.2 := hRead p (List.mem_cons_of_mem _ hp)
            simpa using ih hRedTail ch steps σ hGood hChTail hLenTail hValid.2 hPerm q'
              hStay.2 hUp (upperBorel_smul_unit hu.isUnit hb) hT hReadTail

/-- A geometric point in the Richardson stratum with invertible polynomial readback
pairs is represented by the positive chart of the chosen reduced word. -/
theorem exists_deodharWordMatrix_of_readable {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) {A : Mat K}
    (hA : InUpperBorel A) (hLow : InLowerOrbit z (A * permBlock (wordPerm word)))
    (hRead : IsUnit (deodharWordReadValue word (backwardScan word z).2 A)) :
    ∃ (q : ℕ → K) (b : Mat K), (∀ i, IsUnit (q i)) ∧ InUpperBorel b ∧
      A * permBlock (wordPerm word) = deodharWordMatrix word z q * b := by
  obtain ⟨steps, q, b, hLen, hValid, hStay, hQ, hb, he⟩ := exists_deodharProd_stays word 1 hA
  obtain ⟨X, c, hX, hc, hXc⟩ := hLow
  have hProd := permBlock_mul_deodharProd (Q := K) 1 word steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hProd
  have hp : deodharPerm word steps = z := by
    apply perm_eq_of_lowerUni (isLowerUni_deodharLower hValid q) hX hb hc
    rw [← hProd, ← he, hXc]
  let e := scanSubexpr word z
  have hSel : selPerm word (backwardScan word z).2 = z := by
    change selPerm word e.choices = z
    rw [selPerm_eq_prod, ← factors_eq_map_stepPerm, ← e.prefixProd_length,
        (scanSubexpr_eq hred hz).1]
  have hd := deodharWordRead_forces_no_down word hred (backwardScan word z).2 steps 1
    (deodharWordReadPath_scan hred hz) (length_backwardScan word z) hLen hValid (hp.trans hSel.symm)
    q hStay hA hb he ((isUnit_deodharWordReadValue_iff word _ A).mp hRead)
  have hScan := backwardScan_deodhar hValid hLen hd
  rw [one_mul, hp] at hScan
  refine ⟨q, b, fun j => (hQ hd j).isUnit, hb, ?_⟩
  rw [he, deodharWordMatrix, deodharProd_eq_factorProd hd, hScan]

end

end Counting
