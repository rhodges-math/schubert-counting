module

public import SchubertCounting.Paper.CountingDeodharWordReadRankOne

/-! # Readback of the omitted coordinates along an arbitrary reduced word -/

@[expose] public section

namespace Counting

open Matrix

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- A unit multiple of an invertible upper triangular matrix is invertible upper triangular. -/
theorem upperBorel_smul_unit {u : K} (hu : IsUnit u) {b : Mat K} (hb : InUpperBorel b) :
    InUpperBorel (u • b) :=
  ⟨fun r c hrc => by rw [Matrix.smul_apply, hb.1 r c hrc, smul_zero], fun j => hu.mul (hb.2 j)⟩

/-- A selected step strips off its permutation and retains the same final upper factor. -/
theorem deodharStripSelected_tail (i : Fin (n - 1)) (τ : Equiv.Perm (Fin n)) {A Y b : Mat K}
    (h : A * permBlock (adjSwap i * τ) = permBlock (adjSwap i) * Y * b) :
    deodharStripSelected i A * permBlock τ = Y * b := by
  rw [deodharStripSelected_mul_perm, h, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (permBlock (adjSwap i)),
    permBlock_adjSwap_mul_self, Matrix.one_mul]

/-- An omitted step strips its shear and absorbs the cleared scalar into the upper factor. -/
theorem deodharStripOmitted_tail (i : Fin (n - 1)) (τ : Equiv.Perm (Fin n)) {A Y b : Mat K}
    (hA : InUpperBorel A) {q : K} (hq : q ≠ 0) (hHead : deodharWordHead i A = q⁻¹)
    (h : A * permBlock (adjSwap i * τ) = shear (letterRight i) (letterLeft i) q * Y * b) :
    deodharStripOmitted i A * permBlock τ =
      Y * (A (letterLeft i) (letterRight i) • b) := by
  obtain ⟨_, _, _, hStrip⟩ := deodharStripOmitted_eq i hA hq hHead
  rw [hStrip, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc A, permBlock_mul, h,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc (shear (letterRight i) (letterLeft i) (-q)),
    shear_mul_shear (letterLeft_ne_letterRight i).symm, neg_add_cancel, shear_zero,
    Matrix.one_mul, Matrix.mul_smul]

/-- Wherever a factor chart represents an upper-cell point, the polynomial pair list
is invertible and gives the original parameters in their order. -/
theorem deodharWordReadPairs_of_factorProd (word : List (Fin (n - 1))) (ch : List Bool) (A : Mat K)
    (hAsc : LeftAscents word) (hLen : ch.length = word.length) (hA : InUpperBorel A)
    (q : ℕ → K) (hq : ∀ i, IsUnit (q i)) {b : Mat K} (hb : InUpperBorel b)
    (hFrame : A * permBlock (wordPerm word) = factorProd word ch q * b) :
    let P := deodharWordReadPairs word ch A
    (∀ p ∈ P, IsUnit p.1 ∧ IsUnit p.2) ∧
      P.map (fun p => Ring.inverse p.1 * p.2) =
          List.ofFn (fun i : Fin (ch.count false) => q i) := by
  induction word generalizing ch A q b with
  | nil =>
    have hch : ch = [] := List.length_eq_zero_iff.mp hLen
    simp [hch, deodharWordReadPairs]
  | cons i word ih =>
    obtain ⟨hLeft, hAsc⟩ := hAsc
    cases ch with
    | nil => simp at hLen
    | cons keep ch =>
      have hLen' : ch.length = word.length := by simpa using hLen
      cases keep with
      | true =>
        let Y : Mat K := factorProd word ch q
        have hY : InUpperOrbit (wordPerm word) Y := inUpperOrbit_factorProd word ch hLen' q hq hAsc
        have hF : A * permBlock (adjSwap i * wordPerm word) = permBlock (adjSwap i) * Y * b := by
          simpa only [wordPerm_cons, factorProd, Y] using hFrame
        have ht : deodharWordHead i A = 0 := deodharWordHead_eq_of_factor i hLeft hA hY hb true
          (q 0) (by simp) hF
        have hUp := deodharStripSelected_inUpperBorel i hA ht
        have hT := deodharStripSelected_tail i _ hF
        obtain ⟨hUnits, hParams⟩ := ih ch _ hAsc hLen' hUp q hq hb hT
        refine ⟨hUnits, hParams.trans ?_⟩
        apply List.ext_getElem
        · simp
        · intro j hj hj'
          simp only [List.getElem_ofFn]
      | false =>
        let q' (j : ℕ) := q (j+1)
        let Y : Mat K := factorProd word ch q'
        have hq' (j : ℕ) : IsUnit (q' j) := hq _
        have hY : InUpperOrbit (wordPerm word) Y :=
            inUpperOrbit_factorProd word ch hLen' q' hq' hAsc
        have hF : A * permBlock (adjSwap i * wordPerm word) =
            shear (letterRight i) (letterLeft i) (q 0) * Y * b := by
          simpa only [wordPerm_cons, factorProd, Y, q'] using hFrame
        have ht : deodharWordHead i A = (q 0)⁻¹ :=
          deodharWordHead_eq_of_factor i hLeft hA hY hb false (q 0) (fun _ => (hq 0).ne_zero) hF
        have hUp := deodharStripOmitted_inUpperBorel i hA (hq 0).ne_zero ht
        obtain ⟨hu, hv, hq0, -⟩ := deodharStripOmitted_eq i hA (hq 0).ne_zero ht
        have hT := deodharStripOmitted_tail i _ hA (hq 0).ne_zero ht hF
        obtain ⟨hUs, hQs⟩ := ih ch _ hAsc hLen' hUp q' hq' (upperBorel_smul_unit hu.isUnit hb) hT
        constructor
        · intro p hp
          rw [deodharWordReadPairs, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hu.isUnit, hv.isUnit⟩
          · exact hUs p hp
        · simp only [Ring.inverse_eq_inv'] at hQs
          simp only [deodharWordReadPairs, List.map_cons, Ring.inverse_eq_inv', hq0,
              List.count_cons, List.ofFn_succ]
          rw [hQs]
          rfl

end

end Counting
