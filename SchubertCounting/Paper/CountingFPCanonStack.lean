module

public import SchubertCounting.Paper.CountingFPCanonMatrix
public import SchubertCounting.Paper.CountingFPCanonFilter

/-!
# The return matrices on codes

Store one square matrix for each possible top of the reduction stack, including its empty state.
The simultaneous return recursion starts from the zero matrices and runs for the square of the
number of states.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- Stack marker with the indicated number. -/
def stackMarker (g h : ℕ) : Option (Fin g × Bool) :=
  if hh : h < 2 * g + 1 then (filterMem g).symm ⟨h, hh⟩ else none

private theorem stackMarker_num {g : ℕ} (h : Option (Fin g × Bool)) :
    stackMarker g (filterMem g h) = h := by
  rw [stackMarker, dite_eq_left (filterMem g h).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- The empty-stack marker has number zero. -/
theorem stackMarker_none (g : ℕ) : (filterMem g none : ℕ) = 0 := by
  change ((finSuccEquiv (2 * g)).symm none : ℕ) = _
  rw [finSuccEquiv_symm_none]
  rfl

/-- A letter's stack-marker number is its letter number plus one. -/
theorem stackMarker_some {g : ℕ} (l : Fin g × Bool) :
    (filterMem g (some l) : ℕ) = letIdx l + 1 := by
  change ((finSuccEquiv (2 * g)).symm (some (letterNum g l)) : ℕ) = _
  rw [finSuccEquiv_symm_some]
  rfl

variable (F : FieldCode)

/-- Code of the return matrices in marker order and then in row-major order. -/
def stackCode (z : List Bool) (g : ℕ) {n : ℕ}
    (C : Option (Fin g × Bool) → Matrix (Fin n) (Fin n) (F.K z)) : List Bool :=
  (List.range ((2 * g + 1) * (n * n))).flatMap fun t =>
    F.enc z (padRect (C (stackMarker g (t / (n * n)))) (t % (n * n) / n) (t % (n * n) % n))

/-- An entry of a return matrix on codes. -/
def stackAtS (z : List Bool) (n : ℕ) (c : List Bool) (h i j : ℕ) : List Bool :=
  blockOf (F.w z) c (h * (n * n) + (i * n + j))

/-- An entry read at a numbered marker gives the corresponding return matrix entry. -/
theorem stackAtS_code {z : List Bool} {g n : ℕ}
    (C : Option (Fin g × Bool) → Matrix (Fin n) (Fin n) (F.K z))
    (h : Option (Fin g × Bool)) (i j : Fin n) :
    stackAtS F z n (stackCode F z g C) (filterMem g h) i j = F.enc z (C h i j) := by
  have hn : 0 < n := Fin.pos i
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  let k := (filterMem g h : ℕ)
  let v := (i : ℕ) * n + j
  have hv : v < n * n := calc
    v < ((i : ℕ) + 1) * n := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ n * n := Nat.mul_le_mul_right _ i.isLt
  have ht : k * (n * n) + v < (2 * g + 1) * (n * n) := calc
    k * (n * n) + v < (k + 1) * (n * n) := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ (2 * g + 1) * (n * n) := Nat.mul_le_mul_right _ (filterMem g h).isLt
  have hd : (k * (n * n) + v) / (n * n) = k := by
    rw [Nat.add_comm, Nat.mul_comm k, Nat.add_mul_div_left _ _ hnn, Nat.div_eq_of_lt hv, zero_add]
  have hm : (k * (n * n) + v) % (n * n) = v := by
    rw [Nat.add_comm, Nat.mul_comm k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have hdi : v / n = i := by
    unfold v
    rw [Nat.add_comm, Nat.mul_comm (i : ℕ), Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt j.isLt, zero_add]
  have hmj : v % n = j := by
    unfold v
    rw [Nat.add_comm, Nat.mul_comm (i : ℕ), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  rw [stackAtS, stackCode, blockOf_flatMap (fun _ => F.length_enc _ _) _ _ ht,
    hd, hm, hdi, hmj, stackMarker_num, padRect, dite_eq_left ⟨i.isLt, j.isLt⟩]

/-- An entry of one excursion contribution in the return recursion. -/
def stackTermS (z x c : List Bool) (R n h l i j : ℕ) : List Bool :=
  if h = invLetterNum l + 1 then F.zero z
  else matMulAtS F z n
    (matMulAtS F z n
      (matMulAtS F z n (stackAtS F z n c h) (trE F z x R l))
      (stackAtS F z n c (l + 1)))
    (trE F z x R (invLetterNum l)) i j

/-- One entry of the simultaneous return update. -/
def stackEntryS (z x c : List Bool) (g R n h i j : ℕ) : List Bool :=
  fitTo (F.w z) (F.addC z (diagEntryS F z i j)
    (F.sumC z (fun l => stackTermS F z x c R n h l i j) (2 * g)))

/-- One simultaneous update of the return matrices. -/
def stackStepS (z x c : List Bool) (g R n : ℕ) : List Bool :=
  (List.range ((2 * g + 1) * (n * n))).flatMap fun t =>
    stackEntryS F z x c g R n (t / (n * n)) (t % (n * n) / n) (t % (n * n) % n)

/-- The zero tuple for the return recursion. -/
def stackInitS (z : List Bool) (g n : ℕ) : List Bool :=
  (List.range ((2 * g + 1) * (n * n))).flatMap fun _ => F.zero z

/-- Compute all the return matrices. -/
def stackRunS (z x : List Bool) (g R n : ℕ) : List Bool :=
  loopN (fun _ c => stackStepS F z x c g R n) (n * n) (stackInitS F z g n)

section Spec

variable {F} {z : List Bool} {g R n : ℕ} (P : LinRep (F.K z) (Fin g × Bool) (Fin n))
  (C : Option (Fin g × Bool) → Matrix (Fin n) (Fin n) (F.K z)) (hP : n ≤ R)

include hP in
private theorem stackTermS_code (h : Option (Fin g × Bool)) (l : Fin g × Bool) (i j : Fin n) :
    stackTermS F z (repCode F z g R P) (stackCode F z g C) R n (filterMem g h) (letIdx l) i j =
      F.enc z (if h ≠ some (letterInv l) then
        (C h * P.trans l * C (some l) * P.trans (letterInv l)) i j else 0) := by
  rw [stackTermS, invLetterNum_letIdx, ← stackMarker_some (letterInv l)]
  have he : (filterMem g h : ℕ) = filterMem g (some (letterInv l)) ↔ h = some (letterInv l) := by
    rw [← Fin.ext_iff, (filterMem g).injective.eq_iff]
  by_cases hh : h = some (letterInv l)
  · rw [ite_eq_left (he.2 hh), ite_eq_right (not_ne_iff.2 hh), F.zero_eq]
  · rw [ite_eq_right (mt he.1 hh), ite_eq_left hh]
    refine matMulAtS_enc _ _ _ _ (fun k => ?_) (fun k => trE_repCode_fin P hP (letterInv l) k j)
    refine matMulAtS_enc _ _ _ _ (fun t => ?_) (fun t => ?_)
    · exact matMulAtS_enc _ _ _ _ (stackAtS_code F C h i) (fun b => trE_repCode_fin P hP l b t)
    · rw [← stackMarker_some l]
      exact stackAtS_code F C (some l) t k

include hP in
private theorem stackEntryS_code (h : Option (Fin g × Bool)) (i j : Fin n) :
    stackEntryS F z (repCode F z g R P) (stackCode F z g C) g R n (filterMem g h) i j =
      F.enc z (P.stackStep C h i j) := by
  let v (l : Fin g × Bool) : F.K z := if h ≠ some (letterInv l) then
    (C h * P.trans l * C (some l) * P.trans (letterInv l)) i j else 0
  have hs := sumC_fin F z (v := fun l : Fin (2 * g) => v ((letterNum g).symm l))
    (c := fun l => stackTermS F z (repCode F z g R P) (stackCode F z g C)
      R n (filterMem g h) l i j) fun l => by
    simpa only [v, letterNum, Equiv.coe_fn_symm_mk, letIdx_letOf] using
      stackTermS_code P C hP h (letOf l l.isLt) i j
  have he : (∑ l, v l) = ∑ l : Fin (2 * g), v ((letterNum g).symm l) :=
    Fintype.sum_equiv (letterNum g) _ _ fun l => by rw [Equiv.symm_apply_apply]
  rw [stackEntryS, hs, ← he, diagEntryS_enc i j, F.addC_enc, fitTo_of_length (F.length_enc _ _),
    LinRep.stackStep, Matrix.add_apply, Matrix.sum_apply, Finset.sum_filter]

include hP in
/-- One coded update computes the simultaneous return recursion entrywise. -/
theorem stackStepS_code :
    stackStepS F z (repCode F z g R P) (stackCode F z g C) g R n =
      stackCode F z g (P.stackStep C) := by
  unfold stackStepS
  conv_rhs => unfold stackCode
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h] at ht'
    · exact h
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  have hk : t / (n * n) < 2 * g + 1 := (Nat.div_lt_iff_lt_mul hnn).2 ht'
  have hi : t % (n * n) / n < n := (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt _ hnn)
  have hj : t % (n * n) % n < n := Nat.mod_lt _ hn
  let h := stackMarker g (t / (n * n))
  have he : (filterMem g h : ℕ) = t / (n * n) := by
    change (filterMem g (stackMarker g (t / (n * n))) : ℕ) = t / (n * n)
    rw [stackMarker, dite_eq_left hk, Equiv.apply_symm_apply]
  rw [padRect, dite_eq_left ⟨hi, hj⟩]
  change _ = F.enc z (P.stackStep C h ⟨_, hi⟩ ⟨_, hj⟩)
  simpa only [he] using stackEntryS_code P C hP h ⟨_, hi⟩ ⟨_, hj⟩

private theorem stackInitS_code (g n : ℕ) :
    stackInitS F z g n = stackCode F z g (fun _ => (0 : Matrix (Fin n) (Fin n) (F.K z))) := by
  unfold stackInitS stackCode
  refine List.flatMap_congr fun i _ => ?_
  rw [F.zero_eq]
  simp [padRect]

include hP in
/-- The coded iteration computes all the return matrices. -/
theorem stackRunS_code :
    stackRunS F z (repCode F z g R P) g R n = stackCode F z g P.stackMat := by
  rw [stackRunS, LinRep.stackMat, Fintype.card_prod, Fintype.card_fin, stackInitS_code]
  have he (k : ℕ) : loopN (fun _ c => stackStepS F z (repCode F z g R P) c g R n) k
      (stackCode F z g (fun _ => (0 : Matrix (Fin n) (Fin n) (F.K z)))) =
      stackCode F z g (P.stackIter k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [loopN_succ, ih, stackStepS_code P _ hP, LinRep.stackIter]
  exact he (n * n)

end Spec

section Polytime

variable {F} {Z X C : List Bool → List Bool} {G R N H L I J : List Bool → ℕ}

/-- A return matrix entry can be read in polynomial time. -/
theorem stackAtS_FP (hZ : Z ∈ FP) (hC : C ∈ FP) (hN : UnaryFn N)
    (hH : UnaryFn H) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => stackAtS F (Z q) (N q) (C q) (H q) (I q) (J q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hC ((hH.mul (hN.mul hN)).add ((hI.mul hN).add hJ))

private theorem stackTermS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP)
    (hR : UnaryFn R) (hN : UnaryFn N) (hH : UnaryFn H) (hL : UnaryFn L)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => stackTermS F (Z q) (X q) (C q) (R q) (N q) (H q) (L q) (I q) (J q)) ∈ FP := by
  let A q := stackAtS F (Z q) (N q) (C q) (H q)
  let B q := trE F (Z q) (X q) (R q) (L q)
  let Cd q := stackAtS F (Z q) (N q) (C q) (L q + 1)
  let E q := trE F (Z q) (X q) (R q) (invLetterNum (L q))
  have hA : EntriesFP A := fun hQ hI hJ => stackAtS_FP
    (mem_FP_comp hQ hZ) (mem_FP_comp hQ hC) (hN.comp hQ) (hH.comp hQ) hI hJ
  have hB : EntriesFP B := fun hQ hI hJ => trE_FP
    (mem_FP_comp hQ hZ) (mem_FP_comp hQ hX) (hR.comp hQ) (hL.comp hQ) hI hJ
  have hCd : EntriesFP Cd := fun hQ hI hJ => stackAtS_FP
    (mem_FP_comp hQ hZ) (mem_FP_comp hQ hC) (hN.comp hQ)
    ((hL.add (UnaryFn.const 1)).comp hQ) hI hJ
  have hE : EntriesFP E := fun hQ hI hJ => trE_FP
    (mem_FP_comp hQ hZ) (mem_FP_comp hQ hX) (hR.comp hQ)
    ((invLetterNum_unary hL).comp hQ) hI hJ
  let AB q := matMulAtS F (Z q) (N q) (A q) (B q)
  let ABC q := matMulAtS F (Z q) (N q) (AB q) (Cd q)
  let ABCE q := matMulAtS F (Z q) (N q) (ABC q) (E q)
  have hAB : EntriesFP AB := hA.mul hB hZ hN
  have hABC : EntriesFP ABC := hAB.mul hCd hZ hN
  have hABCE : EntriesFP ABCE := hABC.mul hE hZ hN
  exact FPPred.ite_mem_FP (FPPred.eq hH ((invLetterNum_unary hL).add (UnaryFn.const 1)))
    (F.zero_FP' hZ) (hABCE id_mem_FP hI hJ)

private theorem stackEntryS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn R) (hN : UnaryFn N) (hH : UnaryFn H) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => stackEntryS F (Z q) (X q) (C q) (G q) (R q) (N q) (H q) (I q) (J q)) ∈ FP :=
  fitTo_mem_FP (F.w_unary.comp hZ) (F.addC_FP hZ (diagEntryS_FP hZ hI hJ)
    (F.sumC_FP hZ ((UnaryFn.const 2).mul hG)
      (stackTermS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
        (mem_FP_comp pairFst_mem_FP hC) (hR.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)
        (hH.comp pairFst_mem_FP) UnaryFn.idx (hI.comp pairFst_mem_FP) (hJ.comp pairFst_mem_FP))))

private theorem stackStepS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hC : C ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn R) (hN : UnaryFn N) :
    (fun q => stackStepS F (Z q) (X q) (C q) (G q) (R q) (N q)) ∈ FP := by
  have hn := hN.comp pairFst_mem_FP
  have hs := hn.mul hn
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul (hN.mul hN))
    (stackEntryS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      (mem_FP_comp pairFst_mem_FP hC) (hG.comp pairFst_mem_FP) (hR.comp pairFst_mem_FP)
      hn (UnaryFn.idx.div hs) ((UnaryFn.idx.mod hs).div hn) ((UnaryFn.idx.mod hs).mod hn))

/-- The return matrices are computed in polynomial time on codes. -/
theorem stackRunS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn R) (hN : UnaryFn N) :
    (fun q => stackRunS F (Z q) (X q) (G q) (R q) (N q)) ∈ FP := by
  have hnn := hN.mul hN
  have hK := (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hnn
  exact loopN_mem_FP (step := fun q _ c => stackStepS F (Z q) (X q) c (G q) (R q) (N q))
    (stackStepS_FP (mem_FP_comp ctx₂_mem_FP hZ) (mem_FP_comp ctx₂_mem_FP hX)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hG.comp ctx₂_mem_FP)
      (hR.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP))
    (flatMap_range_mem_FP' hK (F.zero_FP' (mem_FP_comp pairFst_mem_FP hZ))) hnn
    (hK.mul (F.w_unary.comp hZ))
    (fun _ _ _ _ => length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _)
    (fun _ => length_flatMap_range_const _ _ _ fun _ => F.length_zero _)

end Polytime

end CanonFP
end Counting
