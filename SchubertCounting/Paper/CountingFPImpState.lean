module

public import SchubertCounting.Paper.CountingFPImpTestS

/-!
# The improving-product loop on codes

A state carries the retained chains, a returned improving word, or the outcome that the
span is closed. Both searches scan the retained chains and the matrix-unit directions in order.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

/-- The state retained between steps of the improving-product search. -/
abbrev ImpState (J : Type*) := Option (List J ⊕ List (List J))

/-- The number of bits available for the words in the search state. -/
def impPayloadLen (g N : ℕ) : ℕ := N + 1 + N * (N * (2 * g + 1))

/-- A search state has a three-bit tag followed by its words. -/
def packImpState (g N tag : ℕ) (w : List Bool) : List Bool :=
  ucode 3 (min tag 2) ++ fitTo (impPayloadLen g N) w

/-- The size of a packed search state is independent of its data. -/
theorem length_packImpState (g N tag : ℕ) (w : List Bool) :
    (packImpState g N tag w).length = 3 + impPayloadLen g N := by
  simp only [packImpState, List.length_append, length_fitTo, length_ucode
    ((min_le_right tag 2).trans (show 2 ≤ 3 by decide))]

/-- Reading the tag of a packed search state. -/
theorem uval_packImpState (g N tag : ℕ) (w : List Bool) (h : tag ≤ 2) :
    uval (packImpState g N tag w) = tag := by
  rw [packImpState, min_eq_left h]
  exact uval_ucode_append (by omega) _

/-- Reading the words of a packed search state. -/
theorem drop_packImpState (g N tag : ℕ) (w : List Bool) :
    (packImpState g N tag w).drop 3 = fitTo (impPayloadLen g N) w := by
  unfold packImpState
  exact List.drop_left' (length_ucode ((min_le_right tag 2).trans (by decide)))

/-- The code of a mathematical state of the improving-product search. -/
def impStateEnc (e h N : ℕ) : ImpState (Direction e h) → List Bool
  | none => packImpState (e * (h * h)) N 2 []
  | some (Sum.inl js) =>
    packImpState (e * (h * h)) N 1 (wordCode (e * (h * h)) N (chainWord js))
  | some (Sum.inr Rs) =>
    packImpState (e * (h * h)) N 0 (listCode (e * (h * h)) N (Rs.map chainWord))

/-- A state with retained chains stores their list code unchanged. -/
theorem drop_impStateEnc_retained {e h N : ℕ} (Rs : List (List (Direction e h)))
    (hRs : Rs.length ≤ N) :
    (impStateEnc e h N (some (Sum.inr Rs))).drop 3 =
      listCode (e * (h * h)) N (Rs.map chainWord) := by
  rw [impStateEnc, drop_packImpState]
  exact fitTo_of_length (length_listCode _ (by simpa using hRs))

/-- Read the word of an improving product, with the empty string for a state without a product. -/
def readImpWordS (g N : ℕ) (s : List Bool) : List Bool :=
  if uval s = 1 then (s.drop 3).take (N * (2 * g + 1)) else []

private theorem wordWidth_le_impPayload (g N : ℕ) : N * (2 * g + 1) ≤ impPayloadLen g N := by
  cases N with
  | zero => simp [impPayloadLen]
  | succ n =>
    have hm := Nat.mul_le_mul_right ((n + 1) * (2 * g + 1)) (Nat.succ_le_succ (Nat.zero_le n))
    simpa only [Nat.one_mul, impPayloadLen] using hm.trans (Nat.le_add_left _ _)

/-- Reading a state code returns the code of its improving product when present. -/
theorem readImpWordS_impStateEnc {e h N : ℕ} (s : ImpState (Direction e h)) :
    readImpWordS (e * (h * h)) N (impStateEnc e h N s) =
      match s with
      | some (Sum.inl js) => wordCode (e * (h * h)) N (chainWord js)
      | _ => [] := by
  rcases s with - | js | Rs
  · simp [impStateEnc, readImpWordS, uval_packImpState]
  · rw [impStateEnc, readImpWordS, uval_packImpState _ _ _ _ (by decide), ite_eq_left rfl,
      drop_packImpState]
    simp only [fitTo, List.take_take, min_eq_left (wordWidth_le_impPayload _ _)]
    rw [List.take_append_of_le_length (by rw [length_wordCode]),
      List.take_of_length_le (by rw [length_wordCode])]
  · simp [impStateEnc, readImpWordS, uval_packImpState]

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- The earliest retained-chain and direction pair giving an improving product. -/
def firstImprovingS (O : CanonOps F G D (fun _ _ => 0)) (z s ys rows : List Bool)
    (e m n h N : ℕ) : ℕ :=
  let g := e * (h * h)
  firstIdx (fun i => testImprovingS O z s ys (wordAt g N rows (i / g)) e m n h N (2 * (i % g)) =
    true) (uval rows * g)

/-- The earliest pair extending the retained span. -/
def firstRetainS (O : CanonOps F G D (fun _ _ => 0)) (z s ys rows : List Bool)
    (e m n h N : ℕ) : ℕ :=
  let g := e * (h * h)
  firstIdx (fun i =>
    testRetainS O z s ys rows (wordAt g N rows (i / g)) e m n h N (2 * (i % g)) = true)
    (uval rows * g)

/-- One step on a coded search state. -/
def impStepS (O : CanonOps F G D (fun _ _ => 0)) (z s ys state : List Bool)
    (e m n h N : ℕ) : List Bool :=
  if uval state = 0 then
    let g := e * (h * h)
    let rows := state.drop 3
    let bound := uval rows * g
    let j := firstImprovingS O z s ys rows e m n h N
    if j < bound then
      packImpState g N 1 (appS g N (wordAt g N rows (j / g)) (2 * (j % g)))
    else
      let j := firstRetainS O z s ys rows e m n h N
      if j < bound then
        packImpState g N 0 (appendWordS g N rows (appS g N (wordAt g N rows (j / g)) (2 * (j % g))))
      else packImpState g N 2 []
  else state

/-- Each search step preserves the length of its state. -/
theorem impStepS_length (O : CanonOps F G D (fun _ _ => 0)) (z s ys state : List Bool)
    (e m n h N : ℕ)
    (hs : state.length = 3 + impPayloadLen (e * (h * h)) N) :
    (impStepS O z s ys state e m n h N).length = 3 + impPayloadLen (e * (h * h)) N := by
  simp only [impStepS]
  split_ifs <;> first | apply length_packImpState | exact hs

/-- A returned product or a closed-span outcome stays unchanged in further steps. -/
theorem impStepS_stop (O : CanonOps F G D (fun _ _ => 0)) (z s ys state : List Bool)
    (e m n h N : ℕ)
    (hs : uval state ≠ 0) : impStepS O z s ys state e m n h N = state := by
  rw [impStepS, ite_eq_right hs]

/-- The initial coded state of the improving-product search. -/
def initImpStateS (e h N : ℕ) : List Bool :=
  let g := e * (h * h)
  packImpState g N 0 (appendWordS g N (emptyRowsS g N) (emptyW g N))

/-- Initially only the empty chain is retained. -/
theorem initImpStateS_eq (e h N : ℕ) (hN : 0 < N) :
    initImpStateS e h N = impStateEnc e h N (some (Sum.inr [[]])) := by
  simp [initImpStateS, impStateEnc, emptyW_eq, emptyRowsS_eq,
    appendWordS_listCode [] hN, chainWord]

/-- **The improving-product query on codes.** The output lists directions in application order. -/
def impRunS (O : CanonOps F G D (fun _ _ => 0)) (z s ys : List Bool) (e m n h : ℕ) : List Bool :=
  let N := n * h + 2
  readImpWordS (e * (h * h)) N
    (loopN (fun _ state => impStepS O z s ys state e m n h N) (n * h + 1) (initImpStateS e h N))

end FPNormRank

end Counting
