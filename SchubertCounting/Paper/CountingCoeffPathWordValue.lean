module

public import SchubertCounting.Paper.CountingCoeffPathWordProduct

/-!
# Exact product of the factors of a packed path

A padding slot contributes an identity. The same product loop handles reverse
order for row paths, moving the padding to the other end.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP CanonFP Matrix LinearProgramming

private theorem pathLoopCongr {B : Type*} (X Y : ℕ → B → B) (x : B) (d : ℕ)
    (h : ∀ i < d, X i = Y i) : loopN X d x = loopN Y d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [loopN_succ, loopN_succ, h d (Nat.lt_succ_self _),
        ih fun i hi => h i (hi.trans (Nat.lt_succ_self _))]

private theorem reversePathRange {B : Type*} (f : ℕ → B) (n : ℕ) :
    ((List.range n).map f).reverse = (List.range n).map (fun i => f (n - 1 - i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]

private theorem pathPaddedProduct {A B : Type*} [Monoid B] (f : A → B) (w : List A)
    {n : ℕ} (hn : w.length ≤ n) :
    ((List.range n).map fun i => w[i]?.elim 1 f).prod = (w.map f).prod := by
  induction w generalizing n with
  | nil => simp
  | cons x w ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, List.map_cons,
        List.prod_cons]
      exact congrArg (fun b => f x * b) (ih (by simpa using hn))

private theorem pathPaddedProduct_reverse {A B : Type*} [Monoid B] (f : A → B) (w : List A)
    {n : ℕ} (hn : w.length ≤ n) :
    (((List.range n).map fun i => w[i]?.elim 1 f).reverse).prod = (w.reverse.map f).prod := by
  induction w generalizing n with
  | nil => simp
  | cons x w ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.prod_append, List.prod_singleton, List.map_append]
      simpa [Function.comp_def] using congrArg (fun b => b * f x) (ih (by simpa using hn))

private theorem coeffWordFactorS_eq {F : FieldCode} {z : List Bool} {g m n A d : ℕ}
    (w : Word (Fin A)) (I : LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (L : Fin A × Bool → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (factor : ℕ → List Bool) (hL : ∀ l, factor (letIdx l) = sysCode F z (L l))
    {i : ℕ} (hi : i < d) :
    coeffWordFactorS A (wordCode A d w) (sysCode F z I) factor i =
      sysCode F z (w[i]?.elim I L) := by
  unfold coeffWordFactorS
  change (if slotS A (wordCode A d w) i = 0 then sysCode F z I
    else factor (slotS A (wordCode A d w) i - 1)) = _
  rw [slotS_wordCode w hi]
  unfold slotVal
  cases he : w[i]? with
  | none => simp
  | some l => simpa using hL l

/-- The padded chain realized by the word writer is the ordered matrix product
of its represented factors, reversed when required. -/
theorem coeffPathWordProductS_spec (F : FieldCode) (z : List Bool) {g base m n alphabet d : ℕ}
    (a : Fin g → ℤ) (w : Word (Fin alphabet)) (hw : w.length ≤ d) (reverse : Bool)
    (X : LinSystem (F.K z) (Fin g) (Fin base) (Fin n) (Fin n))
    (Xi : Matrix (Fin base) (Fin base) (SeriesField (F.K z) (Fin g) a))
    (hX₁ : X.square a * Xi = 1) (hX₂ : Xi * X.square a = 1)
    (I : LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (Ii : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin g) a))
    (hI₁ : I.square a * Ii = 1) (hI₂ : Ii * I.square a = 1)
    (hI : I.outMat a * Ii * I.inMat a = 1)
    (A : Fin alphabet × Bool → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (Ai : Fin alphabet × Bool → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin g) a))
    (hA : ∀ i, (A i).square a * Ai i = 1 ∧ Ai i * (A i).square a = 1)
    (factor : ℕ → List Bool) (hCode : ∀ l, factor (letIdx l) = sysCode F z (A l)) :
    ∃ (Y : LinSystem (F.K z) (Fin g) (Fin (coeffPathStates base m n d)) (Fin n) (Fin n))
      (Yi : Matrix (Fin (coeffPathStates base m n d)) (Fin (coeffPathStates base m n d))
        (SeriesField (F.K z) (Fin g) a)),
      coeffPathWordProductS F z (sysCode F z X) (wordCode alphabet d w) (sysCode F z I)
        factor g base m n alphabet d reverse = sysCode F z Y ∧
      Y.square a * Yi = 1 ∧ Yi * Y.square a = 1 ∧
      Y.outMat a * Yi * Y.inMat a = (X.outMat a * Xi * X.inMat a) *
        ((if reverse then w.reverse else w).map fun i => (A i).outMat a * Ai i *
            (A i).inMat a).prod := by
  let idx i := if reverse then d - 1 - i else i
  let T i := (w[idx i]?).elim I A
  let J i := (w[idx i]?).elim Ii Ai
  have hJ (i : ℕ) : (T i).square a * J i = 1 ∧ J i * (T i).square a = 1 := by
    unfold T J
    cases w[idx i]? with
    | none => exact ⟨hI₁, hI₂⟩
    | some l => exact hA l
  obtain ⟨Y, Yi, hY, hY₁, hY₂, hOut⟩ :=
    coeffPathProductS_spec F z a X Xi hX₁ hX₂ T J d fun i _ => hJ i
  refine ⟨Y, Yi, ?_, hY₁, hY₂, ?_⟩
  · unfold coeffPathWordProductS
    rw [← hY]
    unfold coeffPathProductS
    apply pathLoopCongr
    intro i hi
    have hIdx : idx i < d := by dsimp [idx]; split_ifs <;> omega
    funext state
    change coeffPathJoinStep F z (coeffWordFactorS alphabet (wordCode alphabet d w) (sysCode F z I)
      factor (idx i)) state g base m n
        (coeffPathSystemWidth F z g (coeffPathStates base m n d) n) i =
      coeffPathJoinStep F z (sysCode F z (T i)) state g base m n
        (coeffPathSystemWidth F z g (coeffPathStates base m n d) n) i
    rw [coeffWordFactorS_eq w I A factor hCode hIdx]
  · rw [hOut]
    congr 1
    let value i := (A i).outMat a * Ai i * (A i).inMat a
    have he : ((List.range d).map fun i => (T i).outMat a * J i * (T i).inMat a) =
        (List.range d).map (fun i => (w[idx i]?).elim 1 value) := by
      refine List.map_congr_left fun i _ => ?_
      unfold T J
      cases w[idx i]? with
      | none => exact hI
      | some l => rfl
    rw [he]
    cases reverse
    · exact pathPaddedProduct value w hw
    · change ((List.range d).map fun i => (w[d - 1 - i]?).elim 1 value).prod =
          (w.reverse.map value).prod
      rw [← reversePathRange (fun i => w[i]?.elim 1 value) d]
      exact pathPaddedProduct_reverse value w hw

end Counting
