module

public import SchubertCounting.Paper.CountingFixedJoinDetOrderStepSpec
public import SchubertCounting.Paper.CountingFixedJoinScalarOrderSpec

/-! # Exact decoding of the packed determinant computation -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix FPLinearAlgebra LinearProgramming

variable (F : FieldCode) {z : List Bool} {l r hX hY s : ℕ}
variable (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
  (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z)) (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
  (eX : Fin hX) (eY : Fin hY) (CX CY : List Bool)
  (width : ℕ) (costX : Fin l → ℤ) (costY : Fin r → ℤ)

local notation "shape" => productShapeOf (l := l) (r := r) eX eY
local notation "U" => productDetWordWidth shape s width
local notation "cap" => productDetStateWidth shape s width
local notation "V" => scalarProductWordWidth shape s (width + 1)
local notation "X" => FPNormRank.subCode F z l hX TX
local notation "Y" => FPNormRank.subCode F z r hY TY
local notation "B" => productAffineCode F C
local notation "empty" => List.replicate (s * s) false
local notation "typedLoop" => productDetOrderLoop C TX TY eX eY width costX costY
local notation "packedStep" =>
    (fun j state => fitTo cap (productDetStepS F z B X Y CX CY shape s width j state))
local notation "packedInit" => packProductDetState (word U 0) empty empty
local notation "packedOrder" => productDetOrderS F z B X Y CX CY shape s width

private theorem productDetLoop_next {j : ℕ} (out : OrderPrefix s (j + 1)) (d' : ℤ)
    (h : typedLoop (j + 1) = some (out, d')) :
    ∃ (pre : OrderPrefix s j) (a : ℤ) (p : Fin s × Fin s) (b : ℤ),
      typedLoop j = some (pre, a) ∧ selectFullPrefix pre C TX TY eX eY = some p ∧
      (let v : Fin (j + 1) → F.K z := Pi.single (Fin.last j) 1
       productScalarOrders ((pre.extend p).coefficients C) TX TY eX eY width costX costY v [v] =
          some [(b : WithTop ℤ)]) ∧
      out = pre.extend p ∧ d' = a - b := by
  cases hPrev : typedLoop j with
  | none => simp [productDetOrderLoop, hPrev] at h
  | some prev =>
      rcases prev with ⟨pre, a⟩
      cases hP : selectFullPrefix pre C TX TY eX eY with
      | none => simp [productDetOrderLoop, hPrev, hP] at h
      | some p =>
          cases hQ : productScalarOrders ((pre.extend p).coefficients C) TX TY eX eY
              width costX costY
              (Pi.single (Fin.last j) 1) [Pi.single (Fin.last j) 1] with
          | none => simp [productDetOrderLoop, hPrev, hP, hQ] at h
          | some orders =>
              cases orders with
              | nil => simp [productDetOrderLoop, hPrev, hP, hQ] at h
              | cons b tail =>
                  cases tail with
                  | cons c tail => simp [productDetOrderLoop, hPrev, hP, hQ] at h
                  | nil =>
                      cases b using WithTop.recTopCoe with
                      | top => simp [productDetOrderLoop, hPrev, hP, hQ] at h
                      | coe b =>
                          have he : pre.extend p = out ∧ a - b = d' := by
                            simpa [productDetOrderLoop, hPrev, hP, hQ] using h
                          exact ⟨pre, a, p, b, rfl, hP, hQ, he.1.symm, he.2.symm⟩

private theorem productDetStateS_prefix
    (hCode : ProductDetScalarCodeSpec F TX TY eX eY CX CY width costX costY s)
    (j : ℕ) (hjs : j ≤ s) (pre : OrderPrefix s j) (a : ℤ)
    (hLoop : typedLoop j = some (pre, a)) :
    ∃ rows cols : List Bool, rows.length = s * s ∧ cols.length = s * s ∧ pre.Readback rows cols ∧
      loopN packedStep j packedInit = packProductDetState (word U a) rows cols ∧
      |a| ≤ (j : ℤ) * (2 : ℤ) ^ (V - 1) := by
  induction j generalizing a with
  | zero =>
      change some ((⟨Fin.elim0, Fin.elim0⟩ : OrderPrefix s 0), (0 : ℤ)) = some (pre, a) at hLoop
      cases hLoop
      exact ⟨empty, empty, List.length_replicate, List.length_replicate,
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, rfl, by simp⟩
  | succ j ih =>
      obtain ⟨prior, a₀, p, b, hPrev, hP, hQ, rfl, rfl⟩ :=
        productDetLoop_next F C TX TY eX eY width costX costY pre a hLoop
      obtain ⟨rows, cols, hR, hC, hRead, hState, hBound⟩ :=
        ih (Nat.le_of_succ_le hjs) prior a₀ hPrev
      let v : Fin (j + 1) → F.K z := Pi.single (Fin.last j) 1
      have hFit := (hCode (Nat.succ_pos j) hjs ((prior.extend p).coefficients C) v hQ).1.mono
        (scalarProductWordWidth_mono shape (width + 1) hjs)
      refine ⟨productPrefixStoreS s j rows p.1.val, productPrefixStoreS s j cols p.2.val,
        productPrefixStoreS_length _ _ _ _, productPrefixStoreS_length _ _ _ _,
        hRead.extend hjs p, ?_, ?_⟩
      · rw [loopN_succ, hState]
        exact productDetStepS_enc F C TX TY eX eY CX CY width costX costY hCode
          prior hjs rows cols hR hC hRead p hP a₀ b hQ
      · have he : |a₀ - b| ≤ |a₀| + |b| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a₀ (-b)
        have hSum := he.trans (add_le_add hBound hFit.le)
        simpa only [Nat.cast_succ, add_mul, one_mul] using hSum

private theorem productDetWordWidth_fits (d : ProductJoinCodeShape) (s width : ℕ) {a : ℤ}
    (ha : |a| ≤ (s : ℤ) * (2 : ℤ) ^ (scalarProductWordWidth d s (width + 1) - 1)) :
    Fits (productDetWordWidth d s width) a := by
  let V₀ := scalarProductWordWidth d s (width + 1)
  have hs : (s : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
  change |a| < (2 : ℤ) ^ (productDetWordWidth d s width - 1)
  calc
    |a| ≤ (s : ℤ) * (2 : ℤ) ^ (V₀ - 1) := ha
    _ < (2 : ℤ) ^ s * (2 : ℤ) ^ (V₀ - 1) := mul_lt_mul_of_pos_right hs (by positivity)
    _ = (2 : ℤ) ^ (s + (V₀ - 1)) := (pow_add _ _ _).symm
    _ ≤ (2 : ℤ) ^ (productDetWordWidth d s width - 1) := by
      apply pow_le_pow_right₀ (by decide)
      change s + (V₀ - 1) ≤ V₀ + s + 1 - 1
      omega

/-- A successful typed run has the same packed finite or infinite result.
A finite result fits the signed output width. -/
theorem productDetOrderS_enc_of_typed
    (hCode : ProductDetScalarCodeSpec F TX TY eX eY CX CY width costX costY s)
    {d : WithTop ℤ} (hRun : productDetOrder C TX TY eX eY width costX costY = some d) :
    packedOrder = productScalarRowCode U (some d) ∧ ∀ a : ℤ, d = ↑a → Fits U a := by
  have hTest := productZeroBaseFullS_enc F C TX TY eX eY
  cases hBase : productBaseFull C TX TY eX eY
  · have he := Option.some.inj
      ((productDetOrder_eq_top_of_singular C TX TY eX eY width costX costY hBase).symm.trans hRun)
    subst d
    exact ⟨by simp [productDetOrderS, hTest, hBase, productScalarRowCode],
      fun _ ha => (WithTop.top_ne_coe ha).elim⟩
  · rw [productDetOrder, ite_eq_left hBase, Option.map_eq_some_iff] at hRun
    obtain ⟨⟨pre, a⟩, hLoop, rfl⟩ := hRun
    obtain ⟨rows, cols, _, _, _, hState, hBound⟩ :=
      productDetStateS_prefix F C TX TY eX eY CX CY width costX costY hCode s le_rfl pre a hLoop
    have hState' : productDetStateS F z B X Y CX CY shape s width =
        packProductDetState (word U a) rows cols := hState
    refine ⟨?_, fun b he => WithTop.coe_eq_coe.mp he ▸
        productDetWordWidth_fits shape s width hBound⟩
    simp only [productDetOrderS, hTest, hBase, ite_true, hState', packProductDetState_success,
      packProductDetState_order _ _ _ _ (length_word _ _), productScalarRowCode]

/-- Decode the two tags and signed payload of a determinant result. -/
def productDetOrderValueS (out : List Bool) : Option (WithTop ℤ) :=
  if out[0]?.getD false then
    if out[1]?.getD false then some (wordInt (out.drop 2) : WithTop ℤ)
    else some ⊤
  else none

end Counting.FixedJoin
