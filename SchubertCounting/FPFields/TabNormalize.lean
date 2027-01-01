module

public import SchubertCounting.FPFields.TabOneCoords

/-! # Polynomial-time normalization of field tables and coordinate blocks -/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

/-- The old coordinates of the `i`-th vector of the identity-first basis: the code `u` of the
identity for `i = 0`, and otherwise the old basis vector in slot `binaryBasisSwap p i`. -/
def oldBasisVectorS (n p : ℕ) (u : List Bool) (i : ℕ) : List Bool :=
  if i = 0 then u else
    (List.range n).flatMap fun j => ucode 2 (if j = binaryBasisSwap p i then 1 else 0)

private theorem oldBasisVectorS_FP {N P I : List Bool → ℕ} {U : List Bool → List Bool}
    (hN : UnaryFn N) (hP : UnaryFn P) (hI : UnaryFn I) (hU : U ∈ FP) :
    (fun z => oldBasisVectorS (N z) (P z) (U z) (I z)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hI (UnaryFn.const 0)) hU
    (flatMap_range_mem_FP' hN (ucode_FP (UnaryFn.const 2)
      (UnaryFn.ite (FPPred.eq UnaryFn.index (binaryBasisSwap_unary hP hI).lift)
        (UnaryFn.const 1) (UnaryFn.const 0))))

private theorem oldBasisVectorS_eltEnc {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (p : Fin n) (hn : 0 < n)
    (hp : b.repr 1 p = 1) (i : Fin n) :
    oldBasisVectorS n p.val (eltEnc 2 b 1) i.val =
      eltEnc 2 b (binaryOneBasis b p hn i) := by
  rw [binaryOneBasis_apply b p hn hp]
  unfold oldBasisVectorS
  by_cases h : i.val = 0
  · rw [ite_eq_left h, ite_eq_left (show i = ⟨0, hn⟩ from Fin.ext h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (congrArg Fin.val e))]
    let j := Equiv.swap (⟨0, hn⟩ : Fin n) p i
    refine List.flatMap_congr fun k hk => ?_
    rw [show binaryBasisSwap p.val i.val = j.val from binaryBasisSwap_fin hn p i]
    change ucode 2 (if k = j.val then 1 else 0) = ucode 2 (crd b (b j) k).val
    have hb : bv b j.val = b j := by rw [bv, dite_eq_left j.isLt]
    rw [← hb, crd_bv b j.isLt]
    split_ifs <;> rfl

/-- Recompute the structure constants in an identity-first basis. -/
def binaryNormalizeTableS (n : ℕ) (tab : List Bool) : List Bool :=
  let u := tableIdentityS n tab
  let p := tableIdentityPivot n tab
  (List.range (n * n * n)).flatMap fun s =>
    let x := oldBasisVectorS n p u (s / n / n)
    let y := oldBasisVectorS n p u (s / n % n)
    ucode 2 (binaryOneCoord p u (tmul 2 n tab x y) (s % n))

/-- Recode an element using the identity-first basis of its given table. -/
def binaryNormalizeEltS (n : ℕ) (tab x : List Bool) : List Bool :=
  binaryOneCoordsS n (tableIdentityPivot n tab) (tableIdentityS n tab) x

/-- The recoded table and elements use the same identity-first basis of the original field. -/
theorem binaryNormalizeTableS_spec {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (hn : 0 < n) :
    let tab := tabEnc 2 n (tabOf b)
    ∃ b' : Module.Basis (Fin n) (ZMod 2) R, bv b' 0 = 1 ∧
      binaryNormalizeTableS n tab = tabEnc 2 n (tabOf b') ∧
      ∀ x, binaryNormalizeEltS n tab (eltEnc 2 b x) = eltEnc 2 b' x := by
  let tab := tabEnc 2 n (tabOf b)
  obtain ⟨hP, hOne⟩ := tableIdentityPivot_spec b hn
  let p : Fin n := ⟨tableIdentityPivot n tab, hP⟩
  let B := binaryOneBasis b p hn
  have hU : tableIdentityS n tab = eltEnc 2 b 1 := tableIdentityS_eltEnc b hn
  refine ⟨B, binaryOneBasis_zero b p hn hOne, ?_, ?_⟩
  · dsimp only [binaryNormalizeTableS, tabEnc]
    refine List.flatMap_congr fun s hs => ?_
    have hs' := List.mem_range.mp hs
    have hi : s / n / n < n := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (by nlinarith)
    let i : Fin n := ⟨s / n / n, hi⟩
    let j : Fin n := ⟨s / n % n, Nat.mod_lt _ hn⟩
    let k : Fin n := ⟨s % n, Nat.mod_lt _ hn⟩
    change ucode 2 (binaryOneCoord p.val (tableIdentityS n tab)
      (tmul 2 n tab (oldBasisVectorS n p.val (tableIdentityS n tab) i.val)
        (oldBasisVectorS n p.val (tableIdentityS n tab) j.val)) k.val) =
      ucode 2 (tabOf B i.val j.val k.val).val
    rw [hU, oldBasisVectorS_eltEnc b p hn hOne i, oldBasisVectorS_eltEnc b p hn hOne j,
      tmul_enc, binaryOneCoord_spec b p hn _ k]
    rw [tabOf, bv, dite_eq_left i.isLt, bv, dite_eq_left j.isLt, crd, dite_eq_left k.isLt]
  · intro x
    unfold binaryNormalizeEltS
    rw [hU]
    exact binaryOneCoordsS_eltEnc b p hn x

/-- Recode a family of equally wide field-element blocks. -/
def binaryNormalizeBlocksS (n q : ℕ) (tab code : List Bool) : List Bool :=
  let u := tableIdentityS n tab
  let p := tableIdentityPivot n tab
  (List.range q).flatMap fun i => binaryOneCoordsS n p u (blockOf (n * 2) code i)

end FPFields
