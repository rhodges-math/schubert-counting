module

public import SchubertCounting.FPFields.TabStr
public import SchubertCounting.FPLinearAlgebra.ExtCode
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite fields given by structure constants

A finite field of degree `N` over `𝔽_p` is given by the structure constants of a basis
`b₀ = 1, b₁, …, b_{N-1}` over `𝔽_p` (`FPFields.ValidTab`: a table of the field `GaloisField p N`).
Its elements are written by their coordinates in this basis, each a unary code of width `p`.
Products go through the structure constants (`FPFields.tmul`), the inverse of `a ≠ 0` solves the
system of multiplication by `a` over `𝔽_p` (`FPFields.tinv`). The operations use the table with
the entries `(0, j, k)` set to `δ_{jk}` (`FPFields.forceTab`); this changes no valid table, and
on any table the codes `a e₀` of the prime field (`FPFields.primEnc`) are closed under all
operations. `FPFields.robCode` (next file) uses this to code the fields for every input.

Every field of the tower constructions (the working field and the cyclic extensions, towers of prime
degree steps over `𝔽_p`) is given this way, with one code for towers of any height.
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra Finset

/-- **A valid table**: the code of the structure constants of a basis of `GaloisField p N` over
`𝔽_p` whose vector `0` is `1`. -/
def ValidTab (p : ℕ) [Fact p.Prime] (N : ℕ) (t : List Bool) : Prop :=
  ∃ b : Module.Basis (Fin N) (ZMod p) (GaloisField p N), bv b 0 = 1 ∧ t = tabEnc p N (tabOf b)

/-- A basis with `1` as vector `0` of a nontrivial algebra is not empty. -/
theorem pos_of_bv {F₀ R : Type*} [CommRing F₀] [CommRing R] [Nontrivial R] [Algebra F₀ R]
    {N : ℕ} {b : Module.Basis (Fin N) F₀ R} (h1 : bv b 0 = 1) : 0 < N := by
  by_contra h
  have h0 : bv b 0 = 0 := by unfold bv; rw [dite_eq_right (by omega)]
  exact zero_ne_one (h0.symm.trans h1)

/-- The entry `(i, j, k)` of the table `t` with the entries `(0, j, k)` set to `δ_{jk}`. -/
def fEnt (p N : ℕ) (t : List Bool) (i j k : ℕ) : ℕ :=
  (1 - i) * (1 - ((j - k) + (k - j))) + (1 - (1 - i)) * tv p N t i j k

/-- The table with the entries `(0, j, k)` set to `δ_{jk}`. -/
def forceTab (p N : ℕ) (t : List Bool) : List Bool :=
  tabEnc p N fun i j k => (fEnt p N t i j k : ZMod p)

/-- The entries of a forced table. -/
theorem forceTab_eq (p N : ℕ) (t : List Bool) : forceTab p N t = tabEnc p N fun i j k =>
    if i = 0 then (if j = k then 1 else 0) else (tv p N t i j k : ZMod p) := by
  unfold forceTab
  congr 1
  funext i j k
  unfold fEnt
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left rfl]
    by_cases hjk : j = k
    · rw [ite_eq_left hjk, hjk]; simp
    · rw [ite_eq_right hjk, show 1 - ((j - k) + (k - j)) = 0 by omega]; simp
  · rw [ite_eq_right hi.ne', show 1 - i = 0 by omega]; simp

/-- Table codes depend only on the entries with indices below `N`. -/
theorem tabEnc_congr {p N : ℕ} {T T' : ℕ → ℕ → ℕ → ZMod p}
    (h : ∀ i j k, i < N → j < N → k < N → T i j k = T' i j k) : tabEnc p N T = tabEnc p N T' := by
  refine List.flatMap_congr fun s hs => ?_
  have hs' := List.mem_range.mp hs
  have hN : 0 < N := by rcases Nat.eq_zero_or_pos N with h | h <;> simp_all
  have hi : s / N / N < N := by
    rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by nlinarith)
  rw [h _ _ _ hi (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)]

/-- **Forcing does not change a valid table.** -/
theorem forceTab_tabEnc {p N : ℕ} [NeZero p] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (b : Module.Basis (Fin N) (ZMod p) R) (h1 : bv b 0 = 1) :
    forceTab p N (tabEnc p N (tabOf b)) = tabEnc p N (tabOf b) := by
  rw [forceTab_eq]
  refine tabEnc_congr fun i j k hi hj hk => ?_
  split_ifs with h0 hjk
  · rw [h0, tabOf, h1, one_mul, crd_bv b hj]
    split_ifs <;> first | rfl | omega
  · rw [h0, tabOf, h1, one_mul, crd_bv b hj]
    split_ifs <;> first | rfl | omega
  · rw [tv_tabEnc _ hi hj hk, ZMod.natCast_zmod_val]

/-- The code of `a e₀` for `a ∈ 𝔽_p`. -/
def primEnc (p N : ℕ) (a : ZMod p) : List Bool :=
  (List.range N).flatMap fun i => ucode p (if i = 0 then a.val else 0)

section Prim

variable {p N : ℕ} [NeZero p]

/-- The pieces of `a e₀` have width `p`. -/
theorem length_primPiece (a : ZMod p) (i : ℕ) :
    (ucode p (if i = 0 then a.val else 0)).length = p := by
  split_ifs
  · exact length_ucode (ZMod.val_lt _).le
  · exact length_ucode (Nat.zero_le _)

/-- The code `a e₀` has length `N p`. -/
theorem length_primEnc (a : ZMod p) : (primEnc p N a).length = N * p :=
  length_flatMap_range_const _ _ _ fun i => length_primPiece a i

/-- The coordinates of `a e₀`. -/
theorem cv_primEnc (a : ZMod p) {i : ℕ} (hi : i < N) :
    cv p (primEnc p N a) i = if i = 0 then a.val else 0 := by
  rw [cv, primEnc, blockOf_flatMap (fun i => length_primPiece a i) _ _ hi, uval_ucode]

/-- Differences of prime field codes. -/
theorem subS_primEnc (a b : ZMod p) : subS p N (primEnc p N a) (primEnc p N b) =
    primEnc p N (a - b) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [cv_primEnc a hl', cv_primEnc b hl', val_sub_eq]
  split_ifs
  · rfl
  · rw [Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-- The zero test on prime field codes. -/
theorem isZeroS_primEnc (hN : 0 < N) (a : ZMod p) :
    isZeroS p N (primEnc p N a) = decide (a = 0) := by
  unfold isZeroS
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h l hl => ?_⟩
  · have := h 0 hN
    rw [cv_primEnc a hN, ite_eq_left rfl] at this
    exact (ZMod.val_eq_zero a).mp this
  · rw [cv_primEnc a hl, h, ZMod.val_zero]
    split_ifs <;> rfl

omit [NeZero p] in
/-- The code of `0`. -/
theorem zeroVecS_primEnc : zeroVecS p N = primEnc p N 0 :=
  List.flatMap_congr fun l _ => by rw [ZMod.val_zero]; split_ifs <;> rfl

omit [NeZero p] in
/-- The code of `1`. -/
theorem oneVecS_primEnc : oneVecS p N = primEnc p N 1 :=
  List.flatMap_congr fun l _ => by rw [ZMod.val_one_eq_one_mod]

/-- **Products of prime field codes** through a forced table. -/
theorem tmul_primEnc (t : List Bool) (a b : ZMod p) :
    tmul p N (forceTab p N t) (primEnc p N a) (primEnc p N b) = primEnc p N (a * b) := by
  refine List.flatMap_congr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  have hN : 0 < N := by omega
  rw [Finset.sum_eq_single 0 (fun i hi hi0 => Finset.sum_eq_zero fun j _ => by
      rw [cv_primEnc a (Finset.mem_range.mp hi), ite_eq_right hi0, zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr hN) h),
    Finset.sum_eq_single 0 (fun j hj hj0 => by
      rw [cv_primEnc b (Finset.mem_range.mp hj), ite_eq_right hj0, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr hN) h),
    cv_primEnc a hN, cv_primEnc b hN, forceTab_eq, tv_tabEnc _ hN hN hk']
  by_cases h : k = 0
  · subst h
    simp only [↓reduceIte, ZMod.val_one_eq_one_mod, Nat.mul_mod_mod, mul_one, ZMod.val_mul]
  · simp [h, Ne.symm h]

end Prim

/-- The inverse on codes for a table function `T`: `0` on the code of `0`, otherwise the solution
of the system of multiplication with right side the code of `1`. -/
def tinv (P Nn : List Bool → ℕ) (T : List Bool → List Bool) [hF : ∀ z, Fact (P z).Prime]
    (hP : UnaryFn P) (z x : List Bool) : List Bool :=
  if isZeroS (P z) (Nn z) x then zeroVecS (P z) (Nn z) else
    ((zmodCode P hP fun z => (hF z).out).solveS z (Nn z) (Nn z) (tmat (P z) (Nn z) (T z) x)
      (oneVecS (P z) (Nn z))).drop 1

end FPFields
