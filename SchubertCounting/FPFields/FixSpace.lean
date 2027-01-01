module

public import SchubertCounting.FPFields.ExtTabStr

/-!
# Fixed spaces of iterated `p`-th power maps by linear algebra over `𝔽_p`

Let `R` be a commutative algebra of characteristic `p` with a basis `b` over `𝔽_p` of size `M`,
`b₀ = 1`. The map `x ↦ x^{p^k} - x` is `𝔽_p`-linear; its matrix on coordinates
(`FPFields.fixMat`, entry `(r, c)` = coordinate `r` of `b_c^{p^k} - b_c`) is computed from the
multiplication table. Its kernel, by Gauss–Jordan elimination over `𝔽_p`
(`FPLinearAlgebra.FieldCode.kerS` for `FPLinearAlgebra.zmodCode`), is the space of elements fixed
by `x ↦ x^{p^k}` (`FPFields.rowsKill_iff_fixed`).

`FPFields.pickRow` chooses the first free row of the kernel basis with a nonzero coordinate at an
index `≥ B₀`: either it gives a fixed element with such a coordinate (`FPFields.pickRow_lt`), or
every fixed element vanishes at all indices `≥ B₀` (`FPFields.pickRow_eq`).
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra Finset

section Pick

variable {K : Type*} [Field K] [DecidableEq K]

/-- The kernel basis of `A` on the square `M × M` (rows of free columns). -/
def kerB (A : ℕ → ℕ → K) (M : ℕ) : ℕ → ℕ → K :=
  kerMat (gjRun M M A) M (rowStart (gjRun M M A) M M)

/-- The first free row of a kernel basis with a nonzero coordinate at an index `≥ B₀`. -/
def pickRow (KM : ℕ → ℕ → K) (M B₀ : ℕ) : ℕ :=
  firstIdx (fun f => KM f f ≠ 0 ∧ ∃ b < M, B₀ ≤ b ∧ KM f b ≠ 0) M

variable (A : ℕ → ℕ → K) (M B₀ : ℕ)

/-- A row with a nonzero diagonal entry is the row of a free column. -/
theorem free_of_diag {f : ℕ} (h : kerB A M f f ≠ 0) :
    pivAt (gjRun M M A) M (rowStart (gjRun M M A) M M) f = rowStart (gjRun M M A) M M := by
  unfold kerB at h
  rw [kerMat_self] at h
  by_contra hne
  exact h (by rw [ite_eq_right hne])

/-- **A picked row is a fixed vector with a nonzero coordinate at an index `≥ B₀`.** -/
theorem pickRow_lt (h : pickRow (kerB A M) M B₀ < M) :
    RowsKill A M M (kerB A M (pickRow (kerB A M) M B₀)) ∧
      ∃ b < M, B₀ ≤ b ∧ kerB A M (pickRow (kerB A M) M B₀) b ≠ 0 := by
  have hs := firstIdx_spec h
  exact ⟨rowsKill_kerMat A M M h (free_of_diag A M hs.1), hs.2⟩

/-- **If no row is picked, every vector of the kernel vanishes at the indices `≥ B₀`.** -/
theorem pickRow_eq (h : pickRow (kerB A M) M B₀ = M) {x : ℕ → K} (hx : RowsKill A M M x)
    {b : ℕ} (hb : b < M) (hB : B₀ ≤ b) : x b = 0 := by
  rw [eq_sum_kerMat A M M hx hb]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hfM := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  have hfree := (Finset.mem_filter.mp hf).2
  have hnot := not_of_lt_firstIdx (p := fun f => kerB A M f f ≠ 0 ∧
    ∃ b < M, B₀ ≤ b ∧ kerB A M f b ≠ 0) (n := M) (i := f) (by unfold pickRow at h; omega)
  have hdiag : kerB A M f f ≠ 0 := by
    unfold kerB; rw [kerMat_self, ite_eq_left hfree]; exact one_ne_zero
  have : kerB A M f b = 0 := by
    by_contra hne
    exact hnot ⟨hdiag, b, hb, hB, hne⟩
  unfold kerB at this
  rw [this, mul_zero]

end Pick

section Fixed

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] [CharP R p]
  {M : ℕ} (b : Module.Basis (Fin M) (ZMod p) R)

/-- Iterated `p`-th powers of a combination of basis vectors. -/
theorem sum_smul_pow (x : ℕ → ZMod p) (k : ℕ) :
    (∑ c ∈ range M, x c • bv b c) ^ p ^ k = ∑ c ∈ range M, x c • (bv b c) ^ p ^ k := by
  have : ExpChar R p := ExpChar.prime hp.out
  rw [← iterateFrobenius_def (R := R) (p := p), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [iterateFrobenius_def, smul_pow, ZMod.pow_card_pow]

/-- **The kernel of the matrix of `x ↦ x^{p^k} - x` is the space of fixed elements.** -/
theorem rowsKill_iff_fixed (k : ℕ) (x : ℕ → ZMod p) :
    RowsKill (fun r c => crd b (bv b c ^ p ^ k - bv b c) r) M M x ↔
      (∑ c ∈ range M, x c • bv b c) ^ p ^ k = ∑ c ∈ range M, x c • bv b c := by
  have hrow : ∀ r, ∑ c ∈ range M, crd b (bv b c ^ p ^ k - bv b c) r * x c =
      crd b ((∑ c ∈ range M, x c • bv b c) ^ p ^ k - ∑ c ∈ range M, x c • bv b c) r := by
    intro r
    rw [sum_smul_pow, ← Finset.sum_sub_distrib, crd_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← smul_sub, crd_smul, mul_comm]
  have h0 : ∀ r, crd b (0 : R) r = 0 := fun r => by unfold crd; split_ifs <;> simp
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine eq_of_crd b fun r hr => ?_
    rw [← hrow, h r hr, h0]
  · intro h r _
    rw [hrow, h, sub_self, h0]

end Fixed

/-! ### Codes -/

/-- The code of basis vector `c`. -/
def unitS (p M c : ℕ) : List Bool :=
  (List.range M).flatMap fun i => ucode p (if i = c then 1 % p else 0)

/-- **The matrix of `x ↦ x^{p^k} - x` on codes**, row by row. -/
def fixMat (p M : ℕ) (t : List Bool) (k : ℕ) : List Bool :=
  (List.range (M * M)).flatMap fun s =>
    blockOf p (subS p M (tfrob p M t (unitS p M (s % M)) k) (unitS p M (s % M))) (s / M)

/-- The picked row on codes of a kernel basis (`zmodCode` codes). -/
def pickS (p M B₀ : ℕ) (ks : List Bool) : ℕ :=
  firstIdx (fun f => uval (blockOf p ks (f * M + f)) ≠ 0 ∧
    ∃ b < M, B₀ ≤ b ∧ uval (blockOf p ks (f * M + b)) ≠ 0) M

/-- The code of a basis vector. -/
theorem unitS_eq {p : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod p) R] {M : ℕ}
    (b : Module.Basis (Fin M) (ZMod p) R) {c : ℕ} (hc : c < M) :
    unitS p M c = eltEnc p b (bv b c) := by
  refine List.flatMap_congr fun i _ => ?_
  rw [crd_bv b hc]
  split_ifs
  · rw [ZMod.val_one_eq_one_mod]
  · rw [ZMod.val_zero]

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
  {M : ℕ} (b : Module.Basis (Fin M) (ZMod p) R)

/-- **The matrix of `x ↦ x^{p^k} - x` is computed on codes.** -/
theorem fixMat_enc (hM : 0 < M) (h1 : bv b 0 = 1) (k : ℕ) :
    fixMat p M (tabEnc p M (tabOf b)) k = (List.range (M * M)).flatMap fun s =>
      ucode p (crd b (bv b (s % M) ^ p ^ k - bv b (s % M)) (s / M)).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine List.flatMap_congr fun s hs => ?_
  have hs' := List.mem_range.mp hs
  have hm : s % M < M := Nat.mod_lt _ hM
  have hd : s / M < M := Nat.div_lt_of_lt_mul hs'
  rw [unitS_eq b hm, tfrob_enc b hM h1, subS_eltEnc, eltEnc, blockOf_flatMap
    (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hd]

variable (P : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- Reading the picked row on codes of a kernel basis. -/
theorem pickS_matEnc (z : List Bool) (KM : ℕ → ℕ → ZMod (P z)) (M B₀ : ℕ) :
    pickS (P z) M B₀ ((zmodCode P hP fun z => (hF z).out).matEnc z KM M M) =
      pickRow KM M B₀ := by
  unfold pickS pickRow
  refine firstIdx_congr fun f hf => ?_
  have hblk : ∀ c < M, uval (blockOf (P z) ((zmodCode P hP fun z => (hF z).out).matEnc z KM M M)
      (f * M + c)) = (KM f c).val := fun c hc => by
    have h := FieldCode.blockOf_matEnc (zmodCode P hP fun z => (hF z).out) z KM hf hc
    exact (congrArg uval h).trans (uval_ucode _ _)
  rw [hblk f hf, Ne, ZMod.val_eq_zero]
  refine and_congr Iff.rfl ⟨fun ⟨c, hc, hB, h⟩ => ⟨c, hc, hB, ?_⟩,
    fun ⟨c, hc, hB, h⟩ => ⟨c, hc, hB, ?_⟩⟩
  · rwa [hblk c hc, Ne, ZMod.val_eq_zero] at h
  · rwa [hblk c hc, Ne, ZMod.val_eq_zero]

/-- A row of an encoded square matrix is the code of the row. -/
theorem blockOf_matEnc_row (F : FieldCode) (z : List Bool) (KM : ℕ → ℕ → F.K z) {M f : ℕ}
    (hf : f < M) : blockOf (M * F.w z) (F.matEnc z KM M M) f = F.vecEnc z (KM f) M := by
  have h : F.matEnc z KM M M = (List.range M).flatMap fun a => F.vecEnc z (KM a) M := by
    unfold FieldCode.matEnc
    rw [flatMap_range_mul]
    refine List.flatMap_congr fun a _ => List.flatMap_congr fun k hk => ?_
    have := FieldCode.div_mod_pos (a := a) (List.mem_range.mp hk)
    rw [this.1, this.2]
  rw [h, blockOf_flatMap (fun _ => F.length_vecEnc _ _ _) _ _ hf]

end FPFields
