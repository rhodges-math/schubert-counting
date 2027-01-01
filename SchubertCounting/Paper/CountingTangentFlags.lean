module

public import SchubertCounting.Paper.CountingTangentShear
public import SchubertCounting.Paper.CountingShearsUpper

/-!
# Multiplication on flags in matrices

A flag is `g E•` for an invertible block matrix `g`; its tangent vectors are variations `δg`
modulo `g 𝔟⁺`. A covector at the flag is a matrix `κ` acting by `btr (κ δg)` with `κ g` strictly
upper triangular (`IsStrictUpperTri`), exactly the condition that it vanishes on `g 𝔟⁺`
(`btr_mul_eq_zero_of_strictUpper`). The tensor `π_F = ψ_F r₀ ψ_F*` sends such `κ` to the
variation `r₀(g κ) g`.

* `altForm_mul_flag` is the multiplication formula on representatives: for a representative `f` of
  `F`, the variation `π_g (f κ) f` of `g f` is `r₀(g f κ) (g f) - g (r₀(f κ g) f)`, the difference
  of the tensors at `g F` and transported from `F`.
* `btr_rzero_coord`: at the coordinate flag `E•` the tensor vanishes.
* `btr_altForm_adjSwap`: the term of the multiplication formula for a selected exchange `P_{s_i}`
  pairs to zero against covectors whose transported entry in the simple lower block `(i + 1, i)`
  vanishes (used with the stabilizer property of the suffix for the tensor of a chart). -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

/-- `M` is strictly block upper triangular. -/
def IsStrictUpperTri {α : Type*} [Zero α] (M : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin n, j ≤ i → M i j = 0

/-- **The multiplication formula on representatives.** For a representative `f` of a flag `F` and a
covector `f κ` at `g`, the transported tensor of `g` is the tensor at `g F` minus the transport of
the tensor at `F`. -/
theorem altForm_mul_flag {α : Type*} [Ring α] (g f κ : Matrix (Fin n) (Fin n) α) :
    altForm g (f * κ) * f =
      rzero (g * f * κ) * (g * f) - g * (rzero (f * (κ * g)) * f) := by
  simp only [altForm, sub_mul, Matrix.mul_assoc]

variable {R : Type*} [CommRing R] {h : ℕ}

/-- A strictly upper matrix pairs to zero with every upper matrix: covectors at `g E•` vanish on
`g 𝔟⁺`. -/
theorem btr_mul_eq_zero_of_strictUpper {M β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsStrictUpperTri M) (hβ : IsUpper β) : btr (M * β) = 0 := by
  rw [btr_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with hik | hik
  · rw [hβ k i hik, Matrix.mul_zero, Matrix.trace_zero]
  · rw [hM i k hik, Matrix.zero_mul, Matrix.trace_zero]

/-- **The tensor vanishes at the coordinate flag**: for covectors `κ, κ'` at `E•`,
`⟨κ', r₀(κ)⟩ = 0`. -/
theorem btr_rzero_coord {κ κ' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hκ : IsStrictUpperTri κ) (hκ' : IsStrictUpperTri κ') : btr (κ' * rzero κ) = 0 := by
  have hr : rzero κ = κ := by
    ext i j : 1
    rw [rzero, Matrix.sub_apply, projGt_apply, projLt_apply]
    rcases lt_or_ge i j with hij | hij
    · simp [hij, not_lt.mpr hij.le]
    · rw [hκ i j hij]; simp
  rw [hr]
  exact btr_mul_eq_zero_of_strictUpper hκ' fun r c hcr => hκ r c hcr.le

/-- The trace pairing on blocks is nondegenerate. -/
theorem eq_zero_of_trace_mul {N : Matrix (Fin h) (Fin h) R}
    (hN : ∀ M : Matrix (Fin h) (Fin h) R, (N * M).trace = 0) : N = 0 := by
  ext a b
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq'] using hN (Matrix.single b a 1)

/-- The block trace of a product with `r₀`, entrywise:
`tr (A r₀(B)) = ∑_{i,k} sgn(k - i) tr (A_{ki} B_{ik})`. -/
theorem btr_mul_rzero (A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (A * rzero B) = ∑ i, ∑ k, sgnDiff i k • (A k i * B i k).trace := by
  rw [btr_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [rzero_apply, Matrix.mul_smul, Matrix.trace_smul]

/-- `sgn(k - i)` depends only on the relative order of `i, k`. -/
theorem sgnDiff_congr {i k i' k' : Fin n} (h₁ : i < k ↔ i' < k') (h₂ : k < i ↔ k' < i') :
    sgnDiff i k = sgnDiff i' k' := by
  rcases lt_trichotomy i k with h | h | h
  · rw [sgnDiff_of_lt h, sgnDiff_of_lt (h₁.mp h)]
  · subst h
    have e : i' = k' := le_antisymm (not_lt.mp fun x => (lt_irrefl i) (h₂.mpr x))
      (not_lt.mp fun x => (lt_irrefl i) (h₁.mpr x))
    subst e
    simp [sgnDiff]
  · rw [sgnDiff_of_gt h, sgnDiff_of_gt (h₂.mp h)]

/-- The adjacent exchange `s_i` preserves the relative order of every pair other than the
pair of positions `i, i + 1`. -/
theorem sgnDiff_adjSwap (s : Fin (n - 1)) {i k : Fin n}
    (h₁ : ¬ (i = letterLeft s ∧ k = letterRight s))
    (h₂ : ¬ (i = letterRight s ∧ k = letterLeft s)) :
    sgnDiff (adjSwap s i) (adjSwap s k) = sgnDiff i k := by
  have hv : ∀ x : Fin n, ((adjSwap s x : Fin n) : ℕ) =
      if (x : ℕ) = (s : ℕ) then (s : ℕ) + 1 else if (x : ℕ) = (s : ℕ) + 1 then (s : ℕ)
        else (x : ℕ) := by
    intro x
    rw [adjSwap, Equiv.swap_apply_def]
    by_cases ha : x = letterLeft s
    · subst ha; simp [letterLeft, letterRight]
    · by_cases hb : x = letterRight s
      · subst hb; simp [letterLeft, letterRight]
      · have ha' : (x : ℕ) ≠ s := fun e => ha (Fin.ext e)
        have hb' : (x : ℕ) ≠ s + 1 := fun e => hb (Fin.ext e)
        simp [ha, hb, ha', hb']
  have hl : ∀ x : Fin n, x = letterLeft s ↔ (x : ℕ) = s := fun x =>
    ⟨fun e => by rw [e]; rfl, fun e => Fin.ext e⟩
  have hr : ∀ x : Fin n, x = letterRight s ↔ (x : ℕ) = s + 1 := fun x =>
    ⟨fun e => by rw [e]; rfl, fun e => Fin.ext e⟩
  rw [hl, hr] at h₁ h₂
  apply sgnDiff_congr <;> rw [Fin.lt_def, Fin.lt_def, hv, hv] <;> split_ifs <;> omega

/-- **The selected exchange in the multiplication formula.** Let `P = P_{s_i}` and let `η, η'` be
covectors whose transports `η P, η' P` vanish in the simple lower block `(i + 1, i)`. Then the term
`π_P` of the multiplication formula pairs to zero: `tr (η' π_P η) = 0`. -/
theorem btr_altForm_adjSwap (s : Fin (n - 1))
    {η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hη : (η * permBlock (adjSwap s) : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
      (letterRight s) (letterLeft s) = 0)
    (hη' : (η' * permBlock (adjSwap s) : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
      (letterRight s) (letterLeft s) = 0) :
    btr (η' * altForm (permBlock (adjSwap s)) η) = 0 := by
  have e1 : ∀ A B C : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      btr (A * (rzero B * C)) = btr (C * A * rzero B) := fun A B C => by
    rw [← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc]
  rw [altForm, mul_sub, btr_sub, e1, ← Matrix.mul_assoc, btr_mul_rzero, btr_mul_rzero,
    sub_eq_zero]
  rw [← Equiv.sum_comp (adjSwap s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (adjSwap s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [permBlock_mul_apply, permBlock_mul_apply, mul_permBlock_apply, mul_permBlock_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← mul_permBlock_apply (adjSwap s) η' k i, ← mul_permBlock_apply (adjSwap s) η i k]
  by_cases h₁ : i = letterLeft s ∧ k = letterRight s
  · obtain ⟨rfl, rfl⟩ := h₁
    rw [hη', Matrix.zero_mul, Matrix.trace_zero, smul_zero, smul_zero]
  by_cases h₂ : i = letterRight s ∧ k = letterLeft s
  · obtain ⟨rfl, rfl⟩ := h₂
    rw [hη, Matrix.mul_zero, Matrix.trace_zero, smul_zero, smul_zero]
  rw [sgnDiff_adjSwap s h₁ h₂]

end Counting
