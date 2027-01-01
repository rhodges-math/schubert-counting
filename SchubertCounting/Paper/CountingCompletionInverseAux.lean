module

public import SchubertCounting.Paper.CountingCompletionPropSizes

/-!
# The auxiliary inverse as an inverse entry

Each entry of `W^*_{i,I} = -G_{i,I}(G_{I,I})⁻¹` occurs up to sign in the inverse of a system of
polynomial size `P₁` in the structural sizes. Prescribe the outputs in `I` of the system for the
columns in `I` and solve also for the corresponding inputs. The output in row `i` then gives the
desired map up to sign.

A system for the columns in `I` is a square `S` (states `σ`, invertible) with input columns
`In : σ × I` and output rows `Out : I × σ`, `out_i : σ`; its matrix is `G = Out S⁻¹ In` on `I` and
`G_{i,I} = out_i S⁻¹ In` in row `i`. The bordered system

  `[[S, -In, 0], [Out, 0, 0], [-out_i, 0, 1]]`

(unknowns: states, inputs in `I`, output `i`; equations: the system, prescribed outputs in `I`,
output `i`) is invertible when `G_{I,I}` is, and the entry of its inverse at (output `i`,
prescribed output `k`) is `(G_{i,I}(G_{I,I})⁻¹)_k = -W^*_{ik}` by `W^*_{i,I} = -G_{i,I}(G_{I,I})⁻¹`
(`borderInv_apply`).
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

section Border

variable {R : Type*} [Ring R] {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
  [DecidableEq κ]

/-- The row `[-out_i, 0]` of the output `i`. -/
def borderRow (out : σ → R) : Matrix Unit (σ ⊕ κ) R :=
  Matrix.of fun _ y => Sum.elim (fun x => -out x) (fun _ => 0) y

/-- The bordered system: states, inputs in `I`, then the output `i`. -/
def borderSys (S : Matrix σ σ R) (In : Matrix σ κ R) (Out : Matrix κ σ R) (out : σ → R) :
    Matrix ((σ ⊕ κ) ⊕ Unit) ((σ ⊕ κ) ⊕ Unit) R :=
  fromBlocks (fromBlocks S (-In) Out 0) 0 (borderRow out) 1

/-- Its inverse, written by blocks with `Si = S⁻¹`, `Hi = (Out S⁻¹ In)⁻¹`. -/
def borderInv (Si : Matrix σ σ R) (In : Matrix σ κ R) (Out : Matrix κ σ R) (out : σ → R)
    (Hi : Matrix κ κ R) : Matrix ((σ ⊕ κ) ⊕ Unit) ((σ ⊕ κ) ⊕ Unit) R :=
  let N := fromBlocks (Si - Si * In * Hi * Out * Si) (Si * In * Hi) (-(Hi * Out * Si)) Hi
  fromBlocks N 0 (-(borderRow out * N)) 1

variable {S Si : Matrix σ σ R} {In : Matrix σ κ R} {Out : Matrix κ σ R} {Hi : Matrix κ κ R}

/-- The inner block `[[S, -In], [Out, 0]]` times its inverse. -/
theorem border_inner_mul (h1 : S * Si = 1) (h3 : Out * Si * In * Hi = 1) :
    fromBlocks S (-In) Out 0 *
      fromBlocks (Si - Si * In * Hi * Out * Si) (Si * In * Hi) (-(Hi * Out * Si)) Hi = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  have e1 : S * (Si - Si * In * Hi * Out * Si) + -In * -(Hi * Out * Si) = 1 := by
    rw [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, sub_add_cancel]
  have e2 : S * (Si * In * Hi) + -In * Hi = 0 := by
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.neg_mul, add_neg_cancel]
  have e3 : Out * (Si - Si * In * Hi * Out * Si) + (0 : Matrix κ κ R) * -(Hi * Out * Si) = 0 := by
    rw [Matrix.mul_sub, Matrix.zero_mul, add_zero]
    simp only [← Matrix.mul_assoc, h3, Matrix.one_mul, sub_self]
  have e4 : Out * (Si * In * Hi) + (0 : Matrix κ κ R) * Hi = 1 := by
    rw [Matrix.zero_mul, add_zero]
    simp only [← Matrix.mul_assoc, h3]
  rw [e1, e2, e3, e4]

/-- The inverse of the inner block times the block. -/
theorem border_inner_mul' (h2 : Si * S = 1) (h4 : Hi * (Out * Si * In) = 1) :
    fromBlocks (Si - Si * In * Hi * Out * Si) (Si * In * Hi) (-(Hi * Out * Si)) Hi *
      fromBlocks S (-In) Out 0 = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  have h4r : Hi * (Out * (Si * In)) = 1 := by simpa only [Matrix.mul_assoc] using h4
  have e1 : (Si - Si * In * Hi * Out * Si) * S + Si * In * Hi * Out = 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, sub_add_cancel]
  have hc : Si * In * Hi * Out * Si * In = Si * In := by
    simp only [Matrix.mul_assoc]
    rw [h4r, Matrix.mul_one]
  have e2 : (Si - Si * In * Hi * Out * Si) * -In + Si * In * Hi * (0 : Matrix κ κ R) = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.sub_mul, hc, sub_self, neg_zero]
  have e3 : -(Hi * Out * Si) * S + Hi * Out = 0 := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_one, neg_add_cancel]
  have e4 : -(Hi * Out * Si) * -In + Hi * (0 : Matrix κ κ R) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_zero, add_zero]
    simp only [Matrix.mul_assoc, h4r]
  rw [e1, e2, e3, e4]

/-- **The bordered system is invertible** when `S` and `G_{I,I} = Out S⁻¹ In` are. -/
theorem borderSys_mul_inv (out : σ → R) (h1 : S * Si = 1) (h2 : Si * S = 1)
    (h3 : Out * Si * In * Hi = 1) (h4 : Hi * (Out * Si * In) = 1) :
    borderSys S In Out out * borderInv Si In Out out Hi = 1 ∧
      borderInv Si In Out out Hi * borderSys S In Out out = 1 := by
  set N := fromBlocks (Si - Si * In * Hi * Out * Si) (Si * In * Hi) (-(Hi * Out * Si)) Hi
  set B := fromBlocks S (-In) Out 0
  set r : Matrix Unit (σ ⊕ κ) R := borderRow out
  have hBN : B * N = 1 := border_inner_mul h1 h3
  have hNB : N * B = 1 := border_inner_mul' h2 h4
  refine ⟨?_, ?_⟩
  · change fromBlocks B 0 r 1 * fromBlocks N 0 (-(r * N)) 1 = 1
    rw [fromBlocks_multiply, ← fromBlocks_one, hBN]
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, add_neg_cancel]
  · change fromBlocks N 0 (-(r * N)) 1 * fromBlocks B 0 r 1 = 1
    rw [fromBlocks_multiply, ← fromBlocks_one, hNB]
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_assoc, hNB, neg_add_cancel, zero_add]

omit [DecidableEq σ] [DecidableEq κ] in
/-- **The output `i` against the prescribed output `k`**: the entry of the inverse is
`(G_{i,I} (G_{I,I})⁻¹)_k = ∑_x out_i(x) (S⁻¹ In Hi)_{xk}`, i.e. `-W^*_{ik}` by
`W^*_{i,I} = -G_{i,I}(G_{I,I})⁻¹`. -/
theorem borderInv_apply (Si : Matrix σ σ R) (In : Matrix σ κ R) (Out : Matrix κ σ R)
    (out : σ → R) (Hi : Matrix κ κ R) (c : κ) :
    borderInv Si In Out out Hi (Sum.inr ()) (Sum.inl (Sum.inr c)) =
      ∑ x, out x * (Si * In * Hi) x c := by
  simp [borderInv, borderRow, Matrix.mul_apply, Fintype.sum_sum_type]

end Border

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*} [Field k]
  (a : ι → ℤ)

/-- An element of `ℳ` **affine in the letters over `K₀`**: `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
def IsAffLetter (x : MNSeries (ExtGroup ι a) k) : Prop :=
  ∃ (c₀ : Laurent k) (c : ι × Bool → Laurent k),
    x = ExtGroup.zEmb k a c₀ +
      ∑ ℓ, ExtGroup.zEmb k a (c ℓ) * MNSeries.of ((ExtGroup.proj a).letter ℓ)

variable {a}

/-- Constants are affine. -/
theorem isAffLetter_const (c₀ : Laurent k) : IsAffLetter a (ExtGroup.zEmb k a c₀) :=
  ⟨c₀, 0, by simp⟩

/-- Negatives of affine elements are affine. -/
theorem IsAffLetter.neg {x : MNSeries (ExtGroup ι a) k} (hx : IsAffLetter a x) :
    IsAffLetter a (-x) := by
  obtain ⟨c₀, c, rfl⟩ := hx
  refine ⟨-c₀, -c, ?_⟩
  simp only [map_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- `0` is affine. -/
theorem isAffLetter_zero : IsAffLetter a (0 : MNSeries (ExtGroup ι a) k) := by
  simpa using isAffLetter_const (a := a) (0 : Laurent k)

/-- `1` is affine. -/
theorem isAffLetter_one : IsAffLetter a (1 : MNSeries (ExtGroup ι a) k) := by
  simpa using isAffLetter_const (a := a) (1 : Laurent k)

end Counting
