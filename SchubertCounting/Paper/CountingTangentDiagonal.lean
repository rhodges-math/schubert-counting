module

public import SchubertCounting.Paper.CountingTangentChart
public import SchubertCounting.Paper.CountingShearsChart

/-!
# The diagonal action on the charts

Conjugation by a block diagonal matrix carries each shear of a chart to a shear on the same
root with conjugated parameter: on the root `(p, c)`, `q ↦ L_c q L_p⁻¹`; the rows are
the infinitesimal form of this statement.

* `diagonal_mul_factorProd`: for the factor product `Π` along any word,
  `diag(L ∘ σ) · Π = (Π with conjugated parameters) · diag(L ∘ σ ρ)`, where `ρ` is the
  product of the selected letters and the parameters are conjugated at the relabeled roots
  (`conjParams`).
* `diagonal_mul_shearX`: for the shear product `X(q)` of a pair `z ≤ a`,
  `diag(L) X(q) = X(q') diag(L)` with `q'_j = L_{c_j} q_j L_{p_j}⁻¹` at the root of the `j`th
  shear.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The parameters conjugated by a block diagonal `L` (with inverse blocks `L'`) at the roots of
the shears, relabeled by the accumulated exchanges `σ`: the `j`th becomes
`L_{σ(i+1)} q_j L'_{σ(i)}`. -/
def conjParams : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → (Fin n → Q) →
    (Fin n → Q) → (ℕ → Q) → ℕ → Q
  | _, [], _, _, _, q => q
  | _, _ :: _, [], _, _, q => q
  | σ, i :: w, true :: ch, L, L', q => conjParams (σ * adjSwap i) w ch L L' q
  | σ, i :: w, false :: ch, L, L', q =>
      consSeq (L (σ (letterRight i)) * q 0 * L' (σ (letterLeft i)))
        (conjParams σ w ch L L' fun j => q (j + 1))

/-- `diag(d) P_σ = P_σ diag(d ∘ σ)`. -/
theorem diagonal_mul_permBlock (d : Fin n → Q) (σ : Equiv.Perm (Fin n)) :
    diagonal d * permBlock σ = permBlock σ * diagonal fun k => d (σ k) := by
  ext r c
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, permBlock_apply]
  split_ifs with h
  · rw [h, _root_.mul_one, _root_.one_mul]
  · simp

/-- Conjugating a shear by a block diagonal matrix: `diag(d)(I + E_{cp}(q)) =
(I + E_{cp}(d_c q d'_p)) diag(d)` when `d'_p d_p = 1`. -/
theorem diagonal_mul_shear (d : Fin n → Q) {c p : Fin n} (hcp : c ≠ p) (q x : Q)
    (hx : x * d p = 1) :
    diagonal d * shear c p q = shear c p (d c * q * x) * diagonal d := by
  ext r k
  simp only [shear, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, single_apply,
    Matrix.one_apply]
  by_cases h : c = r ∧ p = k
  · obtain ⟨h1, h2⟩ := h
    subst h1 h2
    simp only [hcp, and_self, ite_true, ite_false, zero_add]
    rw [_root_.mul_assoc (d c * q), hx, _root_.mul_one]
  · simp only [h, ite_false, add_zero]
    split_ifs with h'
    · rw [h', _root_.mul_one, _root_.one_mul]
    · simp

/-- **The diagonal action on the factor product.** Conjugating the factor product along any word by
a block diagonal matrix conjugates each shear parameter at its relabeled root:
`diag(L ∘ σ) · factorProd = factorProd(conjugated) · diag(L ∘ σ ρ)`. -/
theorem diagonal_mul_factorProd (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1)))
    (ch : List Bool) (L L' : Fin n → Q) (hL : ∀ k, L' k * L k = 1) (q : ℕ → Q) :
    diagonal (fun k => L (σ k)) * factorProd w ch q =
      factorProd w ch (conjParams σ w ch L L' q) *
        diagonal fun k => L ((σ * selPerm w ch) k) := by
  induction w generalizing σ ch q with
  | nil => simp [factorProd, selPerm]
  | cons i w ih =>
    cases ch with
    | nil => simp [factorProd, selPerm]
    | cons b ch =>
      cases b with
      | true =>
        simp only [factorProd, selPerm, conjParams]
        rw [← Matrix.mul_assoc, diagonal_mul_permBlock, Matrix.mul_assoc]
        have e := ih (σ * adjSwap i) ch q
        simp only [Equiv.Perm.mul_apply] at e ⊢
        rw [e, Matrix.mul_assoc]
      | false =>
        simp only [factorProd, selPerm, conjParams]
        rw [← Matrix.mul_assoc, diagonal_mul_shear _ (letterLeft_ne_letterRight i).symm _
          (L' (σ (letterLeft i))) (hL _), Matrix.mul_assoc, ih σ ch, Matrix.mul_assoc]
        rfl

/-- The selected letters of the scan of the insertion word of `a` from `z ≤ a` multiply
to `z`. -/
theorem selPerm_scanChoices {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    selPerm (insertionWord a) (scanChoices a z) = z := by
  have h := scan_mul_selPerm (insertionWord a) z
  rwa [(insertion_shears a z hz).1, one_mul] at h

/-- **The diagonal action on a chart.** For a pair `z ≤ a` and a block diagonal `L` with inverse
blocks `L'`, the diagonal conjugation of `X(q)` is the shear product on the same roots with
conjugated parameters: `diag(L) X(q) = X(q') diag(L)`, `q'_j = L_{c_j} q_j L'_{p_j}`. -/
theorem diagonal_mul_shearX {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (L L' : Fin n → Q)
    (hL : ∀ k, L' k * L k = 1) (q : ℕ → Q) :
    diagonal L * shearX a z q =
      shearX a z (conjParams 1 (insertionWord a) (scanChoices a z) L L' q) * diagonal L := by
  have e := diagonal_mul_factorProd 1 (insertionWord a) (scanChoices a z) L L' hL q
  simp only [Equiv.Perm.one_apply, one_mul, selPerm_scanChoices hz] at e
  change diagonal L * chartMatrix a z q = chartMatrix a z _ * _ at e
  rw [chartMatrix_eq hz, chartMatrix_eq hz, ← Matrix.mul_assoc, Matrix.mul_assoc _ (permBlock z),
    ← diagonal_mul_permBlock] at e
  have hz1 : (permBlock z * permBlock z⁻¹ : Matrix (Fin n) (Fin n) Q) = 1 := by
    rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  have e2 := congrArg (· * permBlock z⁻¹) e
  simp only [Matrix.mul_assoc, hz1, Matrix.mul_one] at e2
  exact e2

end Counting
