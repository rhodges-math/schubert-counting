module

public import SchubertCounting.Paper.CountingFoldedDimension
public import SchubertCounting.Paper.CountingCoeffPathRetainedMath

/-! # The folded vanishing bound on stretches of powers -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {t d : ℕ}

/-- The values of each coefficient row on a consecutive stretch of central powers. -/
def foldedStretch (γ : k) (p : Fin t → Fin d → E) (start n : ℕ) : Matrix (Fin t) (Fin n) E :=
  Matrix.of fun i j => foldedEval (γ ^ (start + j.val)) (p i)

/-- The dimension of coefficient combinations vanishing on the stretch. -/
noncomputable def foldedVanishDim (γ : k) (p : Fin t → Fin d → E) (start n : ℕ) : ℕ :=
  finrank E (LinearMap.ker (coeffVecMulLeft (foldedStretch γ p start n)))

/-- Vanishing dimension is the row count minus the evaluation rank. -/
theorem foldedVanishDim_eq (γ : k) (p : Fin t → Fin d → E) (start n : ℕ) :
    foldedVanishDim γ p start n = t - rightRank (foldedStretch γ p start n) := by
  have h := LinearMap.finrank_range_add_finrank_ker (coeffVecMulLeft (foldedStretch γ p start n))
  rw [coeffRange_vecMulLeft, ← coeffRightRank_eq_rowSpan, Module.finrank_pi, Fintype.card_fin] at h
  unfold foldedVanishDim
  omega

private theorem foldedWindow_left_codim (γ x : k) (p : Fin t → Fin d → E) :
    finrank E (LinearMap.ker (coeffVecMulLeft (foldedWindow γ x p))) =
      t - rightRank (foldedWindow γ x p) := by
  have h := LinearMap.finrank_range_add_finrank_ker (coeffVecMulLeft (foldedWindow γ x p))
  rw [coeffRange_vecMulLeft, ← coeffRightRank_eq_rowSpan, Module.finrank_pi, Fintype.card_fin] at h
  omega

private theorem foldedVanishDim_le_window (γ : k) (p : Fin t → Fin d → E) (s n : ℕ)
    (w : Fin (n + 1 - t)) :
    foldedVanishDim γ p s n ≤ t - rightRank (foldedWindow γ (γ ^ (s + w.val)) p) := by
  rw [← foldedWindow_left_codim]
  apply Submodule.finrank_mono
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  funext j
  let j' : Fin n := ⟨w.val + j.val, by
    have hw := w.isLt
    have hj := j.isLt
    omega⟩
  have hentry (i : Fin t) : foldedWindow γ (γ ^ (s + w.val)) p i j =
      foldedStretch γ p s n i j' := by
    simp [foldedWindow, foldedStretch, j', ← pow_add, Nat.add_assoc]
  simpa only [coeffVecMulLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
    Pi.zero_apply, hentry] using congrFun hc j'

/-- The total vanishing dimension weighted by the number of windows in the stretches. -/
theorem foldedStretch_bound {S : Type*} [Fintype S]
    (γ : k) (p : Fin t → Fin d → E) (hd : 0 < d)
    (degrees : Fin t → Fin d)
    (hdegrees : ∀ i a, (degrees i).val < a.val → p i a = 0)
    (hlead : ∀ i, p i (degrees i) ≠ 0)
    (hγ : Function.Injective (fun i => γ ^ (degrees i).val)) (s n : S → ℕ)
    (hx : Function.Injective (fun w : (a : S) × Fin (n a + 1 - t) =>
      γ ^ (s w.1 + w.2.val))) :
    (∑ a, (n a + 1 - t) * foldedVanishDim γ p (s a) (n a)) ≤ t * (d - 1) := by
  classical
  let W := (a : S) × Fin (n a + 1 - t)
  let x (w : W) := γ ^ (s w.1 + w.2.val)
  let e := Fintype.equivFin W
  have hbound := foldedWindow_defect γ p hd degrees hdegrees hlead hγ
    (x ∘ e.symm) (hx.comp e.symm.injective)
  have hs : (∑ w : W, (t - rightRank (foldedWindow γ (x w) p))) =
      ∑ i, (t - rightRank (foldedWindow γ ((x ∘ e.symm) i) p)) := by
    exact Fintype.sum_equiv e _ _ (fun w => by simp)
  calc
    _ = ∑ w : W, foldedVanishDim γ p (s w.1) (n w.1) := by
      rw [Fintype.sum_sigma]
      simp
    _ ≤ ∑ w : W, (t - rightRank (foldedWindow γ (x w) p)) :=
      Finset.sum_le_sum fun w _ => foldedVanishDim_le_window γ p (s w.1) (n w.1) w.2
    _ ≤ _ := hs.trans_le hbound

end Counting
