module

public import SchubertCounting.Paper.CountingFoldedInterpolation

/-! # Leading degrees of folded products

Multiplication by the folded polynomial matrix is injective when its row degrees
give distinct powers of the folding scalar. The leading coefficient of its action
on a bounded polynomial column is controlled by a Vandermonde matrix.
-/

@[expose] public section

namespace Counting

open Matrix

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {t d m : ℕ}

/-- The coefficient matrix of the products by the folded polynomial rows. -/
def foldedProduct (γ : k) (p : Fin t → Fin d → E) (m : ℕ) :
    Matrix (Fin t × Fin (m + d - 1)) (Fin t × Fin m) E :=
  Matrix.of fun (i, r) (j, s) =>
    if h : s.val ≤ r.val ∧ r.val - s.val < d then
      p i ⟨r.val - s.val, h.2⟩ * algebraMap k E ((γ ^ (r.val - s.val)) ^ j.val)
    else 0

private theorem foldedProduct_leading (γ : k) (p : Fin t → Fin d → E)
    (degrees : Fin t → Fin d)
    (hdegrees : ∀ i a, (degrees i).val < a.val → p i a = 0)
    (q : Fin t × Fin m → E) (r : Fin m)
    (hq : ∀ j u, r.val < u.val → q (j, u) = 0) (i : Fin t) :
    (foldedProduct γ p m *ᵥ q)
        (i, ⟨(degrees i).val + r.val, by
          have hd := (degrees i).isLt
          have hr := r.isLt
          omega⟩) =
      ∑ j, (p i (degrees i) * algebraMap k E ((γ ^ (degrees i).val) ^ j.val)) * q (j, r) := by
  let deg := degrees i
  let n := deg.val + r.val
  have hn : n < m + d - 1 := by
    have hd := deg.isLt
    have hr := r.isLt
    dsimp [n]
    omega
  change (∑ a : Fin t × Fin m, foldedProduct γ p m (i, ⟨n, hn⟩) a * q a) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single r]
  · have hr : r.val ≤ n ∧ n - r.val < d := by
      dsimp [n]
      exact ⟨Nat.le_add_left _ _, by simp⟩
    simp only [foldedProduct, Matrix.of_apply, dite_eq_left hr]
    have hsub : n - r.val = deg.val := Nat.add_sub_cancel deg.val r.val
    have hfin : (⟨n - r.val, hr.2⟩ : Fin d) = deg := Fin.ext hsub
    rw [hfin, hsub]
  · intro s _ hsr
    rcases lt_or_gt_of_ne hsr with hsr | hsr
    · have hnsub : s.val ≤ n := by
        dsimp only [n]
        exact s.val.lt_of_lt_of_le hsr (Nat.le_add_left _ _) |>.le
      by_cases hdeg : n - s.val < d
      · have hs : s.val ≤ n ∧ n - s.val < d := ⟨hnsub, hdeg⟩
        have hhi : deg.val < n - s.val := by
          dsimp only [n]
          exact Nat.lt_sub_of_add_lt (Nat.add_lt_add_left hsr _)
        simp only [foldedProduct, Matrix.of_apply, dite_eq_left hs,
          hdegrees i ⟨n - s.val, hdeg⟩ hhi, zero_mul]
      · have hne : ¬ (s.val ≤ n ∧ n - s.val < d) := fun h => hdeg h.2
        simp [foldedProduct, hne]
    · rw [hq j s hsr, mul_zero]
  · simp

/-- Distinct leading degrees give injective multiplication on bounded polynomial columns. -/
theorem foldedProduct_injective (γ : k) (p : Fin t → Fin d → E)
    (degrees : Fin t → Fin d)
    (hdegrees : ∀ i a, (degrees i).val < a.val → p i a = 0)
    (hlead : ∀ i, p i (degrees i) ≠ 0)
    (hγ : Function.Injective (fun i => γ ^ (degrees i).val)) :
    Function.Injective (SkewFields.mulVecRight (foldedProduct γ p m)) := by
  classical
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro q hq
  by_contra hne
  have hN : (Finset.univ.filter fun u : Fin m => ∃ j : Fin t, q (j, u) ≠ 0).Nonempty := by
    obtain ⟨⟨j, u⟩, hu⟩ := Function.ne_iff.mp hne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hu⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ Fin.val hN
  have hr' := (Finset.mem_filter.mp hr).2
  have hq' (j : Fin t) (u : Fin m) (hu : r.val < u.val) : q (j, u) = 0 := by
    by_contra h
    exact (not_le_of_gt hu) (hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩))
  let V := vandermonde (fun i => γ ^ (degrees i).val)
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hγ)
  have hv : V.map (algebraMap k E) *ᵥ (fun j => q (j, r)) = 0 := by
    funext i
    have hh := foldedProduct_leading γ p degrees hdegrees q r hq' i
    rw [SkewFields.mulVecRight_apply] at hq
    rw [hq, Pi.zero_apply] at hh
    have hprod :
        p i (degrees i) * (V.map (algebraMap k E) *ᵥ (fun j => q (j, r))) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, V, vandermonde_apply, Finset.mul_sum,
        ← mul_assoc]
      exact hh.symm
    exact (mul_eq_zero.mp hprod).resolve_left (hlead i)
  have hmat : V⁻¹.map (algebraMap k E) * V.map (algebraMap k E) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul V hV, Matrix.map_one _ (map_zero _) (map_one _)]
  have hz : (fun j => q (j, r)) = 0 := by
    have hh := congrArg (fun f => V⁻¹.map (algebraMap k E) *ᵥ f) hv
    simpa only [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec, Matrix.mulVec_zero] using hh
  obtain ⟨j, hj⟩ := hr'
  exact hj (congrFun hz j)

end Counting
