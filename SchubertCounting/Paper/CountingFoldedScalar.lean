module

public import SchubertCounting.Paper.CountingFoldedSquareData
public import SchubertCounting.Paper.CountingChartsUniform
public import SchubertCounting.SchubertIntersections.ForMathlib.MatrixMapInverse

/-! # Extending the scalar field of the fixed homogeneous tuple -/

@[expose] public section

namespace Counting

open Matrix

variable {K M : Type*} [Field K] [Field M]
variable {b h l s : ℕ}

private theorem foldedRect_map (f : K →+* M) (x : Fin b → K) (y z : Fin h → K)
    (hx : Function.Injective (Fin.append x y)) :
    (foldedRect x y z).map f = foldedRect (f ∘ x) (f ∘ y) (f ∘ z) := by
  have happend : f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hV : (Matrix.vandermonde (Fin.append x y)).map f =
      Matrix.vandermonde (Fin.append (f ∘ x) (f ∘ y)) := by
    rw [← happend]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.vandermonde_apply]
  have hdet := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have hEval : (foldedEvalMat z (b + h)).map f = foldedEvalMat (f ∘ z) (b + h) := by
    refine Matrix.ext fun i j => ?_
    simp [foldedEvalMat, Matrix.rectVandermonde_apply]
  let PK : Matrix (Fin (b + h)) (Fin b) K :=
    Matrix.of fun i j => if i = Fin.castAdd h j then 1 else 0
  let PM : Matrix (Fin (b + h)) (Fin b) M :=
    Matrix.of fun i j => if i = Fin.castAdd h j then 1 else 0
  have hPad : PK.map f = PM := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = Fin.castAdd h j <;> simp [PK, PM, hij]
  change (foldedEvalMat z _ * (Matrix.vandermonde (Fin.append x y))⁻¹ * PK).map f = _
  rw [Matrix.map_mul, Matrix.map_mul, hEval, Matrix.map_nonsing_inv_of_isUnit_det f _ hdet,
    hV, hPad]
  rfl

/-- The rectangular substitution commutes with scalar field extension. -/
theorem foldedRectFamily_map (f : K →+* M) (γ : K)
    (hγ : b + (l + 1) * h ≤ orderOf γ) (i : Fin l) :
    (foldedRectFamily γ i).map f = foldedRectFamily (b := b) (h := h) (f γ) i := by
  unfold foldedRectFamily
  have hi : Function.Injective
      (Fin.append (foldedNodes γ 0 b) (foldedNodes γ (b + i.succ.val * h) h)) :=
    foldedBandInterp_inj γ hγ i.succ
  rw [foldedRect_map f _ _ _ hi]
  have hn (a n : ℕ) : f ∘ foldedNodes γ a n = foldedNodes (f γ) a n := by
    funext j
    simp [foldedNodes]
  simp only [hn]

/-- Padding a matrix by zero columns commutes with scalar field extension. -/
theorem foldedPadded_map (f : K →+* M) (Y : Matrix (Fin h) (Fin b) K) :
    (foldedPadded Y).map f = foldedPadded (Y.map f) := by
  refine Matrix.ext fun i j => ?_
  by_cases hj : j.val < b <;> simp [foldedPadded, hj]

namespace FoldedSquareData

variable {L : Type*} [Field L] [Algebra K L] [Algebra K M] [Algebra L M]
variable (T : FoldedSquareData (K := K) (L := L) (M := M) s l)

/-- Frobenius powers agree on the embedded generator. -/
theorem frobenius_pow_extends (n : ℕ) (x : L) :
    (T.τ ^ n) (algebraMap L M x) = algebraMap L M ((T.σ ^ n) x) := by
  induction n with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, T.τ_extends]

/-- The orbit used by the conjugator stays distinct in the wrap field. -/
theorem distinct_α_in_wrap :
    Function.Injective
      (fun i : Fin (T.m + 1) => (T.τ ^ i.val) (algebraMap L M T.α)) := by
  intro i j hij
  change (T.τ ^ i.val) (algebraMap L M T.α) = (T.τ ^ j.val) (algebraMap L M T.α) at hij
  rw [T.frobenius_pow_extends, T.frobenius_pow_extends] at hij
  exact T.distinct_α ((algebraMap L M).injective hij)

variable [IsScalarTower K L M]

/-- The homogeneous tuple can be computed entirely over the final field. -/
theorem homogeneous_over_wrap (i : Fin l) (p q : Fin (T.m + 1)) :
    T.homogeneous i p q =
      let P := Matrix.vandermonde fun j : Fin (T.m + 1) =>
        (T.τ ^ j.val) (algebraMap L M T.α)
      let Y := foldedPadded (foldedRectFamily (b := T.b) (h := T.m + 1) (algebraMap K M T.γ) i)
      (P * Y * Ring.inverse P) p q * (if p < q then T.β else 1) := by
  let f := algebraMap L M
  let P := foldedVandermonde (m := T.m) T.σ T.α
  have hP : (P.map f) = Matrix.vandermonde (fun j : Fin (T.m + 1) =>
      (T.τ ^ j.val) (algebraMap L M T.α)) := by
    refine Matrix.ext fun a b => ?_
    change f (((T.σ ^ a.val) T.α) ^ b.val) =
      ((T.τ ^ a.val) (algebraMap L M T.α)) ^ b.val
    rw [map_pow, T.frobenius_pow_extends]
  have hY : ((foldedPadded (T.rectangle i)).map (algebraMap K L)).map f =
      foldedPadded (foldedRectFamily (b := T.b) (h := T.m + 1) (algebraMap K M T.γ) i) := by
    rw [Matrix.map_map]
    change (foldedPadded (T.rectangle i)).map ((algebraMap L M).comp (algebraMap K L)) = _
    rw [← IsScalarTower.algebraMap_eq K L M, foldedPadded_map, rectangle,
      foldedRectFamily_map _ _ T.order_bound]
  have hInv : (Ring.inverse P).map f = Ring.inverse (P.map f) := by
    exact map_ringInverse f.mapMatrix (foldedVandermonde_isUnit T.σ T.α T.distinct_α)
  have hQ := foldedConjugate_eq_cycV1 T.σ T.α T.distinct_α T.σ_pow
    (foldedPadded (T.rectangle i))
  unfold homogeneous foldedWrapped
  change f (cycV1 T.σ (T.diagonals i) p q) * _ = _
  rw [← show foldedConjugate T.σ T.α (foldedPadded (T.rectangle i)) =
    cycV1 T.σ (T.diagonals i) from hQ]
  have he : (foldedConjugate T.σ T.α (foldedPadded (T.rectangle i))).map f =
      P.map f * foldedPadded
        (foldedRectFamily (b := T.b) (h := T.m + 1) (algebraMap K M T.γ) i) *
        Ring.inverse (P.map f) := by
    change (P * (foldedPadded (T.rectangle i)).map (algebraMap K L) * Ring.inverse P).map f = _
    rw [Matrix.map_mul, Matrix.map_mul, hY, hInv]
  change ((foldedConjugate T.σ T.α (foldedPadded (T.rectangle i))).map f) p q * _ = _
  rw [he, hP]

end FoldedSquareData
end Counting
