module

public import SchubertCounting.Paper.CountingLetterRankFullBase
public import SchubertCounting.Paper.CountingRankRoundSpan

/-! # Restriction of scalars after ordinary splitting -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

variable {k M : Type} {F F' : Type*} [Field k] [Field M] [Field F] [Field F']
  [Algebra k M] {d h l : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

private theorem foldedGalois_coords (b : Basis (Fin (d + 1)) k M) (σ : M ≃ₐ[k] M)
    (κ : k →+* F) (θ : M →+* F') (φ : F →+* F')
    (hφ : ∀ x, φ (κ x) = θ (algebraMap k M x)) (x : M) (u v : Fin (d + 1)) :
    (∑ i, θ ((σ ^ u.val) (b i)) * φ (κ (b.repr (x * b v) i))) =
      θ ((σ ^ u.val) x) * θ ((σ ^ u.val) (b v)) := by
  have he := congrArg (fun y => θ ((σ ^ u.val) y)) (b.sum_repr (x * b v))
  simp only [Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes] at he
  simpa only [hφ, mul_comm] using he

private theorem foldedOptLetter_map {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (Y : Fin l → Matrix (Fin h) (Fin h) R) (i : Option (Fin l)) :
    optLetter (fun t => (Y t).map f) i = (optLetter Y i).map f := by
  cases i with
  | none => exact (Matrix.map_one f f.map_zero f.map_one).symm
  | some i => rfl

private theorem foldedRegular_opt_apply (b : Basis (Fin (d + 1)) k M)
    (Y : Fin l → Matrix (Fin h) (Fin h) M) (i : Option (Fin l))
    (p q : Fin h) (u v : Fin (d + 1)) :
    optLetter (fun t => regularSubMatrix b (Y t)) i (finProdFinEquiv (p, u))
      (finProdFinEquiv (q, v)) = b.repr (optLetter Y i p q * b v) u := by
  cases i with
  | none =>
    simp only [optLetter, Option.elim_none, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases he : p = q
    · simp [he, Finsupp.single_apply]
    · simp [he]
  | some i =>
    change b.repr (Y i (finProdFinEquiv.symm (finProdFinEquiv (p, u))).1
      (finProdFinEquiv.symm (finProdFinEquiv (q, v))).1 *
      b (finProdFinEquiv.symm (finProdFinEquiv (q, v))).2)
      (finProdFinEquiv.symm (finProdFinEquiv (p, u))).2 = _
    simp [optLetter]

/-- After an ordinary coefficient-field extension, the regular representation of the tuple
is the direct sum of its Galois conjugates. Fullness of those conjugates therefore suffices. -/
theorem foldedRegular_split_full (b : Basis (Fin (d + 1)) k M) (σ : M ≃ₐ[k] M)
    (hσ : orderOf σ = d + 1) (κ : k →+* F) (θ : M →+* F') (φ : F →+* F')
    (hφ : ∀ x, φ (κ x) = θ (algebraMap k M x))
    (C : Option (Fin l) → Matrix J J F) (Y : Fin l → Matrix (Fin h) (Fin h) M)
    (hY : ∀ u : Fin (d + 1), IsUnit (divisionPencilTensor φ C
      (optLetter (fun j => (Y j).map (θ.comp (σ ^ u.val).toRingHom))))) :
    IsUnit (divisionPencilTensor (RingHom.id F) C
      (optLetter (fun j => (regularSubMatrix b (Y j)).map κ))) := by
  let T := J × Fin h
  let Z := Fin (d + 1)
  let e : (T × Z) ≃ J × Fin (h * (d + 1)) :=
    (Equiv.prodAssoc J (Fin h) Z).trans ((Equiv.refl J).prodCongr finProdFinEquiv)
  let R := divisionPencilTensor (RingHom.id F) C
    (optLetter (fun j => (regularSubMatrix b (Y j)).map κ))
  let R' := (R.map φ).submatrix e e
  let G := (galMat σ b).map θ
  let P : Matrix (T × Z) (T × Z) F' :=
    (Matrix.blockDiagonal (fun _ : T => G)).submatrix (Equiv.prodComm T Z) (Equiv.prodComm T Z)
  let D : Matrix (T × Z) (T × Z) F' :=
    Matrix.blockDiagonal (fun u : Z => divisionPencilTensor φ C
      (optLetter (fun j => (Y j).map (θ.comp (σ ^ u.val).toRingHom))))
  have hG : IsUnit G := (isUnit_galMat σ hσ b).map θ.mapMatrix
  have hP : IsUnit P := by
    let f := (Matrix.reindexRingEquiv F' (Equiv.prodComm T Z).symm).toRingHom
    exact ((Pi.isUnit_iff.mpr (fun _ : T => hG)).map (Matrix.blockDiagonalRingHom Z T F')).map f
  have hD : IsUnit D :=
    (Pi.isUnit_iff.mpr hY).map (Matrix.blockDiagonalRingHom T Z F')
  have hp (p q : T) (u v : Z) : P (p, u) (q, v) = if p = q then G u v else 0 := rfl
  have hr (p q : T) (u v : Z) :
      R' (p, u) (q, v) = ∑ f : Option (Fin l),
        φ (C f p.1 q.1) * φ (κ (b.repr (optLetter Y f p.2 q.2 * b v) u)) := by
    change φ (∑ f : Option (Fin l), C f p.1 q.1 *
      optLetter (fun j => (regularSubMatrix b (Y j)).map κ) f
        (finProdFinEquiv (p.2, u)) (finProdFinEquiv (q.2, v))) = _
    simp only [foldedOptLetter_map, Matrix.map_apply, map_sum, map_mul, foldedRegular_opt_apply]
  have he : P * R' = D * P := by
    refine Matrix.ext fun ⟨p, u⟩ ⟨q, v⟩ => ?_
    have hl : (P * R') (p, u) (q, v) = ∑ t : Z, G u t * R' (p, t) (q, v) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
      · simp only [hp, ite_true]
      · intro t _ ht
        simp [hp, Ne.symm ht]
      · simp
    have hh : (D * P) (p, u) (q, v) = D (p, u) (q, u) * G u v := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
      · simp [hp, D, Matrix.blockDiagonal_apply, ite_mul]
      · intro t _ ht
        simp [hp, ht]
      · simp
    rw [hl, hh]
    simp only [hr, D, Matrix.blockDiagonal_apply_eq, divisionPencilTensor, foldedOptLetter_map,
      Matrix.map_apply, RingHom.comp_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    calc
      _ = φ (C f p.1 q.1) *
          ∑ t : Z, G u t * φ (κ (b.repr (optLetter Y f p.2 q.2 * b v) t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
      _ = _ := by
        change φ (C f p.1 q.1) *
          (∑ t : Z, θ ((σ ^ u.val) (b t)) * φ (κ (b.repr (optLetter Y f p.2 q.2 * b v) t))) =
            φ (C f p.1 q.1) * θ ((σ ^ u.val) (optLetter Y f p.2 q.2)) *
              θ ((σ ^ u.val) (b v))
        rw [foldedGalois_coords b σ κ θ φ hφ (optLetter Y f p.2 q.2) u v, mul_assoc]
  have hMul : IsUnit (P * R') := he.symm ▸ hD.mul hP
  have hR' : IsUnit R' := by
    have hi : Ring.inverse P * (P * R') = R' := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hP, one_mul]
    exact hi ▸ (isUnit_ringInverse.mpr hP).mul hMul
  have hMap : IsUnit (R.map φ) :=
    (MulEquiv.isUnit_map (Matrix.reindexRingEquiv F' e.symm)).mp hR'
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hMap
  change (φ.mapMatrix R).det ≠ 0 at hMap
  rw [← RingHom.map_det] at hMap
  exact (Matrix.isUnit_iff_isUnit_det R).mpr
    (isUnit_iff_ne_zero.mpr (fun h => hMap (by rw [h, map_zero])))

end
end Counting
