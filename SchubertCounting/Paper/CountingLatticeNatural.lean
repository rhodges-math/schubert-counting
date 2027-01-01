module

public import SchubertCounting.Paper.CountingLatticeProduct
public import SchubertCounting.Paper.CountingLatticeTransform
public import SchubertCounting.Paper.CountingLatticeValue

/-!
# Coefficient maps and the square at `U_i = I_ℓ`

* `sq_map`, `incSquare_map`, `sqAt_map`: the square system and the incidence square commute with
  ring maps of the coefficients (used to specialize generic matrices and to pass to fraction
  fields).
* `sqAt_one`: at `U_i = I_ℓ`, `H_ℓ` is `H ⊗ I_ℓ` for the scalar square `H` at `x_i ↦ π^{κ_i}`;
  flattening scalar blocks gives the determinant `(det H)^ℓ` (`det_flat_scalar`), and
  `det H = Δ(π^κ)` is the anchor determinant `Δ₀` at `q_i ↦ π^{κ_i}` (`det_labelSq_single`).
-/

@[expose] public section

namespace Counting

open Matrix HahnSeries MvPolynomial

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- The square `H` commutes with ring maps. -/
theorem sq_map {Q Q' : Type*} [Ring Q] [Ring Q'] (F : Q →+* Q') (X : Matrix (Fin n) (Fin n) Q)
    (y : Fin G → Q) (jr jc : C.InitIdx → Fin n) :
    (C.sq X y jr jc).map F = C.sq (X.map F) (fun g => F (y g)) jr jc := by
  ext u v
  rcases u with w | x
  · simp only [Matrix.map_apply, sq]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, sq]
    split_ifs <;> simp

/-- The incidence square commutes with ring maps. -/
theorem incSquare_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') {ℓ h : ℕ}
    (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) (Matrix (Fin ℓ) (Fin ℓ) T))
    (Y : C.IncIdx → Matrix (Fin h) (Fin h) T) :
    (C.incSquare H Y).map f = C.incSquare (H.map f.mapMatrix) (fun e => (Y e).map f) := by
  ext p p'
  rw [Matrix.map_apply, incSquare_apply, incSquare_apply, map_mul]
  rfl

end ColSystem

/-- Flattening a matrix of scalar blocks gives `M ⊗ I_ℓ`, of determinant `(det M)^ℓ`. -/
theorem det_flat_scalar {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommRing T] {ℓ : ℕ}
    (M : Matrix ι ι T) : (flatMat (M.map (scalar (Fin ℓ)))).det = M.det ^ ℓ := by
  have e : flatMat (M.map (scalar (Fin ℓ))) =
      kroneckerMap (· * ·) M (1 : Matrix (Fin ℓ) (Fin ℓ) T) := by
    ext p q
    simp [flatMat, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ)

/-- `H_ℓ` commutes with coefficient maps of Laurent series. -/
theorem sqAt_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {ℓ : ℕ}
    (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A)) :
    (sqAt a a' z L κ U).map (lsMap f).mapMatrix =
      sqAt a a' z L κ (fun i => (U i).map (lsMap f)) := by
  rw [sqAt, sqAt, ColSystem.sq_map, shearX, shearList_map]
  congr 1
  · congr 1
    funext j
    simp only [Function.comp_apply, xCost]
    split_ifs
    · ext α β : 2
      simp [Matrix.smul_apply, lsMap_single]
    · exact map_one _
  · funext g
    ext α β
    simp only [RingHom.mapMatrix_apply, yCost, chartY, yPart, Matrix.map_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [lsMap_single]

/-- At `U_i = I_ℓ`, `H_ℓ = H ⊗ I_ℓ` for the scalar square at `x_i ↦ π^{κ_i}`. -/
theorem sqAt_one {B : Type*} [CommRing B] {ℓ : ℕ} :
    sqAt a a' z L κ (A := B) (ℓ := ℓ) (fun _ => 1) =
      (labelSq a a' z L fun i => single (κ i) (1 : B)).map (scalar (Fin ℓ)) := by
  rw [labelSq, ColSystem.sq_map, shearX, shearList_map, sqAt]
  congr 1
  · congr 1
    funext j
    simp only [Function.comp_apply, xCost, xPart]
    split_ifs with h1 h2 h2
    · rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
    · exact absurd ⟨by unfold numParams; omega, h1⟩ h2
    · exact absurd h2.2 h1
    · simp

/-- **`det H = Δ(π^κ)`**: the determinant of the scalar square at `x_i ↦ π^{κ_i}` is the
anchor determinant `Δ₀` at `q_i ↦ π^{κ_i}`. -/
theorem det_labelSq_single {B : Type*} [CommRing B] :
    (labelSq a a' z L fun i => single (κ i) (1 : B)).det =
      eval₂ (Int.castRingHom (LaurentSeries B)) (fun i => single (κ i) 1)
        (anchorDetZ a a' z L) := by
  rw [det_labelSq, anchorDetZ, ← coe_eval₂Hom, RingHom.map_det, RingHom.mapMatrix_apply,
    formalMatZ, ← Matrix.submatrix_map, paramMatrix_map]
  have e : (⇑(eval₂Hom (Int.castRingHom (LaurentSeries B)) fun i => single (κ i) (1 : B)) ∘
      fun i => X i) = fun i => single (κ i) 1 := by
    funext i; simp
  rw [e]
  rfl

end Counting
