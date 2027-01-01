module

public import SchubertCounting.Paper.CountingRankSecondSpan
public import SchubertCounting.Paper.CountingRankOptBound

/-! # Multiplication matrices over the base field

A basis of the finite constant extension is a right basis of the skew-field
extension. Left multiplication gives matrices over the original skew field.
A skew-field coefficient acts diagonally, and a scalar acts by the usual
multiplication matrix of the constant field extension.
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

noncomputable section

/-- The matrix of a right-linear endomorphism of `Fin n → E`: column `j` is the image of
the `j`th standard basis vector. -/
def rightEndMat {E : Type*} [DivisionRing E] {n : ℕ}
    (f : Module.End Eᵐᵒᵖ (Fin n → E)) : Matrix (Fin n) (Fin n) E :=
  fun i j => f (Pi.single j 1) i

private theorem rightEndMat_mulVec {E : Type*} [DivisionRing E] {n : ℕ}
    (f : Module.End Eᵐᵒᵖ (Fin n → E)) (v : Fin n → E) :
    (rightEndMat f).mulVec v = f v := by
  have h : v = ∑ j, op (v j) • Pi.single j (1 : E) := by
    funext i
    simp [Pi.single_apply, smul_eq_mul_unop]
  conv_rhs => rw [h]
  funext i
  simp [rightEndMat, Matrix.mulVec, dotProduct, map_smul, smul_eq_mul_unop]

/-- Taking matrices of right-linear endomorphisms, as a ring homomorphism. -/
def rightEndMatHom (E : Type*) [DivisionRing E] (n : ℕ) :
    Module.End Eᵐᵒᵖ (Fin n → E) →+* Matrix (Fin n) (Fin n) E where
  toFun := rightEndMat
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    refine Matrix.ext fun i j => ?_
    change (Pi.single j (1 : E) : Fin n → E) i = (1 : Matrix (Fin n) (Fin n) E) i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  map_mul' f g := by
    refine Matrix.ext fun i j => ?_
    exact (congrFun (rightEndMat_mulVec f (g (Pi.single j 1))) i).symm

variable {k K : Type} [Field k] [Field K] [Algebra k K] {r d : ℕ}

/-- `𝔻_K` is a right module over `𝔻_k` through the extension of scalars. -/
local instance extensionRightModule : Module (SkewD k r)ᵐᵒᵖ (SkewD K r) :=
  Module.compHom (SkewD K r) (extendD K r).op

/-- The right `𝔻_k`-linear identification of `d`-tuples over `𝔻_k` with `𝔻_K` given by a
basis of `K` over `k`. -/
def extensionCoord (b : Basis (Fin d) k K) :
    (Fin d → SkewD k r) ≃ₗ[(SkewD k r)ᵐᵒᵖ] SkewD K r :=
  LinearEquiv.ofBijective
    { toFun := spanD b r
      map_add' := spanD_add b
      map_smul' c v := by
        change spanD b r (fun j => v j * unop c) = spanD b r v * extendD K r (unop c)
        exact (spanD_mul_ext b v (unop c)).symm }
    ⟨spanD_injective b, exists_spanD b⟩

/-- Left multiplication on `𝔻_K` by right `𝔻_k`-linear endomorphisms, as a ring
homomorphism. -/
def extensionLeftMul : SkewD K r →+* Module.End (SkewD k r)ᵐᵒᵖ (SkewD K r) where
  toFun x :=
    { toFun := fun y => x * y
      map_add' _ _ := mul_add _ _ _
      map_smul' c y := (mul_assoc x y (extendD K r (unop c))).symm }
  map_zero' := LinearMap.ext fun _ => zero_mul _
  map_one' := LinearMap.ext fun _ => one_mul _
  map_add' _ _ := LinearMap.ext fun _ => add_mul _ _ _
  map_mul' _ _ := LinearMap.ext fun _ => mul_assoc _ _ _

private theorem spanD_single (b : Basis (Fin d) k K) (j : Fin d) (x : SkewD k r) :
    spanD b r (Pi.single j x) = constD K r (b j) * extendD K r x := by
  unfold spanD
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

variable [FiniteDimensional k K] (b : Basis (Fin d) k K)

/-- The regular multiplication representation over the coefficient skew field. -/
def extensionRegular : SkewD K r →+* Matrix (Fin d) (Fin d) (SkewD k r) :=
  (rightEndMatHom (SkewD k r) d).comp
    ((extensionCoord b).symm.conjRingEquiv.toRingHom.comp extensionLeftMul)

omit [FiniteDimensional k K] in
/-- A column of the regular matrix records multiplication on the corresponding basis element. -/
private theorem extensionRegular_apply (x : SkewD K r) (i j : Fin d) :
    extensionRegular b x i j =
      (extensionCoord b : (Fin d → SkewD k r) ≃ₗ[(SkewD k r)ᵐᵒᵖ] SkewD K r).symm
        (x * constD K r (b j)) i := by
  change (extensionCoord b).symm (x * spanD b r (Pi.single j 1)) i = _
  rw [spanD_single, map_one, mul_one]

omit [FiniteDimensional k K] in
/-- An embedded coefficient acts as a constant diagonal matrix. -/
theorem extensionRegular_coeff (x : SkewD k r) :
    extensionRegular b (extendD K r x) = diagonal (fun _ : Fin d => x) := by
  refine Matrix.ext fun i j => ?_
  have h : (extensionCoord b).symm (extendD K r x * constD K r (b j)) =
      Pi.single j x := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change extendD K r x * constD K r (b j) = spanD b r (Pi.single j x)
    rw [spanD_single, constD_comm]
  rw [extensionRegular_apply, h, diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

omit [FiniteDimensional k K] in
/-- A scalar acts by its multiplication matrix in the basis of the constant extension. -/
theorem extensionRegular_const (a : K) (i j : Fin d) :
    extensionRegular b (constD K r a) i j = constD k r (b.repr (a * b j) i) := by
  have h : (extensionCoord b).symm (constD K r a * constD K r (b j)) =
      fun i => constD k r (b.repr (a * b j) i) := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change constD K r a * constD K r (b j) =
      ∑ i, constD K r (b i) * extendD K r (constD k r (b.repr (a * b j) i))
    simp only [extendD_constD, ← map_mul, ← map_sum]
    congr 1
    exact (b.sum_repr (a * b j)).symm.trans (by
      simp only [Algebra.smul_def, mul_comm])
  rw [extensionRegular_apply, h]

end

end Counting
