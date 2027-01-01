module

public import SchubertCounting.Paper.CountingUniSquareCentral
public import SchubertCounting.Paper.CountingUniSquareSplit
public import SchubertCounting.Paper.CountingSquareTestUniversal
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Invertibility at a tuple gives generic invertibility, by a splitting field

This is (ii) ⇒ (i) of Proposition 7.40 for a division ring `E` finite-dimensional over its
center `Z`. Let `Ω` be a splitting field with `ι : E ↪ Mat_r(Ω)` (`exists_splitting_embedding`).

* `UniSquare.splitPoly`: `ι` on `E[ν]`, sending the central variables to scalars, into
  `Mat_r(Ω[ν])`.
* `UniSquare.splitFrac`: by central multiples (`exists_central_multiple`) the image of every
  nonzero polynomial has nonzero determinant, so `ι` extends to `E(ν) → Mat_r(Ω(ν))`. This is
  the splitting of `E(ν)` by `Ω(ν)` given by Lemma 5.28.
* `generic_of_specialization_split`: if `A(Y)` is invertible for central matrices `Y` of size
  `h`, the image of `A(G)` is an `rah × rah` matrix over `Ω[ν]` whose determinant specializes at
  `Y` to the determinant of the image of `A(Y)`, hence is nonzero; a nonzero kernel vector of
  `A(G)` would give a nonzero vector annihilated by it. So `A(G)` is invertible.
* `generic_of_tuple`: with the block repetition `Y^{(c)} = Y ⊕ ⋯ ⊕ Y`, invertibility of `A(Y)`
  gives generic invertibility at every size `h c`.
-/

@[expose] public section

namespace Counting

open Matrix Module CentralMultivar SkewFields FixedJoin

noncomputable section

universe u

namespace UniSquare

variable {E : Type u} [DivisionRing E] {Ω : Type u} [Field Ω] {r : ℕ} {ν : Type*}

/-- The embedding `ι : E → Mat_r(Ω)` on polynomials, the central variables going to scalars. -/
def splitPoly (ι : E →+* Matrix (Fin r) (Fin r) Ω) :
    Polys E ν →+* Matrix (Fin r) (Fin r) (MvPolynomial ν Ω) :=
  AddMonoidAlgebra.liftNCRingHom ((RingHom.mapMatrix MvPolynomial.C).comp ι)
    ((Matrix.scalar (Fin r)).toMonoidHom.comp (MvPolynomial.monomialOneHom Ω ν))
    (fun _ _ => (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm)

private theorem monomialOne_ofAdd (m : ν →₀ ℕ) :
    MvPolynomial.monomialOneHom Ω ν (Multiplicative.ofAdd m) = MvPolynomial.monomial m 1 := rfl

/-- `ι` on constants. -/
theorem splitPoly_const (ι : E →+* Matrix (Fin r) (Fin r) Ω) (e : E) :
    splitPoly (ν := ν) ι (AddMonoidAlgebra.single 0 e) = (ι e).map MvPolynomial.C := by
  rw [splitPoly, AddMonoidAlgebra.liftNCRingHom_single]
  simp

/-- `ι` on a variable. -/
theorem splitPoly_var (ι : E →+* Matrix (Fin r) (Fin r) Ω) (v : ν) :
    splitPoly ι (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : E)) =
      Matrix.scalar (Fin r) (MvPolynomial.X v) := by
  rw [splitPoly, AddMonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply, map_one, map_one,
    one_mul, MonoidHom.comp_apply, monomialOne_ofAdd]
  rfl

/-- On central polynomials `ι` is the scalar matrix of the image polynomial. -/
theorem splitPoly_cpoly (ι : E →+* Matrix (Fin r) (Fin r) Ω)
    (φ : Subring.center E →+* Ω) (hc : ∀ z : Subring.center E, ι z = Matrix.scalar (Fin r) (φ z))
    (f : MvPolynomial ν (Subring.center E)) :
    splitPoly ι (cpoly f) = Matrix.scalar (Fin r) (MvPolynomial.map φ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single m c =>
    rw [cpoly_single, splitPoly, AddMonoidAlgebra.liftNCRingHom_single, MonoidHom.comp_apply,
      monomialOne_ofAdd]
    change (ι (c : E)).map MvPolynomial.C * _ = _
    rw [hc, show (AddMonoidAlgebra.single m c : MvPolynomial ν (Subring.center E)) =
      MvPolynomial.monomial m c from rfl, MvPolynomial.map_monomial]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply, MvPolynomial.C_mul_monomial]
    · simp [Matrix.scalar_apply, hij]

variable [FiniteDimensional (Subring.center E) E]

/-- The image of a nonzero polynomial has nonzero determinant. -/
theorem splitPoly_det_ne_zero (ι : E →+* Matrix (Fin r) (Fin r) Ω)
    (φ : Subring.center E →+* Ω) (hc : ∀ z : Subring.center E, ι z = Matrix.scalar (Fin r) (φ z))
    {P : Polys E ν} (hP : P ≠ 0) : (splitPoly ι P).det ≠ 0 := by
  classical
  obtain ⟨Q, f, hf, hPQ⟩ := exists_central_multiple (Module.finBasis (Subring.center E) E) hP
  have h := congrArg (fun X => (splitPoly ι X).det) hPQ
  simp only [map_mul, Matrix.det_mul, splitPoly_cpoly ι φ hc, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  intro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero _ ((map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr hf)
    h.symm

variable [Fintype ν]

/-- The splitting of `E(ν)` by `Ω(ν)`: `ι` extended to the central fractions. -/
def splitFrac (ι : E →+* Matrix (Fin r) (Fin r) Ω) (φ : Subring.center E →+* Ω)
    (hc : ∀ z : Subring.center E, ι z = Matrix.scalar (Fin r) (φ z)) :
    Frac E ν →+* Matrix (Fin r) (Fin r) (FractionRing (MvPolynomial ν Ω)) :=
  lift ((algebraMap (MvPolynomial ν Ω) (FractionRing (MvPolynomial ν Ω))).mapMatrix.comp
    (splitPoly ι)) fun p hp => by
      rw [Matrix.isUnit_iff_isUnit_det, RingHom.comp_apply, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (splitPoly_det_ne_zero ι φ hc hp))

/-- `ι` on fractions extends `ι` on polynomials. -/
theorem splitFrac_ofPoly (ι : E →+* Matrix (Fin r) (Fin r) Ω) (φ : Subring.center E →+* Ω)
    (hc : ∀ z : Subring.center E, ι z = Matrix.scalar (Fin r) (φ z)) (p : Polys E ν) :
    splitFrac ι φ hc (ofPoly p) =
      (splitPoly ι p).map (algebraMap (MvPolynomial ν Ω) (FractionRing (MvPolynomial ν Ω))) :=
  lift_ofPoly _ _ _

/-- The central letters of `A(G)` as polynomials: `Id_h` for the constant letter. -/
def polyLetter {l H : ℕ} : Option (Fin l) → Fin H → Fin H → Polys E (FoldedPassiveVar l H)
  | none, p, q => if p = q then 1 else 0
  | some i, p, q => AddMonoidAlgebra.single (Finsupp.single (i, p, q) 1) 1

/-- The generic evaluation `A(G)` with polynomial entries. -/
def polyGeneric {l a : ℕ} (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (H : ℕ) :
    Matrix (Fin a × Fin H) (Fin a × Fin H) (Polys E (FoldedPassiveVar l H)) := fun p q =>
  ∑ f, AddMonoidAlgebra.single 0 (A f p.1 q.1) * polyLetter f p.2 q.2

omit [FiniteDimensional (Subring.center E) E] in
/-- `A(G)` over `E(G)` is the image of the polynomial matrix. -/
theorem sqGeneric_eq_map {l a : ℕ} (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (H : ℕ) :
    sqGeneric A H = (polyGeneric A H).map ofPoly := by
  refine Matrix.ext fun p q => ?_
  simp only [sqGeneric, divisionPencilTensor, polyGeneric, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  cases f with
  | none =>
    by_cases h : p.2 = q.2
    · simp [scalarCentralTuple, optLetter, polyLetter, h]
    · simp [scalarCentralTuple, optLetter, polyLetter, h]
  | some i => rfl

end UniSquare

open UniSquare

private theorem compRing_entry {n R : Type*} [Fintype n] [AddCommMonoid R] [Mul R] {r : ℕ}
    (M : Matrix n n (Matrix (Fin r) (Fin r) R)) (p q : n) (i k : Fin r) :
    Matrix.compRingEquiv n (Fin r) R M (p, i) (q, k) = M p q i k := rfl

/-- **(ii) ⇒ (i) of Proposition 7.40**, splitting-field form. Let `E` be a division ring
finite-dimensional over its center and `A` an affine pencil over `E`. If `A(Y)` is invertible for
a tuple `Y` of matrices of size `h` over a central field `K`, then `A` is generically invertible
at size `h`. -/
theorem generic_of_specialization_split {E : Type u} [DivisionRing E]
    [FiniteDimensional (Subring.center E) E] {K : Type*} [Field K] [Algebra K E] {l a H : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (Y : Fin l → Matrix (Fin H) (Fin H) K)
    (hY : IsUnit (tensMat A (optLetter Y))) : IsUnit (sqGeneric A H) := by
  classical
  obtain ⟨Ω, _, _, r, -, ι, hι, hc⟩ := exists_splitting_embedding E
  let φ := algebraMap (Subring.center E) Ω
  let R := MvPolynomial (FoldedPassiveVar l H) Ω
  let F := FractionRing R
  let ιP : Polys E (FoldedPassiveVar l H) →+* Matrix (Fin r) (Fin r) R := splitPoly ι
  let ιG := splitFrac (ν := FoldedPassiveVar l H) ι φ hc
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      exact absurd (hι (Subsingleton.elim (ι 1) (ι 0))) one_ne_zero
    · exact h
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let n := Fin a × Fin H
  let Np : Matrix (n × Fin r) (n × Fin r) R :=
    Matrix.compRingEquiv n (Fin r) R ((polyGeneric A H).map ιP)
  have hN : Matrix.compRingEquiv n (Fin r) F ((sqGeneric A H).map ιG) =
      Np.map (algebraMap R F) := by
    rw [sqGeneric_eq_map]
    refine Matrix.ext fun ⟨p, i⟩ ⟨q, k⟩ => ?_
    simp only [compRing_entry, Np, Matrix.map_apply]
    rw [splitFrac_ofPoly]
    rfl
  let κ : K →+* Subring.center E :=
    { toFun := fun x => ⟨algebraMap K E x, Subring.mem_center_iff.mpr fun g =>
        (Algebra.commutes x g).symm⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let x : FoldedPassiveVar l H → Ω := fun v => φ (κ (Y v.1 v.2.1 v.2.2))
  have hK (y : K) : ι (algebraMap K E y) = Matrix.scalar (Fin r) (φ (κ y)) := hc (κ y)
  have hEval : Np.map (MvPolynomial.eval x) =
      Matrix.compRingEquiv n (Fin r) Ω ((tensMat A (optLetter Y)).map ι) := by
    refine Matrix.ext fun ⟨⟨p, s⟩, i⟩ ⟨⟨q, t⟩, k⟩ => ?_
    simp only [compRing_entry, Np, Matrix.map_apply, polyGeneric, tensMat, map_sum, map_mul,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [splitPoly_const, hK, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Matrix.map_apply, MvPolynomial.eval_C]
    congr 1
    cases f with
    | none =>
      by_cases hst : s = t
      · subst hst
        by_cases hjk : j = k <;> simp [polyLetter, optLetter, hjk, Matrix.scalar_apply]
      · by_cases hjk : j = k <;> simp [polyLetter, optLetter, hst, hjk, Matrix.scalar_apply]
    | some e =>
      simp only [polyLetter, optLetter, Option.elim]
      rw [splitPoly_var]
      by_cases hjk : j = k <;> simp [hjk, Matrix.scalar_apply, x]
  have hdetNp : Np.det ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval x) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hEval, map_zero] at h
    have hu : IsUnit (Matrix.compRingEquiv n (Fin r) Ω ((tensMat A (optLetter Y)).map ι)) :=
      (hY.map ι.mapMatrix).map (Matrix.compRingEquiv n (Fin r) Ω)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero h
  have hdetN : (Matrix.compRingEquiv n (Fin r) F ((sqGeneric A H).map ιG)).det ≠ 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hdetNp
  rw [SkewFields.isUnit_iff_mulVec_eq_zero]
  intro v hv
  by_contra hv0
  obtain ⟨q₀, hq₀⟩ : ∃ q, v q ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  have hG : ιG (v q₀) ≠ 0 := (map_ne_zero ιG).mpr hq₀
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, ιG (v q₀) i j ≠ 0 := by
    by_contra! h
    exact hG (Matrix.ext h)
  let w : n × Fin r → F := fun P => ιG (v P.1) P.2 j₀
  have hw0 : w ≠ 0 := fun h => hij (congrFun h (q₀, i₀))
  have hNw : Matrix.compRingEquiv n (Fin r) F ((sqGeneric A H).map ιG) *ᵥ w = 0 := by
    funext ⟨p, i⟩
    have hp := congrArg (fun y => ιG y i j₀) (congrFun hv p)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply,
      Pi.zero_apply, map_zero, Matrix.zero_apply] at hp
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, compRing_entry,
      Matrix.map_apply, Pi.zero_apply, w]
    exact hp
  exact hdetN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hNw⟩)

/-- **(ii) ⇒ (i) of Proposition 7.40.** If `A(T)` is invertible for central matrices `T` of size
`h`, the `c`-fold block repetition `T^{(c)}` gives `A(T^{(c)}) = A(T) ⊕ ⋯ ⊕ A(T)` invertible, so
`A` is generically invertible at size `h c`. -/
theorem generic_of_tuple {E : Type u} [DivisionRing E] [FiniteDimensional (Subring.center E) E]
    {K : Type*} [Field K] [Algebra K E] {l a h : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (T : Fin l → Matrix (Fin h) (Fin h) K)
    (hT : IsUnit (tensMat A (optLetter T))) (c : ℕ) : IsUnit (sqGeneric A (h * c)) :=
  generic_of_specialization_split A _ (tensMat_repeat A T c hT)

end

end Counting
