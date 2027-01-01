module

public import SchubertCounting.Paper.CountingResidueLaurentFiber

/-! # Points of the Laurent chart and its equation algebras -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {ι : Type*} [Fintype ι]
variable (R : Type*) [CommRing R]

/-- The multiplicative exponent-group algebra is the open polynomial torus. -/
theorem polynomialToLaurentTorus_isLocalization :
    let _ := (polynomialToLaurentTorus R (ι := ι)).toRingHom.toAlgebra
    IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι R))
      (MonoidAlgebra R (Multiplicative (ι → ℤ))) := by
  let A := AddMonoidAlgebra R (ι → ℤ)
  let B := MonoidAlgebra R (Multiplicative (ι → ℤ))
  let _ : Algebra (MvPolynomial ι R) A := (polynomialToLaurent R).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι R) B := (polynomialToLaurentTorus R).toRingHom.toAlgebra
  let e : A ≃ₐ[MvPolynomial ι R] B :=
    AlgEquiv.ofCommutes (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (ι → ℤ)).toRingEquiv
      fun _ => rfl
  let _ := polynomialToLaurent_isLocalization (ι := ι) R
  exact IsLocalization.isLocalization_of_algEquiv _ e

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Evaluation at the torus coordinates identifies Laurent algebra points with tuples of
units in the target ring. -/
noncomputable def laurentTorusPointsEquiv :
    (MonoidAlgebra R (Multiplicative (ι → ℤ)) →ₐ[R] S) ≃
      {x : ι → S // ∀ i, IsUnit (x i)} := by
  classical
  let P := MvPolynomial ι R
  let L := MonoidAlgebra R (Multiplicative (ι → ℤ))
  let F := polynomialToLaurentTorus R (ι := ι)
  let _ : Algebra P L := F.toRingHom.toAlgebra
  let _ : IsScalarTower R P L := IsScalarTower.of_algebraMap_eq (fun r => (F.commutes r).symm)
  let u : P := ∏ i, X i
  let _ : IsLocalization.Away u L := polynomialToLaurentTorus_isLocalization R
  let units (f : L →ₐ[R] S) : {x : ι → S // ∀ i, IsUnit (x i)} :=
    ⟨fun i => f (F (X i)), fun i =>
      (IsLocalization.Away.isUnit_of_dvd (S := L) u
        (Finset.dvd_prod_of_mem X (Finset.mem_univ i))).map f⟩
  let hProd (x : {x : ι → S // ∀ i, IsUnit (x i)}) : IsUnit (aeval x.val u) := by
    rw [show u = ∏ i, X i from rfl, map_prod]
    simp_rw [aeval_X]
    exact (IsUnit.submonoid S).prod_mem fun i _ => x.property i
  let lift (x : {x : ι → S // ∀ i, IsUnit (x i)}) : L →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom u (hProd x)
  have hElem (x : {x : ι → S // ∀ i, IsUnit (x i)}) (p : P) :
      lift x (F p) = aeval x.val p :=
    IsLocalization.Away.lift_eq u (hProd x) p
  refine ⟨units, lift, ?_, ?_⟩
  · intro f
    apply IsLocalization.algHom_ext (Submonoid.powers u)
    ext i
    change lift (units f) (F (X i)) = f (F (X i))
    rw [hElem, aeval_X]
  · intro x
    apply Subtype.ext
    funext i
    change lift x (F (X i)) = x.val i
    rw [hElem, aeval_X]

/-- Evaluating a Laurent algebra point on a polynomial agrees with polynomial evaluation
at its coordinate tuple. -/
theorem laurentTorusPointsEquiv_eval (f : MonoidAlgebra R (Multiplicative (ι → ℤ)) →ₐ[R] S)
    (Q : MvPolynomial ι R) :
    f (polynomialToLaurentTorus R Q) = aeval (laurentTorusPointsEquiv R S f).val Q := by
  have h : f.comp (polynomialToLaurentTorus R) =
      aeval (laurentTorusPointsEquiv R S f).val := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    rfl
  exact DFunLike.congr_fun h Q

/-- Points of a Laurent equation algebra are precisely the tuples of units where the
original polynomial equations vanish. -/
noncomputable def laurentEquationPointsEquiv {d : ℕ} (f : Fin d → MvPolynomial ι R) :
    ((MonoidAlgebra R (Multiplicative (ι → ℤ)) ⧸
      Ideal.ofList (List.ofFn (polynomialToLaurentTorus R ∘ f))) →ₐ[R] S) ≃
      {x : {x : ι → S // ∀ i, IsUnit (x i)} // ∀ i, aeval x.val (f i) = 0} := by
  let L := MonoidAlgebra R (Multiplicative (ι → ℤ))
  let F := polynomialToLaurentTorus R (ι := ι)
  let I := Ideal.ofList (List.ofFn (F ∘ f))
  let j := Ideal.Quotient.mkₐ R I
  let e := laurentTorusPointsEquiv (ι := ι) R S
  let X := {x : ι → S // ∀ i, IsUnit (x i)}
  let Y := {x : X // ∀ i, aeval x.val (f i) = 0}
  let toPoint (g : (L ⧸ I) →ₐ[R] S) : Y := ⟨e (g.comp j), fun i => by
    rw [← laurentTorusPointsEquiv_eval, AlgHom.comp_apply]
    change g (Ideal.Quotient.mk I (F (f i))) = 0
    have hi : F (f i) ∈ I := by
      apply Ideal.subset_span
      change F (f i) ∈ List.ofFn (F ∘ f)
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]⟩
  let hZero (x : Y) : I ≤ RingHom.ker (e.symm x.val : L →+* S) := by
    apply Ideal.span_le.mpr
    intro y hy
    change y ∈ List.ofFn (F ∘ f) at hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    change (e.symm x.val) (F (f i)) = 0
    rw [laurentTorusPointsEquiv_eval]
    change aeval (e (e.symm x.val)).val (f i) = 0
    rw [Equiv.apply_symm_apply]
    exact x.property i
  let fromPoint (x : Y) : (L ⧸ I) →ₐ[R] S :=
    Ideal.Quotient.liftₐ I (e.symm x.val) (hZero x)
  refine ⟨toPoint, fromPoint, ?_, ?_⟩
  · intro g
    apply AlgHom.ext
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I y
    change e.symm (e (g.comp j)) a = g (j a)
    rw [Equiv.symm_apply_apply]
    rfl
  · intro x
    apply Subtype.ext
    change e ((fromPoint x).comp j) = x.val
    have h : (fromPoint x).comp j = e.symm x.val := DFunLike.ext _ _ fun _ => rfl
    rw [h, Equiv.apply_symm_apply]

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Scaling by a nonzero tuple identifies the torus of valuation-ring units with
tuples having the prescribed valuations. -/
noncomputable def valuationFiberScaleEquiv (v : Valuation K Γ₀) (r : ι → K)
    (hr : ∀ i, r i ≠ 0) :
    (ι → v.valuationSubringˣ) ≃ {q : ι → K // ∀ i, v (q i) = v (r i)} := by
  let O := v.valuationSubring
  have hUnit (x : Oˣ) : v ((x : O) : K) = 1 := by
    have hn : (x : O) ∉ IsLocalRing.maximalIdeal O := IsLocalRing.notMem_maximalIdeal.mpr x.isUnit
    rw [v.mem_maximalIdeal_iff] at hn
    exact le_antisymm x.val.property (le_of_not_gt hn)
  let toFiber (x : ι → Oˣ) : {q : ι → K // ∀ i, v (q i) = v (r i)} :=
    ⟨fun i => r i * (↑(x i) : O), fun i => by rw [v.map_mul, hUnit, mul_one]⟩
  let ratio (q : {q : ι → K // ∀ i, v (q i) = v (r i)}) (i : ι) : O := by
    have he : v (q.val i / r i) = 1 := by
      rw [v.map_div, q.property i, div_self (v.ne_zero_iff.mpr (hr i))]
    exact ⟨q.val i / r i, he.le⟩
  have ratioUnit (q : {q : ι → K // ∀ i, v (q i) = v (r i)}) (i : ι) :
      IsUnit (ratio q i) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    have hl := v.mem_maximalIdeal_iff.mp h
    change v (q.val i / r i) < 1 at hl
    rw [v.map_div, q.property i, div_self (v.ne_zero_iff.mpr (hr i))] at hl
    exact (lt_irrefl _ hl)
  let fromFiber (q : {q : ι → K // ∀ i, v (q i) = v (r i)}) : ι → Oˣ :=
    fun i => (ratioUnit q i).unit
  refine ⟨toFiber, fromFiber, ?_, ?_⟩
  · intro x
    funext i
    apply Units.ext
    change ((ratioUnit (toFiber x) i).unit : O) = (x i : O)
    rw [IsUnit.unit_spec]
    apply Subtype.ext
    change (r i * (↑(x i) : O)) / r i = _
    rw [mul_comm, mul_div_cancel_right₀ _ (hr i)]
  · intro q
    apply Subtype.ext
    funext i
    change r i * (↑((ratioUnit q i).unit : O) : K) = q.val i
    rw [IsUnit.unit_spec]
    change r i * (q.val i / r i) = q.val i
    rw [mul_comm, div_mul_cancel₀ _ (hr i)]

end Counting
