module

public import SchubertCounting.Paper.CountingCyclicTextRational
public import SchubertCounting.Paper.CountingCentralMultivarOre

/-! # Lemma 5.28: adjoining central indeterminates

`𝒟_T` is the algebra `cycText k m T` of Lemma 5.27 over `K(T)`, and `𝒟` is `cycText k m Empty`.

* `inclD`: `𝒟 → 𝒟_T`, entrywise `K → K(T)`; it carries the basis `D(a₁^i) S^j` of `𝒟` to that
  of `𝒟_T` (`inclD_textBasis`).
* `textTensor_bijective`: the map `F(T) ⊗_F 𝒟 → 𝒟_T` is bijective.
* `evalD`: `𝒟[T] → 𝒟_T`; `exists_evalD_div`: every element of `𝒟_T` is `P/f` with
  `P ∈ 𝒟[T]` and `0 ≠ f ∈ F[T]`; `textFrac`: `𝒟_T` is the division ring of fractions of `𝒟[T]`.
-/

@[expose] public section

namespace Counting.CyclicText

open MvPolynomial TensorProduct Matrix CentralMultivar

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K₀" => CycField k m Empty
local notation "F₀" => CycFixed k m Empty
local notation "KT" => CycField k m T
local notation "FT" => CycFixed k m T
local notation "𝒟₀" => cycText k m Empty
local notation "𝒟T" => cycText k m T
local notation "MatT" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)

/-- `K → K(T)` commutes with `σ⁻¹`. -/
theorem inclK_cycInv (x : K₀) :
    inclK k m T (cycInv k m Empty x) = cycInv k m T (inclK k m T x) := by
  have h := inclK_cycAut k m T ((cycAut k m Empty).symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  change inclK k m T ((cycAut k m Empty).symm x) = (cycAut k m T).symm (inclK k m T x)
  rw [h, AlgEquiv.symm_apply_apply]

/-- `K → K(T)` commutes with the powers of `σ`. -/
theorem inclK_pow_apply (n : ℕ) (x : K₀) :
    inclK k m T ((cycAut k m Empty ^ n) x) = (cycAut k m T ^ n) (inclK k m T x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, inclK_cycAut, ih, pow_succ',
      AlgEquiv.mul_apply]

/-- `K → K(T)` carries `S` to `S`. -/
theorem shiftS_map_inclK : (shiftS k m Empty).map (inclK k m T) = shiftS k m T := by
  ext p q
  simp only [Matrix.map_apply, shiftS_apply]
  split_ifs <;> simp [inclK_bVar]

/-- `K → K(T)` carries `D(v)` to `D(v)`. -/
theorem diagD_map_inclK (v : K₀) :
    (diagD k m Empty v).map (inclK k m T) = diagD k m T (inclK k m T v) := by
  rw [diagD, diagonal_map (map_zero _), diagD]
  simp only [inclK_pow_apply]

/-- `K → K(T)`, entrywise, carries `𝒟` into `𝒟_T`. -/
theorem map_inclK_mem {X : Matrix (Fin (m + 1)) (Fin (m + 1)) K₀} (hX : X ∈ 𝒟₀) :
    X.map (inclK k m T) ∈ 𝒟T := by
  have h := congrArg (fun Y => Y.map (inclK k m T)) ((mem_cycText k m Empty).mp hX)
  simp only [Matrix.map_mul, Matrix.map_map, shiftS_map_inclK] at h
  rw [mem_cycText, h, Matrix.map_map]
  congr 2
  funext x
  exact inclK_cycInv k m T x

/-- `𝒟 → 𝒟_T`, entrywise `K → K(T)`. -/
noncomputable def inclD : 𝒟₀ →+* 𝒟T where
  toFun X := ⟨X.1.map (inclK k m T), map_inclK_mem k m T X.2⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul
  map_zero' := Subtype.ext (Matrix.map_zero _ (map_zero _))
  map_add' _ _ := Subtype.ext (Matrix.map_add _ (map_add _) _ _)

/-- The map `𝒟 → 𝒟_T` is entrywise `K → K(T)`. -/
theorem coe_inclD (X : 𝒟₀) : (inclD k m T X : MatT) = X.1.map (inclK k m T) := rfl

/-- The map `𝒟 → 𝒟_T` carries the basis `D(a₁^i) S^j` of `𝒟` to that of `𝒟_T`. -/
theorem inclD_textBasis (ij : Fin (m + 1) × Fin (m + 1)) :
    inclD k m T (cycTextBasis k m Empty ij) = cycTextBasis k m T ij := by
  apply Subtype.ext
  rw [coe_inclD, cycTextBasis_apply, cycTextBasis_apply, Matrix.map_mul, diagD_map_inclK,
    map_pow, inclK_aVar, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
    shiftS_map_inclK]

/-- The map `𝒟 → 𝒟_T` is compatible with the scalars `F → F(T)`. -/
theorem inclD_algebraMap (c : F₀) :
    inclD k m T (algebraMap F₀ 𝒟₀ c) = algebraMap FT 𝒟T (inclF k m T c) := by
  apply Subtype.ext
  rw [coe_inclD]
  change (algebraMap F₀ (Matrix (Fin (m + 1)) (Fin (m + 1)) K₀) c).map (inclK k m T) =
    algebraMap FT MatT (inclF k m T c)
  rw [algebraMap_eq_diagonal, algebraMap_eq_diagonal, diagonal_map (map_zero _)]
  rfl

/-- `F(T)` as an algebra over `F`. -/
noncomputable abbrev fixedAlgebra : Algebra F₀ FT := (inclF k m T).toAlgebra

/-- `𝒟_T` as an algebra over `F`, through `F(T)`. -/
noncomputable abbrev textAlgebraF : Algebra F₀ 𝒟T :=
  ((algebraMap FT 𝒟T).comp (inclF k m T)).toAlgebra' fun c x =>
    Algebra.commutes (inclF k m T c) x

attribute [local instance low] fixedAlgebra textAlgebraF

/-- The scalars `F → F(T) → 𝒟_T` form a scalar tower. -/
theorem textTower : IsScalarTower F₀ FT 𝒟T := IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance low] textTower

/-- `𝒟 → 𝒟_T` as a homomorphism of `F`-algebras. -/
noncomputable def inclDAlg : 𝒟₀ →ₐ[F₀] 𝒟T :=
  { inclD k m T with commutes' := inclD_algebraMap k m T }

/-- (Lemma 5.28.) `𝒟_T = 𝒟 ⊗_F F(T)`: the map `F(T) ⊗_F 𝒟 → 𝒟_T`, `c ⊗ A ↦ cA`, is bijective. -/
theorem textTensor_bijective : Function.Bijective (baseChangeHom (S := FT) (inclDAlg k m T)) :=
  baseChangeHom_bijective _ (cycTextBasis k m Empty) (cycTextBasis k m T)
    (inclD_textBasis k m T)

/-- The central element `f(T)` of `𝒟_T` for `f ∈ F[T]`. -/
noncomputable def centralD (f : MvPolynomial T F₀) : 𝒟T := algebraMap FT 𝒟T (evalF k m T f)

/-- `𝒟[T] → 𝒟_T`. -/
noncomputable def evalD : Polys 𝒟₀ T →+* 𝒟T :=
  AddMonoidAlgebra.liftNCRingHom (inclD k m T)
    ((algebraMap FT 𝒟T).toMonoidHom.comp ((evalF k m T).toMonoidHom.comp (monomialOneHom F₀ T)))
    fun x y => show Commute (inclD k m T x)
      (algebraMap FT 𝒟T (evalF k m T (monomialOneHom F₀ T y))) from (Algebra.commutes _ _).symm

/-- `𝒟[T] → 𝒟_T` sends the monomial `A T^α` to `A · T^α`. -/
theorem evalD_single (α : T →₀ ℕ) (A : 𝒟₀) :
    evalD k m T (AddMonoidAlgebra.single α A) = inclD k m T A * centralD k m T (monomial α 1) := by
  rw [evalD, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

/-- The central elements `f(T)` are multiplicative in `f`. -/
theorem centralD_mul (f g : MvPolynomial T F₀) :
    centralD k m T (f * g) = centralD k m T f * centralD k m T g := by
  rw [centralD, centralD, centralD, (evalF k m T).map_mul, (algebraMap FT 𝒟T).map_mul]

/-- The central elements `f(T)` are additive in `f`. -/
theorem centralD_add (f g : MvPolynomial T F₀) :
    centralD k m T (f + g) = centralD k m T f + centralD k m T g := by
  rw [centralD, centralD, centralD, (evalF k m T).map_add, (algebraMap FT 𝒟T).map_add]

/-- The elements `f(T)` are central in `𝒟_T`. -/
theorem centralD_comm (Z : 𝒟T) (f : MvPolynomial T F₀) :
    Z * centralD k m T f = centralD k m T f * Z :=
  (Algebra.commutes (evalF k m T f) Z).symm

/-- Every central polynomial `f(T)` with `f ∈ F[T]` comes from `𝒟[T]`. -/
theorem exists_evalD_eq_centralD (f : MvPolynomial T F₀) :
    ∃ P : Polys 𝒟₀ T, evalD k m T P = centralD k m T f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap F₀ 𝒟₀ c), ?_⟩
    rw [evalD_single, inclD_algebraMap, centralD, centralD, ← (algebraMap FT 𝒟T).map_mul]
    congr 1
    simp [evalF]
  | add f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, by rw [(evalD k m T).map_add, hP, hQ, centralD_add]⟩
  | mul_X f t hf =>
    obtain ⟨P, hP⟩ := hf
    refine ⟨P * AddMonoidAlgebra.single (Finsupp.single t 1) 1, ?_⟩
    rw [(evalD k m T).map_mul, hP, evalD_single, (inclD k m T).map_one, one_mul,
      ← centralD_mul]
    rfl

/-- `X` has the form `P/f` with `P ∈ 𝒟[T]` and `0 ≠ f ∈ F[T]`. -/
def IsPolyFrac (X : 𝒟T) : Prop :=
  ∃ (P : Polys 𝒟₀ T) (f : MvPolynomial T F₀), f ≠ 0 ∧ X * centralD k m T f = evalD k m T P

/-- The central elements `f(T)` and `g(T)` commute. -/
theorem centralD_mul_comm (f g : MvPolynomial T F₀) :
    centralD k m T g * centralD k m T f = centralD k m T f * centralD k m T g := by
  rw [← centralD_mul, ← centralD_mul, mul_comm]

/-- `𝒟[T] → 𝒟_T` on `P G + Q F`. -/
theorem evalD_add_mul (P Q G F : Polys 𝒟₀ T) :
    evalD k m T (P * G + Q * F) =
      evalD k m T P * evalD k m T G + evalD k m T Q * evalD k m T F := by
  rw [(evalD k m T).map_add, (evalD k m T).map_mul, (evalD k m T).map_mul]

/-- Distributing `(X + Y) (fg)(T)` with the central factors reordered. -/
theorem add_mul_centralD (X Y : 𝒟T) (f g : MvPolynomial T F₀) :
    (X + Y) * centralD k m T (f * g) = X * centralD k m T f * centralD k m T g +
      Y * centralD k m T g * centralD k m T f := by
  rw [add_mul, centralD_mul, mul_assoc, mul_assoc, centralD_mul_comm k m T g f]

/-- Sums of fractions `P/f` are fractions `P/f`. -/
theorem isPolyFrac_add {X Y : 𝒟T} (hX : IsPolyFrac k m T X) (hY : IsPolyFrac k m T Y) :
    IsPolyFrac k m T (X + Y) := by
  obtain ⟨P, f, hf, hX⟩ := hX
  obtain ⟨Q, g, hg, hY⟩ := hY
  obtain ⟨F', hF'⟩ := exists_evalD_eq_centralD k m T f
  obtain ⟨G', hG'⟩ := exists_evalD_eq_centralD k m T g
  refine ⟨P * G' + Q * F', f * g, mul_ne_zero hf hg, ?_⟩
  calc (X + Y) * centralD k m T (f * g)
      = X * centralD k m T f * centralD k m T g + Y * centralD k m T g * centralD k m T f :=
        add_mul_centralD k m T X Y f g
    _ = evalD k m T P * centralD k m T g + evalD k m T Q * centralD k m T f := by rw [hX, hY]
    _ = evalD k m T P * evalD k m T G' + evalD k m T Q * evalD k m T F' := by rw [hF', hG']
    _ = evalD k m T (P * G' + Q * F') := (evalD_add_mul k m T P Q G' F').symm

/-- `0` is a fraction `P/f`. -/
theorem isPolyFrac_zero : IsPolyFrac k m T 0 :=
  ⟨0, 1, one_ne_zero, by rw [zero_mul, (evalD k m T).map_zero]⟩

/-- The central element of the constant polynomial `1` is `1`. -/
theorem centralD_one : centralD k m T 1 = 1 := by
  rw [centralD, (evalF k m T).map_one, (algebraMap FT 𝒟T).map_one]

/-- `𝒟[T] → 𝒟_T` on a product with a constant `A ∈ 𝒟`. -/
theorem evalD_mul_single (P : Polys 𝒟₀ T) (A : 𝒟₀) :
    evalD k m T (P * AddMonoidAlgebra.single 0 A) = evalD k m T P * inclD k m T A := by
  have h1 : centralD k m T (monomial 0 1) = 1 := by
    rw [monomial_zero', MvPolynomial.C_1, centralD_one]
  rw [(evalD k m T).map_mul, evalD_single, h1, mul_one]

/-- A scalar `c ∈ F(T)` times `B f(T)` is `(c f(T)) B`. -/
theorem smul_mul_centralD (c : FT) (B : 𝒟T) (f : MvPolynomial T F₀) :
    c • B * centralD k m T f = algebraMap FT 𝒟T (c * evalF k m T f) * B := by
  rw [Algebra.smul_def, mul_assoc, centralD_comm, ← mul_assoc, centralD,
    ← (algebraMap FT 𝒟T).map_mul]

/-- `c D(a₁^i) S^j` is a fraction `P/f` for every `c ∈ F(T)`. -/
theorem isPolyFrac_smul_basis (c : FT) (r : Fin (m + 1) × Fin (m + 1)) :
    IsPolyFrac k m T (c • cycTextBasis k m T r) := by
  obtain ⟨P, f, hf, hc⟩ := exists_evalF_div k m T c
  obtain ⟨P', hP'⟩ := exists_evalD_eq_centralD k m T P
  refine ⟨P' * AddMonoidAlgebra.single 0 (cycTextBasis k m Empty r), f, hf, ?_⟩
  calc c • cycTextBasis k m T r * centralD k m T f
      = algebraMap FT 𝒟T (c * evalF k m T f) * cycTextBasis k m T r :=
        smul_mul_centralD k m T c _ f
    _ = centralD k m T P * cycTextBasis k m T r := by rw [hc]; rfl
    _ = evalD k m T P' * inclD k m T (cycTextBasis k m Empty r) := by
        rw [hP', inclD_textBasis]
    _ = _ := (evalD_mul_single k m T P' _).symm

/-- (Lemma 5.28.) Every element of `𝒟_T` is `P/f` with `P ∈ 𝒟[T]` and `0 ≠ f ∈ F[T]`. -/
theorem exists_evalD_div (X : 𝒟T) : IsPolyFrac k m T X := by
  rw [← (cycTextBasis k m T).sum_repr X]
  exact Finset.sum_induction _ (IsPolyFrac k m T) (fun _ _ => isPolyFrac_add k m T)
    (isPolyFrac_zero k m T) fun r _ => isPolyFrac_smul_basis k m T _ r

/-- `f(T) ≠ 0` for `f ≠ 0`. -/
theorem centralD_ne_zero {f : MvPolynomial T F₀} (hf : f ≠ 0) : centralD k m T f ≠ 0 := by
  rw [centralD, Ne, map_eq_zero_iff _ (algebraMap FT 𝒟T).injective]
  exact fun h => hf (evalF_injective k m T (h.trans (evalF k m T).map_zero.symm))

/-- The `(p, q)` entry of an element of `𝒟`. -/
def textEntry (p q : Fin (m + 1)) (A : 𝒟₀) : K₀ := (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K₀) p q

/-- The `(p, q)` entry is additive. -/
theorem textEntry_add (p q : Fin (m + 1)) (A B : 𝒟₀) :
    textEntry k m p q (A + B) = textEntry k m p q A + textEntry k m p q B := rfl

/-- The `(p, q)` entry of `0` is `0`. -/
theorem textEntry_zero (p q : Fin (m + 1)) : textEntry k m p q 0 = 0 := rfl

/-- The polynomial in `K[T]` formed by the `(p, q)` entries of the coefficients of `P ∈ 𝒟[T]`. -/
noncomputable def entryPoly (p q : Fin (m + 1)) (P : Polys 𝒟₀ T) : MvPolynomial T K₀ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (textEntry k m p q) (textEntry_zero k m p q) P.coeff)

/-- The `(p, q)` entry of `P(T) ∈ 𝒟_T` is the entry polynomial evaluated at `T`. -/
theorem evalD_apply (P : Polys 𝒟₀ T) (p q : Fin (m + 1)) :
    (evalD k m T P : MatT) p q = evalK k m T (entryPoly k m T p q P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h0 : entryPoly k m T p q 0 = 0 := by
      apply AddMonoidAlgebra.coeff_injective
      ext α
      rw [entryPoly, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_zero,
        Finsupp.mapRange_apply]
      rfl
    rw [(evalD k m T).map_zero, h0, (evalK k m T).map_zero]
    rfl
  | add P Q hP hQ =>
    rw [(evalD k m T).map_add, Subalgebra.coe_add, Matrix.add_apply, hP, hQ,
      ← (evalK k m T).map_add]
    congr 1
    apply AddMonoidAlgebra.coeff_injective
    ext α
    rw [entryPoly, entryPoly, entryPoly, AddMonoidAlgebra.coeff_ofCoeff,
      AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_add,
      add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Finsupp.mapRange_apply]
    exact (textEntry_add k m p q _ _).symm
  | single α A =>
    rw [evalD_single, Subalgebra.coe_mul, centralD, Subalgebra.coe_algebraMap,
      algebraMap_eq_diagonal, mul_diagonal, coe_inclD, Matrix.map_apply]
    simp only [entryPoly, AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single,
      AddMonoidAlgebra.ofCoeff_single, Pi.algebraMap_apply]
    change _ * ((evalF k m T (monomial α 1) : FT) : KT) = _
    rw [coe_evalF, map_monomial]
    simp only [evalK, coe_eval₂Hom, eval₂_monomial, map_one, one_mul]
    rw [single_eq_monomial, eval₂_monomial]
    rfl

/-- `𝒟[T] → 𝒟_T` is injective, since `T` is algebraically independent over `K`. -/
theorem evalD_injective : Function.Injective (evalD k m T) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply AddMonoidAlgebra.coeff_injective
  ext α p q
  have h := evalD_apply k m T P p q
  rw [hP, Subalgebra.coe_zero, Matrix.zero_apply, eq_comm,
    map_eq_zero_iff _ (evalK_injective k m T)] at h
  have h2 := congrArg (fun F : MvPolynomial T K₀ => F.coeff α) h
  rw [entryPoly, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply] at h2
  exact h2

variable [Fintype T]

/-- `Frac(𝒟[T]) → 𝒟_T`. -/
noncomputable def textFracHom : Frac 𝒟₀ T →+* 𝒟T :=
  CentralMultivar.lift (evalD k m T) fun P hP => by
    refine isUnit_iff_ne_zero.mpr fun h => hP ?_
    exact evalD_injective k m T (by rw [h, (evalD k m T).map_zero])

/-- `Frac(𝒟[T]) → 𝒟_T` extends `𝒟[T] → 𝒟_T`. -/
theorem textFracHom_ofPoly (P : Polys 𝒟₀ T) : textFracHom k m T (ofPoly P) = evalD k m T P :=
  lift_ofPoly _ _ P

/-- `Frac(𝒟[T]) → 𝒟_T` is injective. -/
theorem textFracHom_injective : Function.Injective (textFracHom k m T) :=
  (textFracHom k m T).injective

/-- `Frac(𝒟[T]) → 𝒟_T` is surjective. -/
theorem textFracHom_surjective : Function.Surjective (textFracHom k m T) := by
  intro X
  obtain ⟨P, f, hf, h⟩ := exists_evalD_div k m T X
  obtain ⟨Q, hQ⟩ := exists_evalD_eq_centralD k m T f
  have hQ0 : (ofPoly Q : Frac 𝒟₀ T) ≠ 0 := by
    intro h0
    apply centralD_ne_zero k m T hf
    rw [← hQ, ← textFracHom_ofPoly k m T Q, h0, (textFracHom k m T).map_zero]
  refine ⟨ofPoly P * (ofPoly Q)⁻¹, ?_⟩
  calc textFracHom k m T (ofPoly P * (ofPoly Q)⁻¹)
      = textFracHom k m T (ofPoly P) * textFracHom k m T (ofPoly Q)⁻¹ :=
        (textFracHom k m T).map_mul _ _
    _ = evalD k m T P * textFracHom k m T (ofPoly Q)⁻¹ :=
        congrArg (· * _) (textFracHom_ofPoly k m T P)
    _ = X * evalD k m T Q * textFracHom k m T (ofPoly Q)⁻¹ :=
        congrArg (· * _) (h.symm.trans (congrArg (X * ·) hQ.symm))
    _ = X * textFracHom k m T (ofPoly Q * (ofPoly Q)⁻¹) := by
        rw [mul_assoc]
        exact congrArg (X * ·) (((textFracHom k m T).map_mul _ _).trans
          (congrArg (· * _) (textFracHom_ofPoly k m T Q))).symm
    _ = X := by
        rw [mul_inv_cancel₀ hQ0]
        exact (congrArg (X * ·) (textFracHom k m T).map_one).trans (mul_one X)

/-- `Frac(𝒟[T]) → 𝒟_T` is bijective. -/
theorem textFracHom_bijective : Function.Bijective (textFracHom k m T) :=
  ⟨textFracHom_injective k m T, textFracHom_surjective k m T⟩

/-- `𝒟_T` is the division ring of fractions of `𝒟[T]`. -/
noncomputable def textFrac : Frac 𝒟₀ T ≃+* 𝒟T :=
  RingEquiv.ofBijective _ (textFracHom_bijective k m T)

end Counting.CyclicText
