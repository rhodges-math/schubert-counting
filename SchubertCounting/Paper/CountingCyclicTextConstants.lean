module

public import SchubertCounting.Paper.CountingCyclicTextRational

/-! # The fields after a finite extension of the constants

Let `k'/k` be a finite extension, `K' = k'(a₁, …, a_h, b, T)`, with `σ` extended to `K'` by fixing
`k'` pointwise.

* `constExt`: `K → K'`, the identity on the variables; it commutes with `σ` (`constExt_cycAut`).
* `constBasis`: a `k`-basis `e` of `k'` is a `K`-basis of `K'`.
* `constBasis_repr_cycAut`: `σ` acts on the coordinates in this basis;
  `mem_cycFixed_iff_repr`: `σ(v) = v` if and only if every coordinate of `v` is fixed, so
  `(K')^σ = k'F`.
-/

@[expose] public section

namespace Counting.CyclicText

open MvPolynomial

variable (k k' : Type) [Field k] [Field k'] [Algebra k k'] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "K'" => CycField k' m T
local notation "R" => MvPolynomial (CycVar m T) k
local notation "R'" => MvPolynomial (CycVar m T) k'

/-- `K = k(a, b, T) → K' = k'(a, b, T)`, the identity on the variables. -/
noncomputable def constExt : K →+* K' :=
  IsFractionRing.lift (g := (algebraMap R' K').comp (map (algebraMap k k')))
    ((IsFractionRing.injective R' K').comp (map_injective _ (algebraMap k k').injective))

/-- On polynomials, `K → K'` is the map of coefficients along `k → k'`. -/
theorem constExt_algebraMap (p : R) :
    constExt k k' m T (algebraMap R K p) = algebraMap R' K' (map (algebraMap k k') p) :=
  IsFractionRing.lift_algebraMap _ _

/-- A constant polynomial of `k'[b, a, T]` is the constant of `K'`. -/
theorem algebraMap_C' (a : k') : algebraMap R' K' (C a) = algebraMap k' K' a := by
  rw [IsScalarTower.algebraMap_apply k' R' K', MvPolynomial.algebraMap_eq]

/-- `K → K'` restricts to `k → k'` on the constants. -/
theorem constExt_const (a : k) :
    constExt k k' m T (algebraMap k K a) = algebraMap k' K' (algebraMap k k' a) := by
  rw [IsScalarTower.algebraMap_apply k R K, MvPolynomial.algebraMap_eq, constExt_algebraMap,
    map_C, algebraMap_C']

/-- `K → K'` commutes with `σ`. -/
theorem constExt_cycAut (x : K) :
    constExt k k' m T (cycAut k m T x) = cycAut k' m T (constExt k k' m T x) := by
  have h : (constExt k k' m T).comp (cycAut k m T).toAlgHom.toRingHom =
      (cycAut k' m T).toAlgHom.toRingHom.comp (constExt k k' m T) := by
    refine IsFractionRing.ringHom_ext (A := R) fun p => ?_
    change constExt k k' m T (rationalVarPerm k _ (cycVarPerm m T) (algebraMap R K p)) =
      rationalVarPerm k' _ (cycVarPerm m T) (constExt k k' m T (algebraMap R K p))
    rw [rationalVarPerm_poly, constExt_algebraMap, constExt_algebraMap, rationalVarPerm_poly,
      map_rename]
  exact RingHom.congr_fun h x

/-- `K → K'` sends `a_i` to `a_i`. -/
theorem constExt_aVar (i : Fin (m + 1)) : constExt k k' m T (aVar k m T i) = aVar k' m T i := by
  rw [aVar, aVar, constExt_algebraMap, map_X]

/-- `K → K'` sends `b` to `b`. -/
theorem constExt_bVar : constExt k k' m T (bVar k m T) = bVar k' m T := by
  rw [bVar, bVar, constExt_algebraMap, map_X]

/-- `K'` as a `K`-algebra through `constExt`. -/
noncomputable abbrev constAlgebra : Algebra K K' := (constExt k k' m T).toAlgebra

attribute [local instance low] constAlgebra

variable {k k'} {ι : Type} [Fintype ι] (e : Module.Basis ι k k')

/-- The basis vectors `e_i ∈ k' ⊆ K'`. -/
noncomputable def constVec (i : ι) : K' := algebraMap k' K' (e i)

local notation "V" => Submodule.span K (Set.range (constVec m T e))

/-- The constants of `k'` lie in the `K`-span of the basis `e`. -/
theorem algebraMap_mem_span (c : k') : algebraMap k' K' c ∈ V := by
  rw [← e.sum_repr c, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : algebraMap k' K' (e.repr c i • e i) =
      algebraMap k K (e.repr c i) • constVec m T e i := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, constExt_const]
    rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The `K`-span of the basis `e` is closed under multiplication. -/
theorem mul_mem_span {x y : K'} (hx : x ∈ V) (hy : y ∈ V) : x * y ∈ V := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [constVec, constVec, ← map_mul]
      exact algebraMap_mem_span m T e _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- The `K`-span of `e` as a subalgebra of `K'`. -/
noncomputable def constSpan : Subalgebra K K' :=
  (Submodule.span K (Set.range (constVec m T e))).toSubalgebra
    (by simpa using algebraMap_mem_span m T e 1)
    fun _ _ hx hy => mul_mem_span m T e hx hy

/-- Membership in the subalgebra spanned by `e` is membership in the `K`-span of `e`. -/
theorem mem_constSpan (x : K') : x ∈ constSpan m T e ↔ x ∈ V := Iff.rfl

/-- Every polynomial of `k'[b, a, T]` lies in the `K`-span of the basis `e`. -/
theorem algebraMap_poly_mem (P : R') : algebraMap R' K' P ∈ constSpan m T e := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [algebraMap_C']; exact algebraMap_mem_span m T e c
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P v hP =>
    rw [map_mul]
    refine mul_mem hP ?_
    have h : algebraMap R' K' (X v) = algebraMap K K' (algebraMap R K (X v)) := by
      rw [RingHom.algebraMap_toAlgebra, constExt_algebraMap, map_X]
    rw [h]
    exact Subalgebra.algebraMap_mem _ _

/-- The basis `e` spans `K'` over `K`. -/
theorem span_constVec : ⊤ ≤ V := by
  intro x _
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := R') x
  have hfg : (constSpan m T e).toSubmodule.FG := Submodule.fg_span (Set.finite_range _)
  have hQm := algebraMap_poly_mem m T e Q
  rw [div_eq_mul_inv, ← mem_constSpan]
  exact mul_mem (algebraMap_poly_mem m T e P)
    ((IsIntegral.of_mem_of_fg _ hfg _ hQm).inv_mem hQm)

/-- The basis `e` of `k'` over `k` is linearly independent over `K`. -/
theorem linearIndependent_constVec : LinearIndependent K (constVec m T e) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Finset.univ.image c)
  choose P hP using fun i => hd (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
  have hd0 : algebraMap R K d ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ le_rfl d.2
  have hsum : ∑ i, map (algebraMap k k') (P i) * C (e i) = 0 := by
    apply IsFractionRing.injective R' K'
    have hterm (i : ι) : algebraMap R' K' (map (algebraMap k k') (P i) * C (e i)) =
        constExt k k' m T (algebraMap R K d) * (c i • constVec m T e i) := by
      rw [map_mul, ← constExt_algebraMap, hP i, algebraMap_C', Algebra.smul_def,
        Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, mul_assoc]
      rfl
    rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hc,
      mul_zero]
  have hP0 (i : ι) : P i = 0 := by
    ext α
    have h := congrArg (fun p : R' => p.coeff α) hsum
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h
    simp only [mul_comm _ (C _), coeff_C_mul, coeff_map] at h
    have h' : ∑ j, (P j).coeff α • e j = 0 := by simpa [Algebra.smul_def, mul_comm] using h
    simpa using Fintype.linearIndependent_iff.mp e.linearIndependent _ h' i
  intro i
  have h := hP i
  rw [hP0 i, map_zero, Algebra.smul_def] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd0

/-- A `k`-basis of `k'` is a `K`-basis of `K' = k'(a, b, T)`. -/
noncomputable def constBasis : Module.Basis ι K K' :=
  Module.Basis.mk (linearIndependent_constVec m T e) (span_constVec m T e)

/-- The basis vectors of `K'` over `K` are the `e_i`. -/
theorem constBasis_apply (i : ι) :
    constBasis m T e i = algebraMap k' K' (e i) := by
  rw [constBasis, Module.Basis.mk_apply]
  rfl

/-- The coordinates of `σ(x)` in the basis `e` are the images under `σ` of the coordinates of `x`.
-/
theorem constBasis_repr_cycAut (x : K') (i : ι) :
    (constBasis m T e).repr (cycAut k' m T x) i = cycAut k m T ((constBasis m T e).repr x i) := by
  have h : cycAut k' m T x =
      ∑ j, cycAut k m T ((constBasis m T e).repr x j) • constBasis m T e j := by
    conv_lhs => rw [← (constBasis m T e).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra,
      ← constExt_cycAut, constBasis_apply, AlgEquiv.commutes]
  rw [h, Module.Basis.repr_sum_self]

/-- `σ(v) = v` if and only if every coordinate of `v` in the basis `e` is fixed; hence
`(K')^σ = k'F`. -/
theorem mem_cycFixed_iff_repr (x : K') :
    x ∈ CycFixed k' m T ↔ ∀ i, (constBasis m T e).repr x i ∈ CycFixed k m T := by
  rw [mem_cycFixed_iff]
  constructor
  · intro h i
    rw [mem_cycFixed_iff, ← constBasis_repr_cycAut, h]
  · intro h
    apply (constBasis m T e).repr.injective
    ext i
    rw [constBasis_repr_cycAut, (mem_cycFixed_iff k m T _).mp (h i)]

end Counting.CyclicText
