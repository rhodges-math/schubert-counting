module

public import SchubertCounting.Paper.CountingCyclicTextAlgebra
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! # Central indeterminates over `K`

For Lemma 5.28, `K(T) = k(a₁, …, a_h, b, T)` is `CycField k m T`, and `K` is `CycField k m Empty`.

* `inclK`: the inclusion `K → K(T)`, which commutes with `σ` (`inclK_cycAut`).
* `splitT`, `joinT`: `k[b, a, T] ≅ k[b, a][T]`.
* `evalK_injective`: the indeterminates `T` are algebraically independent over `K`.
* `exists_fixedPoly_of_rename`: a `σ`-invariant polynomial in `k[b, a, T]` is a polynomial in
  `T` with coefficients in `F`.
-/

@[expose] public section

namespace Counting.CyclicText

open MvPolynomial

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K₀" => CycField k m Empty
local notation "F₀" => CycFixed k m Empty
local notation "KT" => CycField k m T
local notation "R₀" => MvPolynomial (CycVar m Empty) k
local notation "RT" => MvPolynomial (CycVar m T) k

/-- The indeterminates `b, a_i` of `K` among those of `K(T)`. -/
def embVar : CycVar m Empty → CycVar m T := Option.map (Sum.map id Empty.elim)

/-- The inclusion of the indeterminates `b, a_i` among those of `K(T)` is injective. -/
theorem embVar_injective : Function.Injective (embVar m T) :=
  Option.map_injective (Sum.map_injective.mpr ⟨Function.injective_id, fun a => a.elim⟩)

/-- `k[b, a, T] → k[b, a][T]`. -/
noncomputable def splitT : RT →ₐ[k] MvPolynomial T R₀ :=
  aeval fun v => Option.elim v (C (X none)) (Sum.elim (fun i => C (X (some (Sum.inl i)))) X)

/-- `k[b, a][T] → k[b, a, T]`. -/
noncomputable def joinT : MvPolynomial T R₀ →+* RT :=
  eval₂Hom (rename (embVar m T)).toRingHom fun t => X (some (Sum.inr t))

/-- `k[b, a, T] → k[b, a][T] → k[b, a, T]` is the identity. -/
theorem joinT_splitT (p : RT) : joinT k m T (splitT k m T p) = p := by
  have h : (joinT k m T).comp (splitT k m T).toRingHom = RingHom.id RT := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [joinT, splitT, MvPolynomial.algebraMap_apply]
    · rintro (_ | i | t) <;> simp [joinT, splitT, embVar]
  exact RingHom.congr_fun h p

/-- `k[b, a][T] → k[b, a, T] → k[b, a][T]` is the identity. -/
theorem splitT_joinT (P : MvPolynomial T R₀) : splitT k m T (joinT k m T P) = P := by
  have hC : ((splitT k m T).toRingHom.comp (rename (embVar m T)).toRingHom) =
      (C : R₀ →+* MvPolynomial T R₀) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [splitT, MvPolynomial.algebraMap_apply]
    · rintro (_ | i | e)
      · simp [splitT, embVar]
      · simp [splitT, embVar]
      · exact e.elim
  have h : (splitT k m T).toRingHom.comp (joinT k m T) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have := RingHom.congr_fun hC c
      simpa [joinT] using this
    · intro t
      simp [joinT, splitT]
  exact RingHom.congr_fun h P

/-- `k[b, a][T] → k[b, a, T]` is injective. -/
theorem joinT_injective : Function.Injective (joinT k m T) :=
  Function.LeftInverse.injective (splitT_joinT k m T)

/-- `σ` acts on the coefficients of `k[b, a][T]`. -/
theorem splitT_rename (p : RT) : splitT k m T (rename (cycVarPerm m T) p) =
    map (rename (R := k) (cycVarPerm m Empty)).toRingHom (splitT k m T p) := by
  have h : (splitT k m T).comp (rename (cycVarPerm m T)) =
      (mapAlgHom (rename (cycVarPerm m Empty))).comp (splitT k m T) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i | t) <;>
      simp [splitT, cycVarPerm, Equiv.optionCongr_apply, Equiv.sumCongr_apply]
  exact AlgHom.congr_fun h p

/-- The inclusion `K → K(T)`. -/
noncomputable def inclK : K₀ →+* KT :=
  IsFractionRing.lift (g := (algebraMap RT KT).comp (rename (embVar m T)).toRingHom)
    ((IsFractionRing.injective RT KT).comp (rename_injective _ (embVar_injective m T)))

/-- On polynomials, `K → K(T)` is the renaming of the indeterminates. -/
theorem inclK_algebraMap (p : R₀) :
    inclK k m T (algebraMap R₀ K₀ p) = algebraMap RT KT (rename (embVar m T) p) :=
  IsFractionRing.lift_algebraMap _ _

/-- `K → K(T)` sends `a_i` to `a_i`. -/
theorem inclK_aVar (i : Fin (m + 1)) : inclK k m T (aVar k m Empty i) = aVar k m T i := by
  rw [aVar, inclK_algebraMap, rename_X]
  rfl

/-- `K → K(T)` sends `b` to `b`. -/
theorem inclK_bVar : inclK k m T (bVar k m Empty) = bVar k m T := by
  rw [bVar, inclK_algebraMap, rename_X]
  rfl

/-- `K → K(T)` commutes with `σ`. -/
theorem inclK_cycAut (x : K₀) :
    inclK k m T (cycAut k m Empty x) = cycAut k m T (inclK k m T x) := by
  have h : (inclK k m T).comp (cycAut k m Empty).toAlgHom.toRingHom =
      (cycAut k m T).toAlgHom.toRingHom.comp (inclK k m T) := by
    refine IsFractionRing.ringHom_ext (A := R₀) fun p => ?_
    change inclK k m T (rationalVarPerm k _ (cycVarPerm m Empty) (algebraMap R₀ K₀ p)) =
      rationalVarPerm k _ (cycVarPerm m T) (inclK k m T (algebraMap R₀ K₀ p))
    rw [rationalVarPerm_poly, inclK_algebraMap, inclK_algebraMap, rationalVarPerm_poly,
      rename_rename, rename_rename]
    rw [show embVar m T ∘ ⇑(cycVarPerm m Empty) = ⇑(cycVarPerm m T) ∘ embVar m T from
      funext fun v => by rcases v with _ | (i | e) <;> rfl]
  exact RingHom.congr_fun h x

/-- `K → K(T)` carries `F` into `F(T) = K(T)^σ`. -/
theorem inclK_mem_fixed (c : F₀) : inclK k m T (c : K₀) ∈ CycFixed k m T := by
  rw [mem_cycFixed_iff, ← inclK_cycAut, cycAut_fixed]

/-- The inclusion `F → F(T)` of fixed fields. -/
noncomputable def inclF : F₀ →+* CycFixed k m T :=
  ((inclK k m T).comp (CycFixed k m Empty).subtype).codRestrict _ (inclK_mem_fixed k m T)

/-- The inclusion `F → F(T)` is the restriction of `K → K(T)`. -/
theorem inclF_coe (c : F₀) : (inclF k m T c : KT) = inclK k m T c := rfl

/-- Evaluation `K[T] → K(T)`. -/
noncomputable def evalK : MvPolynomial T K₀ →+* KT := eval₂Hom (inclK k m T) (tVar k m T)

/-- Evaluating at `T` a polynomial with coefficients in `k[b, a]` gives its image in `k[b, a, T]`.
-/
theorem evalK_map_algebraMap (P : MvPolynomial T R₀) :
    evalK k m T (map (algebraMap R₀ K₀) P) = algebraMap RT KT (joinT k m T P) := by
  have h : (evalK k m T).comp (map (algebraMap R₀ K₀)) = (algebraMap RT KT).comp (joinT k m T) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalK, joinT, inclK_algebraMap]
    · intro t
      simp [evalK, joinT, tVar]
  exact RingHom.congr_fun h P

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The indeterminates `T` are algebraically independent over `K`. -/
theorem evalK_injective : Function.Injective (evalK k m T) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨⟨Q, d⟩, hQ⟩ := IsLocalization.surj ((nonZeroDivisors R₀).map (C (σ := T))) P
  obtain ⟨d₀, hd₀, hd⟩ := Submonoid.mem_map.mp d.2
  have h1 : evalK k m T (algebraMap _ (MvPolynomial T K₀) Q) = 0 := by
    rw [← hQ, map_mul, hP, zero_mul]
  rw [MvPolynomial.algebraMap_def, evalK_map_algebraMap,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
  have hQ0 : Q = 0 := joinT_injective k m T (h1.trans (map_zero _).symm)
  rw [hQ0, map_zero, MvPolynomial.algebraMap_def, ← hd, map_C] at hQ
  have hne : (C (algebraMap R₀ K₀ d₀) : MvPolynomial T K₀) ≠ 0 := by
    rw [Ne, C_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact nonZeroDivisors.ne_zero hd₀
  exact (mul_eq_zero.mp hQ).resolve_right hne

/-- A `σ`-invariant polynomial in `k[b, a, T]` is a polynomial in `T` with coefficients in `F`. -/
theorem exists_fixedPoly_of_rename {r : RT} (hr : rename (cycVarPerm m T) r = r) :
    ∃ P : MvPolynomial T F₀,
      evalK k m T (map (CycFixed k m Empty).subtype P) = algebraMap RT KT r := by
  set S := splitT k m T r
  have hS : map (rename (R := k) (cycVarPerm m Empty)).toRingHom S = S := by
    rw [← splitT_rename, hr]
  have hc (α : T →₀ ℕ) : algebraMap R₀ K₀ (S.coeff α) ∈ CycFixed k m Empty := by
    rw [mem_cycFixed_iff]
    change rationalVarPerm k _ (cycVarPerm m Empty) _ = _
    rw [rationalVarPerm_poly]
    congr 1
    have := congrArg (fun P : MvPolynomial T R₀ => P.coeff α) hS
    simpa [coeff_map] using this
  refine ⟨∑ α ∈ S.support, monomial α ⟨_, hc α⟩, ?_⟩
  have hmap : map (CycFixed k m Empty).subtype (∑ α ∈ S.support, monomial α ⟨_, hc α⟩) =
      map (algebraMap R₀ K₀) S := by
    conv_rhs => rw [S.as_sum]
    simp only [map_sum, map_monomial]
    rfl
  rw [hmap, evalK_map_algebraMap, joinT_splitT]

end Counting.CyclicText
