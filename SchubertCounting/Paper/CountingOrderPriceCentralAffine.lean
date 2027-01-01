module

public import SchubertCounting.Paper.CountingOrderPriceCentralLaur
public import SchubertCounting.Paper.CountingCentralMultivarGroundConsts
public import SchubertCounting.Paper.CountingOrderPriceRescale

/-! # Agreement of central affine pencils with signed Laurent queries -/

@[expose] public section

namespace Counting.OrderPrice

open CentralMultivar GaussSeries Incidence Matrix SkewFields

noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {g r : ℕ}

local notation "J" => (Fin g ⊕ Fin r)
local notation "D" => TwoGroupField k (Fin g) (Fin r)
local notation "E" => (ι →₀ ℕ)
local notation "K" => (Frac D ι)
local notation "B" => (Frac k ι)
local notation "G" => TwoGroupField B (Fin g) (Fin r)

/-- The two-group field over `k` is a division ring. -/
local instance twoGroupFieldDivisionRing : DivisionRing D :=
  Subfield.toDivisionRing (TwoGroupField k (Fin g) (Fin r))
/-- The two-group field over the rational function field `B` is a division ring. -/
local instance fracTwoGroupFieldDivisionRing : DivisionRing G :=
  Subfield.toDivisionRing (TwoGroupField B (Fin g) (Fin r))

private theorem weightedCentral_map_monomial_const {D₀ F : Type*}
    [DivisionRing D₀] [DivisionRing F] (ψ : Frac D₀ ι →+* F) (w : E →+ ℤ) (e : E) (x : D₀) :
    mapL ψ (weightedCentralFraction w
      ((independentMonomial e : Frac D₀ ι) * constantFraction x)) =
      piPow (w e) * MNSeries.C (ψ (independentMonomial e) * ψ (constantFraction x)) := by
  simp only [map_mul, weightedCentralFraction_monomial, weightedCentralFraction_constant,
    mapL_piPow, mapL_C, mul_assoc, MNSeries.C.map_mul]

private theorem weightedCentral_map_constant {D₀ F : Type*}
    [DivisionRing D₀] [DivisionRing F] (ψ : Frac D₀ ι →+* F)
    (w : E →+ ℤ) (x : D₀) :
    mapL ψ (weightedCentralFraction w (constantFraction x)) =
      MNSeries.C (ψ (constantFraction x)) := by
  rw [weightedCentralFraction_constant, mapL_C]

/-- The affine letter multiplied by its central monomial before assigning any cost. -/
def centralAffineLetter (e : E) (j : J) : K :=
  independentMonomial e * constantFraction (TwoGroupField.letter j)

/-- The affine pencil at central variables over the two-group division ring. -/
def centralAffinePencil {s t : Type*} (C : Option J → Matrix s t k) (mon : J → E) :
    Matrix s t K :=
  evalOverRing (constantFraction.comp TwoGroupField.const) C
      (fun j => centralAffineLetter (mon j) j)

private theorem groundFraction_monomial (e : E) :
    (groundFraction : K →+* G) (independentMonomial e) =
      TwoGroupField.const (groundMonomial e : B) := by
  rw [independentMonomial, groundFraction_ofPoly, groundPolynomial_single, map_one, mul_one]

private theorem groundFraction_constant (x : k) :
    (groundFraction : K →+* G) (constantFraction (TwoGroupField.const x)) =
      TwoGroupField.const (groundConst x : B) := by
  change (groundFraction : K →+* G) (coeffFrac (TwoGroupField.const x)) = _
  rw [groundFraction_coeffFrac, groundExtension, TwoGroupField.extend_const]

private theorem groundFraction_originalLetter (j : J) :
    (groundFraction : K →+* G) (constantFraction (TwoGroupField.letter j)) =
      TwoGroupField.letter j := by
  change (groundFraction : K →+* G) (coeffFrac (TwoGroupField.letter j)) = _
  rw [groundFraction_coeffFrac, groundExtension, TwoGroupField.extend_letter]

private def groundMonomialUnit (e : E) : Bˣ :=
  Units.mk0 (groundMonomial e) (by
    apply (map_ne_zero_iff ofPoly ofPoly_injective).2
    intro h
    exact one_ne_zero (by
      have h' := congrArg (fun p : Polys k ι => p.coeff e) h
      rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h'))

private theorem affine_map {k₀ R S t : Type*} [Ring k₀] [Ring R] [Ring S]
    (φ : k₀ →+* R) (f : R →+* S) (C : Option J → Matrix t t k₀) (v : J → R) :
    (evalOverRing φ C v).map f = evalOverRing (f.comp φ) C (f ∘ v) := by
  refine Matrix.ext fun i j => ?_
  simp only [evalOverRing, Matrix.map_apply, RingHom.comp_apply, Function.comp_apply,
    map_add, map_sum, map_mul]

private theorem affine_map_two {k₀ R S T t : Type*}
    [Ring k₀] [Ring R] [Ring S] [Ring T] [Fintype t] [DecidableEq t]
    (φ : k₀ →+* R) (f : R →+* S) (g : S →+* T) (C : Option J → Matrix t t k₀) (v : J → R) :
    (f.mapMatrix (evalOverRing φ C v)).map g =
      evalOverRing ((g.comp f).comp φ) C ((g.comp f) ∘ v) :=
  affine_map φ (g.comp f) C v

private theorem costedPencil_coeff_unmap {k₀ E₀ F t : Type*} [DivisionRing k₀] [DivisionRing E₀]
    [DivisionRing F] (φ : k₀ →+* E₀) (ψ : E₀ →+* F) (C : Option J → Matrix t t k₀)
    (cost : J → ℤ) (v : J → F) :
    costedPencil ψ (fun l => (C l).map φ) cost v =
      evalOverRing ((MNSeries.C.comp ψ).comp φ) C (fun j => piPow (cost j) * MNSeries.C (v j)) := by
  refine Matrix.ext fun i j => ?_
  rfl

/-- The ground-field realization of a weighted central affine matrix is the ordinary
Laurent pencil with one independent unit at each letter. -/
theorem weightedCentralAffine_map {s : Type*} [Fintype s] [DecidableEq s]
    (C : Option J → Matrix s s k) (mon : J → E) (w : E →+ ℤ) :
    ((weightedCentralFraction w).mapMatrix (centralAffinePencil C mon)).map
        (mapL (groundFraction : K →+* G)) =
      costedPencil TwoGroupField.const (fun j => (C j).map groundConst) (w ∘ mon)
        (fun j =>
            (TwoGroupField.const (groundMonomial (mon j) : B) * TwoGroupField.letter j : G)) := by
  let ψ : K →+* G := groundFraction
  let h : K →+* Laur K := weightedCentralFraction w
  let h₀ : Laur K →+* Laur G := mapL ψ
  let f : K →+* Laur G := h₀.comp h
  let c₀ := (constantFraction : D →+* K).comp (TwoGroupField.const : k →+* D)
  let c₁ : k →+* Laur G :=
    (MNSeries.C.comp (TwoGroupField.const : B →+* G)).comp groundConst
  let u (j : J) : K := centralAffineLetter (mon j) j
  let v (j : J) : G := TwoGroupField.const (groundMonomial (mon j) : B) * TwoGroupField.letter j
  have hc : f.comp c₀ = c₁ := by
    apply RingHom.ext
    intro x
    change mapL ψ (weightedCentralFraction w (constantFraction (TwoGroupField.const x : D))) =
      MNSeries.C (TwoGroupField.const (groundConst x : B) : G)
    exact (weightedCentral_map_constant ψ w (TwoGroupField.const x : D)).trans
      (congrArg (fun a : G => (MNSeries.C : G →+* Laur G) a)
        (groundFraction_constant (k := k) (ι := ι) (g := g) (r := r) x))
  have hM (e : E) : ψ (independentMonomial e : K) =
      (TwoGroupField.const (groundMonomial e : B) : G) :=
    groundFraction_monomial (k := k) (g := g) (r := r) (ι := ι) e
  have hA (j : J) : ψ (constantFraction (TwoGroupField.letter j : D)) =
      (TwoGroupField.letter j : G) :=
    groundFraction_originalLetter (k := k) (g := g) (r := r) (ι := ι) j
  have hv : f ∘ u = fun j => piPow ((w ∘ mon) j) * MNSeries.C (v j) := by
    funext j
    calc
      _ = piPow (w (mon j)) * MNSeries.C
          (ψ (independentMonomial (mon j)) * ψ (constantFraction (TwoGroupField.letter j : D))) :=
        weightedCentral_map_monomial_const ψ w (mon j) (TwoGroupField.letter j : D)
      _ = _ := by simp only [hM, hA, v, Function.comp_apply]
  have hEval := @affine_map_two g r k K (Laur K) (Laur G) s _ _ _ _ _ _ c₀ h h₀ C u
  have hChange := congrArg₂ (fun (φ : k →+* Laur G) (q : J → Laur G) => evalOverRing φ C q) hc hv
  exact hEval.trans (hChange.trans (costedPencil_coeff_unmap (groundConst (k := k) (ι := ι))
    (TwoGroupField.const : B →+* G) C (w ∘ mon) v).symm)

/-- Weighted specialization of a central affine pencil has the signed determinant order
of the corresponding one-parameter query, even when monomial costs tie. -/
theorem detOrder_weightedCentralAffine {s : Type*} [Fintype s] [DecidableEq s]
    (C : Option J → Matrix s s k) (mon : J → E) (w : E →+ ℤ) :
    detOrder ((weightedCentralFraction w).mapMatrix (centralAffinePencil C mon)) =
      detOrder (twoGroupCostedPencil C (w ∘ mon)) := by
  let u : Fin g → Bˣ := fun j => groundMonomialUnit (mon (.inl j))
  let v : Fin r → Bˣ := fun j => groundMonomialUnit (mon (.inr j))
  have hu (j : J) : ((Sum.elim u v j : Bˣ) : B) = groundMonomial (mon j) := by
    cases j <;> rfl
  have he := weightedCentralAffine_map C mon w
  have hMap := detOrder_mapL (groundFraction : K →+* G)
    ((weightedCentralFraction w).mapMatrix (centralAffinePencil C mon))
  have hOrder := @detOrder_twoGroupCosted_extend_rescale k B (Fin g) (Fin r) s
    _ _ _ _ _ _ _ _ _ _ (groundConst (k := k) (ι := ι)) C (w ∘ mon) u v
  simp only [hu] at hOrder
  exact hMap.symm.trans ((congrArg (fun A : Matrix s s (Laur G) => detOrder A) he).trans hOrder)

end

end Counting.OrderPrice
