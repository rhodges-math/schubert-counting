module

public import SchubertCounting.Paper.CountingSkewInverse
public import SchubertCounting.Paper.CountingSkewProduct
public import SchubertCounting.SkewFields.SystemsSquare

/-!
# Arithmetic on full canonical forms

The elimination for linear systems stores each entry, a series of `k((F))` at costs `a`, by its
full canonical form (`SkewFields.CanonData`). `IsCanonOf a D x` says that `D` is the full canonical
representation of `x` for the order `≺`. The operations, with their correctness:

* `canonSub` (differences), `canonMul`, `canonInv` (inverses), `canonIsZero` (the zero test by
  the first term);
* `affCanon c₀ c`: the canonical form of an entry `c₀ + ∑_ℓ c_ℓ [ℓ]` affine in the signed letters,
  computed from a representation of dimension `2`;
* `IsCanonOf.dim_le`: the dimension of the canonical form is at most the Hankel rank; with
  `hankelRank_mul_canon` and the Hankel rank of an inverse this bounds all sizes in the elimination.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι]

/-- `D` is the full canonical representation of the series `x` at costs `a`. -/
def IsCanonOf (a : ι → ℤ) (D : CanonData (ι × Bool) k) (x : SeriesField k ι a) : Prop :=
  IsFullCanon ((CentralCoeffs.free k a).wordCoeff x) (wordPrec a) D.words D.rep.start
    D.rep.trans D.rep.term

/-- The difference in canonical form. -/
noncomputable def canonSub (a : ι → ℤ) (D₁ D₂ : CanonData (ι × Bool) k) :
    CanonData (ι × Bool) k :=
  canonForm (alphabet ι) (wordPrec a) (sumStart D₁.rep.start D₂.rep.start)
    (sumTrans D₁.rep.trans D₂.rep.trans) (sumTerm D₁.rep.term (-D₂.rep.term))

/-- The product in canonical form. -/
noncomputable def canonMul (a : ι → ℤ) (D₁ D₂ : CanonData (ι × Bool) k) :
    CanonData (ι × Bool) k :=
  LinRep.prodCanon (wordPrec a) D₁.rep D₂.rep

/-- The inverse in canonical form; a zero series is returned unchanged. -/
noncomputable def canonInv (a : ι → ℤ) (D : CanonData (ι × Bool) k) : CanonData (ι × Bool) k :=
  match firstTerm D.rep.term with
  | some j => LinRep.invCanon (wordPrec a) D.rep (D.words j) (D.rep.term j)
  | none => D

/-- The zero test: no nonzero terminal entry. -/
def canonIsZero (D : CanonData (ι × Bool) k) : Bool := (firstTerm D.rep.term).isNone

variable {a : ι → ℤ} {D D₁ D₂ : CanonData (ι × Bool) k} {x x₁ x₂ : SeriesField k ι a}

omit [DecidableEq k] [Fintype ι] in
/-- A full canonical form evaluates to the word coefficients. -/
theorem IsCanonOf.eval (h : IsCanonOf a D x) :
    (CentralCoeffs.free k a).wordCoeff x = D.rep.eval :=
  LinRep.eval_of_isFullCanon _ h

/-- The difference of canonical forms is the canonical form of the difference. -/
theorem isCanonOf_sub (h₁ : IsCanonOf a D₁ x₁) (h₂ : IsCanonOf a D₂ x₂) :
    IsCanonOf a (canonSub a D₁ D₂) (x₁ - x₂) :=
  full_sub a h₁.eval h₂.eval

/-- The product of canonical forms is the canonical form of the product. -/
theorem isCanonOf_mul (h₁ : IsCanonOf a D₁ x₁) (h₂ : IsCanonOf a D₂ x₂) :
    IsCanonOf a (canonMul a D₁ D₂) (x₁ * x₂) :=
  (product a h₁ h₂).1

/-- The Hankel rank bound for products. -/
theorem hankelRank_mul_canon (h₁ : IsCanonOf a D₁ x₁) (h₂ : IsCanonOf a D₂ x₂) :
    hankelRank ((CentralCoeffs.free k a).wordCoeff (x₁ * x₂)) ≤
      (1 + Fintype.card (ι × Bool)) * (D₁.dim + D₂.dim) :=
  (product a h₁ h₂).2

/-- The zero test: a canonical form has no terminal entry exactly for zero. -/
theorem canonIsZero_iff (h : IsCanonOf a D x) : canonIsZero D = true ↔ x = 0 := by
  unfold canonIsZero
  cases hj : firstTerm D.rep.term with
  | none => exact ⟨fun _ => full_firstTerm_none a x h hj, fun _ => rfl⟩
  | some j =>
    refine ⟨fun h' => absurd h' (by simp), fun hx => ?_⟩
    obtain ⟨h₁, h₂, -⟩ := full_firstTerm a x h hj
    rw [hx, MNSeries.coeff_zero] at h₁
    exact absurd h₁.symm h₂

/-- The inverse of a nonzero canonical form is the canonical form of the inverse. -/
theorem isCanonOf_inv (h : IsCanonOf a D x) (hx : x ≠ 0) : IsCanonOf a (canonInv a D) x⁻¹ := by
  unfold canonInv
  cases hj : firstTerm D.rep.term with
  | none => exact absurd (full_firstTerm_none a x h hj) hx
  | some j => exact seriesInverse a h hj

omit [DecidableEq k] [Fintype ι] in
/-- The dimension of a full canonical representation is at most the Hankel rank. -/
theorem IsCanonOf.dim_le (h : IsCanonOf a D x) :
    (D.dim : Cardinal) ≤ hankelRank ((CentralCoeffs.free k a).wordCoeff x) := by
  set F := (CentralCoeffs.free k a).wordCoeff x
  have hli : LinearIndependent k (fun i => (⟨wordDeriv F (D.words i),
      wordDeriv_mem_derivSpan F _⟩ : derivSpan F)) :=
    LinearIndependent.of_comp (derivSpan F).subtype h.linearIndependent
  have := hli.cardinal_lift_le_rank
  simpa [hankelRank] using this

omit [DecidableEq k] [Fintype ι] in
/-- A bound on the Hankel rank bounds the dimension of the canonical form. -/
theorem IsCanonOf.dim_le_of (h : IsCanonOf a D x) {N : ℕ}
    (hN : hankelRank ((CentralCoeffs.free k a).wordCoeff x) ≤ N) : D.dim ≤ N := by
  exact_mod_cast h.dim_le.trans hN

/-! ### Entries affine in the signed letters -/

/-- The series `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
noncomputable def affSeries (a : ι → ℤ) (c₀ : k) (c : ι × Bool → k) : SeriesField k ι a :=
  algebraMap k _ c₀ + ∑ ℓ, algebraMap k _ (c ℓ) * MNSeries.of ((costProj a).letter ℓ)

/-- A representation of dimension `2` of `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
def affRep (c₀ : k) (c : ι × Bool → k) : LinRep k (ι × Bool) (Fin 2) :=
  ⟨![1, 0], fun ℓ => !![0, c ℓ; 0, 0], ![c₀, 1]⟩

omit [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- The word coefficients of the representation of `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
theorem affRep_eval (c₀ : k) (c : ι × Bool → k) (w : List (ι × Bool)) :
    (affRep c₀ c).eval w = match w with
      | [] => c₀
      | [ℓ] => c ℓ
      | _ :: _ :: _ => 0 := by
  rcases w with _ | ⟨ℓ, _ | ⟨ℓ', w⟩⟩
  · simp [LinRep.eval, affRep]
  · simp [LinRep.eval, LinRep.mat_cons, affRep, mulVec, dotProduct, Fin.sum_univ_two]
  · have : (affRep c₀ c).trans ℓ * (affRep c₀ c).trans ℓ' = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [affRep, Matrix.mul_apply, Fin.sum_univ_two]
    simp [LinRep.eval, LinRep.mat_cons, ← mul_assoc, this]

omit [DecidableEq k] in
/-- The word coefficients of `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
theorem wordCoeff_affSeries (c₀ : k) (c : ι × Bool → k) :
    (CentralCoeffs.free k a).wordCoeff (affSeries a c₀ c) = (affRep c₀ c).eval := by
  have h0 : (algebraMap k (SeriesField k ι a) c₀) = MNSeries.C c₀ * MNSeries.of (wordElt a []) := by
    rw [(wordElt_eq_one (a := a) (by simp [FreeGroup.IsReduced])).2 rfl, map_one, mul_one]
    rfl
  funext w
  rw [affSeries, CentralCoeffs.wordCoeff_add, CentralCoeffs.wordCoeff_sum, h0,
    wordCoeff_monomial (by simp [FreeGroup.IsReduced]), LinRep.eval_pathRep]
  have h1 : ∀ ℓ, (CentralCoeffs.free k a).wordCoeff (algebraMap k _ (c ℓ) *
      MNSeries.of ((costProj a).letter ℓ)) w = if w = [ℓ] then c ℓ else 0 := fun ℓ => by
    rw [show (algebraMap k (SeriesField k ι a) (c ℓ)) * MNSeries.of ((costProj a).letter ℓ) =
      MNSeries.C (c ℓ) * MNSeries.of (wordElt a [ℓ]) from rfl,
      wordCoeff_monomial (by simp [FreeGroup.IsReduced]), LinRep.eval_pathRep]
  simp only [h1, affRep_eval]
  rcases w with _ | ⟨ℓ, _ | ⟨ℓ', w⟩⟩ <;> simp

/-- The canonical form of `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
noncomputable def affCanon (a : ι → ℤ) (c₀ : k) (c : ι × Bool → k) : CanonData (ι × Bool) k :=
  canonForm (alphabet ι) (wordPrec a) (affRep c₀ c).start (affRep c₀ c).trans (affRep c₀ c).term

/-- The canonical form of `c₀ + ∑_ℓ c_ℓ [ℓ]`. -/
theorem isCanonOf_aff (c₀ : k) (c : ι × Bool → k) :
    IsCanonOf a (affCanon a c₀ c) (affSeries a c₀ c) := by
  have e := wordCoeff_affSeries (a := a) c₀ c
  unfold IsCanonOf affCanon
  rw [e]
  exact canonForm_isFullCanon_eval mem_alphabet (hR_wordPrec a) _
    (e ▸ wellFounded_wordCoeff a _ _ e)

/-- The canonical form of `c₀ + ∑_ℓ c_ℓ [ℓ]` has dimension at most `2`. -/
theorem affCanon_dim_le (c₀ : k) (c : ι × Bool → k) : (affCanon a c₀ c).dim ≤ 2 :=
  (isCanonOf_aff c₀ c).dim_le_of (by
    rw [wordCoeff_affSeries]
    simpa using LinRep.hankelRank_eval_le (affRep c₀ c))

end Counting
