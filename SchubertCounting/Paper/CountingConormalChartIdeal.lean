module

public import SchubertCounting.Paper.CountingConormalPivotBound
public import SchubertCounting.FlagVarieties.Charts.BigCellPoints

/-! # The conormal locus in pivot coordinates -/

@[expose] public section

namespace Counting

open FlagVarieties
open scoped Matrix

noncomputable section

universe u v

/-- The base coordinates of a pivot frame and the entries of its frame covector. -/
abbrev ConormalChartIndex (ι : Type u) (n : ℕ) :=
  (ι × FlagChartIndex n) ⊕ (ι × Fin n × Fin n)

variable {ι : Type u} {n : ℕ}

local notation "Idx" => ConormalChartIndex ι n
local notation "Mat" => Matrix (Fin n) (Fin n)

variable {R : Type v} [CommRing R]

/-- Restore the diagonal and upper entries of the unipotent frame of a pivot chart. -/
def conormalChartUnipotent (x : Idx → R) (a : ι) : Mat R :=
  Matrix.of fun i j => if h : j < i then x (.inl (a, ⟨(i, j), h⟩)) else if i = j then 1 else 0

/-- The unipotent frame of a pivot chart is lower unitriangular. -/
theorem conormalChartUnipotent_lower (x : Idx → R) (a : ι) :
    IsLowerUnitriangular (conormalChartUnipotent x a) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have h : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [conormalChartUnipotent, not_lt_of_gt h, h.ne]
  · simp [conormalChartUnipotent]

/-- The canonical representative of the given pivot chart. -/
def conormalChartFrame (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) : Mat R :=
  ((w a).symm.toPEquiv.toMatrix : Mat R) * conormalChartUnipotent x a

/-- Row `w_a(i)` of the frame of a pivot chart is row `i` of its unipotent frame. -/
theorem conormalChartFrame_apply (w : ι → Equiv.Perm (Fin n)) (x : Idx → R)
    (a : ι) (i j : Fin n) :
    conormalChartFrame w x a (w a i) j = conormalChartUnipotent x a i j := by
  simp [conormalChartFrame, PEquiv.toMatrix_toPEquiv_mul]

/-- The frame of a pivot chart is invertible. -/
theorem conormalChartFrame_isUnit (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) :
    IsUnit (conormalChartFrame w x a) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_perm_mul (w a) (conormalChartUnipotent_lower x a))

/-- The frame covector represents the endomorphism formed by multiplying the frame
by the transpose of these entries. -/
def conormalChartCovector (x : Idx → R) (a : ι) : Mat R :=
  fun i j => x (.inr (a, i, j))

private theorem conormalChartFrame_map {S : Type*} [CommRing S] (f : R →+* S)
    (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) :
    (conormalChartFrame w x a).map f = conormalChartFrame w (f ∘ x) a := by
  ext i j
  obtain ⟨r, rfl⟩ := (w a).surjective i
  rw [Matrix.map_apply, conormalChartFrame_apply, conormalChartFrame_apply]
  simp only [conormalChartUnipotent, Matrix.of_apply]
  split_ifs <;> simp

/-- Matrix entries of the flag, balance and common nilpotence equations. -/
inductive ConormalChartEquation (ι : Type u) (n : ℕ)
  | lowering (a : ι) (i j : Fin n) (h : j ≤ i)
  | balanced (i j : Fin n)
  | product (w : List ι) (h : w.length = n) (i j : Fin n)

variable [Fintype ι]

/-- Evaluate one defining equation on frame and covector matrices. -/
def ConormalChartEquation.eval (G ξ : ι → Mat R) : ConormalChartEquation ι n → R
  | .lowering a i j _ => ((ξ a)ᵀ * G a) i j
  | .balanced i j => (∑ a, G a * (ξ a)ᵀ) i j
  | .product w _ i j => (w.map fun a => G a * (ξ a)ᵀ).prod i j

private theorem conormalChartEquation_eval_map {S : Type*} [CommRing S] (f : R →+* S)
    (G ξ : ι → Mat R) (e : ConormalChartEquation ι n) :
    f (e.eval G ξ) = e.eval (fun a => (G a).map f) (fun a => (ξ a).map f) := by
  let m : Mat R →+* Mat S := f.mapMatrix
  have h (a : ι) : m (G a * (ξ a)ᵀ) = (G a).map f * ((ξ a).map f)ᵀ := map_mul m _ _
  cases e with
  | lowering a i j hji =>
    exact congrArg (fun M : Mat S => M i j) (map_mul m (ξ a)ᵀ (G a))
  | balanced i j =>
    change m (∑ a, G a * (ξ a)ᵀ) i j = _
    simp only [ConormalChartEquation.eval, map_sum, h]
  | product w hlen i j =>
    change m (w.map fun a => G a * (ξ a)ᵀ).prod i j = _
    simp only [ConormalChartEquation.eval, map_list_prod, List.map_map, Function.comp_def, h]

/-- The chart equations vanish exactly when the frames and covectors satisfy the conormal
conditions. -/
theorem conormalChartEquation_zero_iff (G ξ : ι → Mat R) :
    (∀ e : ConormalChartEquation ι n, e.eval G ξ = 0) ↔ FrameConormal G ξ := by
  constructor
  · intro h
    exact ⟨fun a i j hij => h (.lowering a i j hij),
      Matrix.ext fun i j => h (.balanced i j),
      fun w hlen => Matrix.ext fun i j => h (.product w hlen i j)⟩
  · rintro h e
    cases e with
    | lowering a i j hji => exact h.lowering a i j hji
    | balanced i j => exact congrArg (fun M : Mat R => M i j) h.balanced
    | product w hlen i j => exact congrArg (fun M : Mat R => M i j) (h.products w hlen)

/-- The closed conormal locus on a product of pivot charts. -/
def conormalChartIdeal (k : Type*) [CommRing k] (w : ι → Equiv.Perm (Fin n)) :
    Ideal (MvPolynomial Idx k) :=
  Ideal.span (Set.range fun e : ConormalChartEquation ι n =>
    e.eval (conormalChartFrame w MvPolynomial.X) (conormalChartCovector MvPolynomial.X))

/-- The chart ideal represents exactly the conormal equations in every coefficient ring. -/
theorem conormalChartIdeal_le_ker_iff {k : Type*} [CommRing k]
    (w : ι → Equiv.Perm (Fin n)) (f : MvPolynomial Idx k →+* R) :
    conormalChartIdeal k w ≤ RingHom.ker f ↔
      FrameConormal (conormalChartFrame w (f ∘ MvPolynomial.X))
        (conormalChartCovector (f ∘ MvPolynomial.X)) := by
  let x := f ∘ MvPolynomial.X
  have hG : (fun a => (conormalChartFrame w MvPolynomial.X a).map f) =
      conormalChartFrame w x := funext (conormalChartFrame_map f w MvPolynomial.X)
  have hξ : (fun a => (conormalChartCovector MvPolynomial.X a).map f) =
      conormalChartCovector x := rfl
  have he (e : ConormalChartEquation ι n) :
      f (e.eval (conormalChartFrame w MvPolynomial.X) (conormalChartCovector MvPolynomial.X)) =
        e.eval (conormalChartFrame w x) (conormalChartCovector x) := by
    rw [conormalChartEquation_eval_map, hG, hξ]
  constructor
  · intro h
    apply (conormalChartEquation_zero_iff _ _).mp
    intro e
    rw [← he]
    exact RingHom.mem_ker.mp (h (Ideal.subset_span ⟨e, rfl⟩))
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨e, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [he]
    exact (conormalChartEquation_zero_iff _ _).mpr h e

end

end Counting
