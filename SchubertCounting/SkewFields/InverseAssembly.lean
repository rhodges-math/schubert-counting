module

public import SchubertCounting.SkewFields.InverseCanon

/-! # The full canonical form of the inverse

Let `(α, M, β)` be the full canonical representation of `f ≠ 0` and `c [w₀]` its first term.
The algorithm:

1. `g = c⁻¹ [w₀]⁻¹` is represented by a single path spelling `w₀⁻¹`
   (`SkewFields.LinRep.gRep`);
2. `r = 1 - g f` is represented by `SkewFields.LinRep.rRep` (the product representation for `g f`),
   and put in full canonical form `(u, M', v)` (`SkewFields.LinRep.rCanon`);
3. `(1 - r)⁻¹ = 1 + r (1 - r)⁻¹` is represented by the empty word plus the filtered collected
   restart representation (`SkewFields.LinRep.wordCoeff_geom`), and `f⁻¹ = (1 - r)⁻¹ g` by a
   product (`SkewFields.LinRep.invRep`), put in full canonical form
   (`SkewFields.LinRep.invCanon`).

`SkewFields.LinRep.isFullCanon_invCanon` proves the result is the full canonical representation
of `f⁻¹`, given positive cycles for `(α, M, β)` and positive cycles and positive pieces for the
canonical form of `r`, and the well-foundedness of the order on
the prefixes with nonzero derivative of `r` and of `f⁻¹`.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι] [DecidableEq ι] {a : ι → ℤ}

/-- A full canonical representation of a series has `M_ℓ M_{ℓ⁻¹} = 0`. -/
theorem IsFullCanon.trans_mul_trans_inv {rel : Word ι → Word ι → Prop}
    [IsStrictTotalOrder (Word ι) rel] {f : SeriesField k ι a} {n : ℕ} {p : Fin n → Word ι}
    {α : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k} {β : Fin n → k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) rel p α M β) (ℓ : ι × Bool) :
    M ℓ * M (letterInv ℓ) = 0 := by
  set F := (CentralCoeffs.free k a).wordCoeff f
  ext i j
  have hli := Fintype.linearIndependent_iff.mp h.linearIndependent
    (fun j => (M ℓ * M (letterInv ℓ)) i j) ?_ j
  · exact hli
  funext s
  have hz : F (p i ++ ℓ :: letterInv ℓ :: s) = 0 := by
    refine CentralCoeffs.wordCoeff_of_not_isReduced _ fun hr => ?_
    have hinf : FreeGroup.IsReduced [ℓ, letterInv ℓ] :=
      hr.infix ⟨p i, s, by simp⟩
    rw [isReduced_cons_cons] at hinf
    simp [letterInv] at hinf
  rw [h.trans ℓ i (letterInv ℓ :: s)] at hz
  simp only [h.trans (letterInv ℓ), Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mul_apply,
    Finset.sum_mul]
  rw [← hz]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

namespace LinRep

variable [DecidableEq k] (rel : Word ι → Word ι → Prop) [DecidableRel rel]

/-- The single path spelling `w₀⁻¹` with coefficient `c⁻¹`, representing `g = c⁻¹ [w₀]⁻¹`. -/
def gRep (w₀ : Word ι) (c : k) : LinRep k (ι × Bool) (Fin ((invRev w₀).length + 1)) :=
  pathRep (invRev w₀) c⁻¹

/-- The representation of `r = 1 - g f`. -/
def rRep {n : ℕ} (F : LinRep k (ι × Bool) (Fin n)) (w₀ : Word ι) (c : k) :=
  addRep (oneRep (L := ι × Bool)) (scaleRep (-1) (prodRep (gRep w₀ c) F))

/-- The full canonical form of a representation, after numbering its states. -/
def canonOf {σ : Type*} [Fintype σ] (R : LinRep k (ι × Bool) σ) :
    CanonData (ι × Bool) k :=
  let R' := R.reindex (Fintype.equivFin _)
  canonForm Finset.univ.toList rel R'.start R'.trans R'.term

/-- The full canonical form of `r = 1 - g f`. -/
def rCanon {n : ℕ} (F : LinRep k (ι × Bool) (Fin n)) (w₀ : Word ι) (c : k) :
    CanonData (ι × Bool) k :=
  canonOf rel (rRep F w₀ c)

/-- The representation of `f⁻¹ = (1 + r (1 - r)⁻¹) g`. -/
def invRep {m : ℕ} (Rr : LinRep k (ι × Bool) (Fin m)) (w₀ : Word ι) (c : k) :=
  prodRep ((addRep (oneRep (L := ι × Bool)) (filter Rr.geomRep)).reindex (Fintype.equivFin _))
    (gRep w₀ c)

/-- The full canonical form of `f⁻¹` from the full canonical form `Rr` of `r`. -/
def invCanonOf {m : ℕ} (Rr : LinRep k (ι × Bool) (Fin m)) (w₀ : Word ι) (c : k) :
    CanonData (ι × Bool) k :=
  canonOf rel (invRep Rr w₀ c)

/-- **The inverse in full canonical form.** -/
def invCanon {n : ℕ} (F : LinRep k (ι × Bool) (Fin n)) (w₀ : Word ι) (c : k) :
    CanonData (ι × Bool) k :=
  invCanonOf rel (rCanon rel F w₀ c).rep w₀ c

/-- The monomial `g = c⁻¹ [w₀]⁻¹`. -/
def gSeries (a : ι → ℤ) (w₀ : Word ι) (c : k) : SeriesField k ι a :=
  MNSeries.C c⁻¹ * MNSeries.of (wordElt a (invRev w₀))

omit [DecidableEq k] [LinearOrder ι] in
/-- The full canonical form of a representation `R` is the full canonical representation of its
function, when the order is well founded on the prefixes with nonzero derivative. -/
theorem canon_of_rep {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hR : ∀ u v w, rel u v → rel (u ++ w) (v ++ w)) [IsStrictTotalOrder (Word ι) rel]
    [DecidableEq k] {R : LinRep k (ι × Bool) σ} {f : Word ι → k} (hf : f = R.eval)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ rel p q) :
    IsFullCanon f rel (canonOf rel R).words (canonOf rel R).rep.start (canonOf rel R).rep.trans
      (canonOf rel R).rep.term := by
  set R' := R.reindex (Fintype.equivFin _)
  have key : R'.eval = f := by funext w; rw [eval_reindex, hf]
  have := canonForm_isFullCanon_eval (letters := Finset.univ.toList) (r := rel)
    (fun ℓ => Finset.mem_toList.mpr (Finset.mem_univ ℓ)) hR R' (by rw [key]; exact hwf)
  rw [key] at this
  exact this

omit [DecidableEq k] [LinearOrder ι] [Fintype ι] [DecidableEq ι] [DecidableRel rel] in
/-- A full canonical representation represents its function. -/
theorem eval_of_isFullCanon {f : Word ι → k} {D : CanonData (ι × Bool) k}
    (h : IsFullCanon f rel D.words D.rep.start D.rep.trans D.rep.term) : f = D.rep.eval := by
  funext w
  rw [h.eval, ← eval_ofData]
  rfl

end LinRep

end SkewFields
