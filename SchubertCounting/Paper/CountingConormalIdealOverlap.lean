module

public import SchubertCounting.Paper.CountingConormalFrameOverlap
public import SchubertCounting.Paper.CountingDeodharPivotFixed

/-! # The conormal chart ideals agree on every pivot overlap -/

@[expose] public section

namespace Counting

open FlagVarieties Matrix MvPolynomial
open scoped Matrix

noncomputable section

universe u v
variable {R S : Type u} [CommRing R] [CommRing S] {k : Type*} [CommRing k]
variable {ι : Type v} {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => ConormalChartIndex ι n
local notation "P" => MvPolynomial Idx k

/-- The pivot frame represents a flag over every coefficient ring. -/
theorem conormalChartFrame_det_isUnit (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) :
    IsUnit (conormalChartFrame w x a).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (conormalChartFrame_isUnit w x a)

/-- The ring-valued flags of a tuple of pivot chart coordinates. -/
def conormalChartFlag (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) :
    CoordinateFlag R n :=
  matrixFlag (conormalChartFrame w x a) (conormalChartFrame_det_isUnit w x a)

/-- The endomorphisms attached to the tuple in the fixed standard basis. -/
def conormalChartMatrix (w : ι → Equiv.Perm (Fin n)) (x : Idx → R) (a : ι) : Mat R :=
  conormalChartFrame w x a * (conormalChartCovector x a)ᵀ

/-- The frame of a pivot chart commutes with ring homomorphisms. -/
theorem conormalChartFrame_map_ringHom (f : R →+* S) (w : ι → Equiv.Perm (Fin n))
    (x : Idx → R) (a : ι) :
    (conormalChartFrame w x a).map f = conormalChartFrame w (f ∘ x) a := by
  ext i j
  obtain ⟨r, rfl⟩ := (w a).surjective i
  rw [Matrix.map_apply, conormalChartFrame_apply, conormalChartFrame_apply]
  simp only [conormalChartUnipotent, Matrix.of_apply]
  split_ifs <;> simp

/-- The endomorphism matrix of a pivot chart commutes with ring homomorphisms. -/
theorem conormalChartMatrix_map_ringHom (f : R →+* S) (w : ι → Equiv.Perm (Fin n))
    (x : Idx → R) (a : ι) :
    (conormalChartMatrix w x a).map f = conormalChartMatrix w (f ∘ x) a := by
  rw [conormalChartMatrix, Matrix.map_mul, conormalChartFrame_map_ringHom]
  rfl

/-- Equal chart flags stay equal after a ring homomorphism. -/
theorem conormalChartFlag_eq_of_map (f : R →+* S) {w v : ι → Equiv.Perm (Fin n)} {x y : Idx → R}
    (a : ι) (h : conormalChartFlag w x a = conormalChartFlag v y a) :
    conormalChartFlag w (f ∘ x) a = conormalChartFlag v (f ∘ y) a :=
  (matrixFlag_congr' (conormalChartFrame_map_ringHom f w x a)).symm.trans
    ((matrixFlag_eq_map_ringHom f (conormalChartFrame_det_isUnit w x a)
      (conormalChartFrame_det_isUnit v y a) h).trans
      (matrixFlag_congr' (conormalChartFrame_map_ringHom f v y a)))

variable [Fintype ι]

private theorem conormalChartIdeal_map_le_of_agree (w v : ι → Equiv.Perm (Fin n))
    (f g : P →+* R)
    (hE : ∀ a, conormalChartFlag w (f ∘ MvPolynomial.X) a =
        conormalChartFlag v (g ∘ MvPolynomial.X) a)
    (hC : ∀ a, conormalChartMatrix w (f ∘ MvPolynomial.X) a =
        conormalChartMatrix v (g ∘ MvPolynomial.X) a) :
    Ideal.map f (conormalChartIdeal k w) ≤ Ideal.map g (conormalChartIdeal k v) := by
  let J := Ideal.map g (conormalChartIdeal k v)
  let q : R →+* R ⧸ J := Ideal.Quotient.mk J
  let x := (q.comp f) ∘ MvPolynomial.X
  let y := (q.comp g) ∘ MvPolynomial.X
  have hg : conormalChartIdeal k v ≤ RingHom.ker (q.comp g) := by
    intro b hb
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g hb))
  have hE' (a : ι) : conormalChartFlag w x a = conormalChartFlag v y a :=
    conormalChartFlag_eq_of_map q a (hE a)
  have hC' (a : ι) : conormalChartMatrix w x a = conormalChartMatrix v y a :=
    (conormalChartMatrix_map_ringHom q w _ a).symm.trans
      ((congrArg (fun A => A.map q) (hC a)).trans (conormalChartMatrix_map_ringHom q v _ a))
  have h := (frameConormal_iff_of_flag_eq (conormalChartFrame_det_isUnit w x)
    (conormalChartFrame_det_isUnit v y) hE' hC').mpr
        ((conormalChartIdeal_le_ker_iff v (q.comp g)).mp hg)
  have hf := (conormalChartIdeal_le_ker_iff w (q.comp f)).mpr h
  apply Ideal.map_le_iff_le_comap.mpr
  intro b hb
  change f b ∈ J
  have he : Ideal.Quotient.mk J (f b) = 0 := RingHom.mem_ker.mp (hf hb)
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

/-- Any two pivot coordinate maps representing the same flags and standard-basis
endomorphisms generate the same conormal ideal in the common coefficient ring. -/
theorem conormalChartIdeal_map_eq_of_agree (w v : ι → Equiv.Perm (Fin n))
    (f g : P →+* R)
    (hE : ∀ a, conormalChartFlag w (f ∘ MvPolynomial.X) a =
        conormalChartFlag v (g ∘ MvPolynomial.X) a)
    (hC : ∀ a, conormalChartMatrix w (f ∘ MvPolynomial.X) a =
        conormalChartMatrix v (g ∘ MvPolynomial.X) a) :
    Ideal.map f (conormalChartIdeal k w) = Ideal.map g (conormalChartIdeal k v) :=
  le_antisymm (conormalChartIdeal_map_le_of_agree w v f g hE hC)
    (conormalChartIdeal_map_le_of_agree v w g f (fun a => (hE a).symm) (fun a => (hC a).symm))

end

end Counting
