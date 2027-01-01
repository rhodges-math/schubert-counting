module

public import SchubertCounting.Paper.CountingCompletionStrictOre
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Tactic.Ring

/-! # Central multivariate fractions over a division ring

For a finite set of central variables, polynomials whose exponents lie in a
box of side length N form a left vector space of dimension N to the number of
variables. Two injective right-multiplication maps into a slightly larger box
have intersecting images for large N. This is the multivariable Ore condition.
-/

@[expose] public section

namespace Counting.CentralMultivar

open Module OreLocalization nonZeroDivisors

noncomputable section

variable {ι D : Type*} [Fintype ι] [DivisionRing D]

/-- Polynomials in finitely many central variables with division-ring coefficients. -/
abbrev Polys (D ι : Type*) [Semiring D] := AddMonoidAlgebra D (ι →₀ ℕ)

private def box (ι : Type*) (N : ℕ) : Set (ι →₀ ℕ) :=
  {f | ∀ i, f i < N}

private def boxEquiv (N : ℕ) : box ι N ≃ (ι → Fin N) where
  toFun f i := ⟨f.1 i, f.2 i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), fun i => by
    simp⟩
  left_inv f := by
    apply Subtype.ext
    ext i
    simp
  right_inv f := by
    funext i
    apply Fin.ext
    simp

private instance (N : ℕ) : Fintype (box ι N) := by
  classical
  exact Fintype.ofEquiv (ι → Fin N) (boxEquiv N).symm

private abbrev boxModule (D ι : Type*) [DivisionRing D] (N : ℕ) :
    Submodule D (Polys D ι) :=
  AddMonoidAlgebra.supported D D (box ι N)

private def boxModuleEquiv (N : ℕ) :
    boxModule D ι N ≃ₗ[D] (box ι N → D) :=
  (AddMonoidAlgebra.supportedEquivFinsupp (R := D) (S := D) _).trans
    (Finsupp.linearEquivFunOnFinite D D _)

private instance (N : ℕ) : Module.Finite D (boxModule D ι N) :=
  Module.Finite.equiv (boxModuleEquiv N).symm

private theorem finrank_box (N : ℕ) : finrank D (boxModule D ι N) = N ^ Fintype.card ι := by
  classical
  rw [(boxModuleEquiv N).finrank_eq, Module.finrank_pi, Fintype.card_congr (boxEquiv N)]
  simp [Fintype.card_pi]

omit [Fintype ι] in
private def mulRight (q : Polys D ι) : Polys D ι →ₗ[D] Polys D ι where
  toFun u := u * q
  map_add' u v := add_mul u v q
  map_smul' c u := smul_mul_assoc c u q

private def exponentBound (q : Polys D ι) : ℕ :=
  q.coeff.support.sup fun e => Finset.univ.sup e

private theorem le_exponentBound {q : Polys D ι} {e : ι →₀ ℕ}
    (he : e ∈ q.coeff.support) (i : ι) : e i ≤ exponentBound q :=
  (Finset.le_sup (f := fun j => e j) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun f : ι →₀ ℕ => Finset.univ.sup f) he)

private theorem mem_box_mul {N m : ℕ} {u q : Polys D ι} (hu : u ∈ boxModule D ι N)
    (hq : exponentBound q ≤ m) : u * q ∈ boxModule D ι (N + m) := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hu ⊢
  intro e he
  have h := AddMonoidAlgebra.support_coeff_mul_subset u q he
  change e ∈ Finset.image₂ (· + ·) u.coeff.support q.coeff.support at h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp h
  intro i
  exact Nat.add_lt_add_of_lt_of_le (hu ha i) ((le_exponentBound hb i).trans hq)

private theorem largerBox_aux (n m d : ℕ) :
    (n + m) ^ (d + 1) ≤ (n + m) * n ^ d + d * m * (n + m) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : (n + m) * n ^ d ≤ (n + m) ^ (d + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    calc
      (n + m) ^ (d + 1 + 1) = (n + m) ^ (d + 1) * (n + m) := by rw [pow_succ]
      _ ≤ ((n + m) * n ^ d + d * m * (n + m) ^ d) * (n + m) :=
        Nat.mul_le_mul_right _ ih
      _ = (n + m) * n ^ (d + 1) +
          (m * ((n + m) * n ^ d) + d * m * (n + m) ^ (d + 1)) := by
        rw [pow_succ n d, pow_succ (n + m) d]
        ring
      _ ≤ (n + m) * n ^ (d + 1) +
          (m * (n + m) ^ (d + 1) + d * m * (n + m) ^ (d + 1)) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _) _
      _ = (n + m) * n ^ (d + 1) + (d + 1) * m * (n + m) ^ (d + 1) := by ring

private theorem largerBox (d m : ℕ) : ∃ N : ℕ, (N + m) ^ d < N ^ d + N ^ d := by
  let N := 2 * (d * m) + 1
  refine ⟨N, ?_⟩
  have hN : 2 * (d * m) < N + m := by omega
  have hpos : 0 < N + m := by omega
  have hsmall : 2 * (d * m * (N + m) ^ d) < (N + m) ^ (d + 1) := by
    rw [pow_succ', ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hN (pow_pos hpos _)
  have hbig := Nat.mul_le_mul_left 2 (largerBox_aux N m d)
  rw [Nat.mul_add] at hbig
  have h : (N + m) ^ (d + 1) < 2 * ((N + m) * N ^ d) := by omega
  rw [pow_succ', Nat.two_mul, ← Nat.mul_add] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- Two nonzero central polynomials have a nonzero common left multiple. -/
theorem exists_common_left {r q : Polys D ι} (hr : r ≠ 0) (hq : q ≠ 0) :
    ∃ u v : Polys D ι, u ≠ 0 ∧ u * r = v * q := by
  let m := max (exponentBound r) (exponentBound q)
  obtain ⟨N, hN⟩ := largerBox (Fintype.card ι) m
  have hinj : ∀ {p : Polys D ι}, p ≠ 0 → Function.Injective (mulRight p) :=
    fun hp _ _ he => mul_right_cancel₀ hp he
  let A := (boxModule D ι N).map (mulRight r)
  let B := (boxModule D ι N).map (mulRight q)
  have hAd : finrank D A = N ^ Fintype.card ι := by
    rw [← (Submodule.equivMapOfInjective _ (hinj hr) _).finrank_eq, finrank_box]
  have hBd : finrank D B = N ^ Fintype.card ι := by
    rw [← (Submodule.equivMapOfInjective _ (hinj hq) _).finrank_eq, finrank_box]
  have hle : A ⊔ B ≤ boxModule D ι (N + m) := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩
    · exact mem_box_mul hv (le_max_left ..)
    · exact mem_box_mul hv (le_max_right ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup := Submodule.finrank_mono hle
  rw [finrank_box] at hsup
  have hpos : 0 < finrank D (A ⊓ B : Submodule D (Polys D ι)) := by omega
  have hne : A ⊓ B ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hpos
    exact (Nat.lt_irrefl 0) hpos
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨u, -, hu⟩, ⟨v, -, hv⟩⟩ := hx
  change u * r = x at hu
  change v * q = x at hv
  refine ⟨u, v, ?_, hu.trans hv.symm⟩
  rintro rfl
  exact hx0 (by simpa using hu.symm)

/-- The nonzero multivariable polynomials form an Ore set. -/
instance multivarOreSet : OreSet (Polys D ι)⁰ :=
  Classical.choice <| OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => by
    by_cases hr : r = 0
    · exact ⟨0, 1, by simp [hr]⟩
    obtain ⟨u, v, hu, h⟩ := exists_common_left hr (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, h⟩

/-- The division ring of fractions of the central multivariable polynomial ring. -/
abbrev Frac (D ι : Type*) [DivisionRing D] [Fintype ι] : Type _ :=
  OreLocalization (Polys D ι)⁰ (Polys D ι)

/-- The central polynomial subring of the multivariable fraction ring. -/
def ofPoly : Polys D ι →+* Frac D ι := OreLocalization.numeratorRingHom

/-- The polynomials embed in the fraction ring. -/
theorem ofPoly_injective : Function.Injective (ofPoly : Polys D ι → Frac D ι) :=
  OreLocalization.numeratorHom_inj fun _ h => h.1

/-- Every fraction becomes a polynomial after left multiplication by a nonzero polynomial. -/
theorem exists_clear_left (x : Frac D ι) :
    ∃ p q : Polys D ι, q ≠ 0 ∧ ofPoly q * x = ofPoly p := by
  induction x using OreLocalization.ind with
  | _ p q => exact ⟨p, q, nonZeroDivisors.coe_ne_zero q, OreLocalization.mul_cancel⟩

variable {T : Type*} [Semiring T]

/-- The nonzero polynomials as units of `T`, for a ring map sending every nonzero polynomial to a
unit. -/
def denominatorUnits (f : Polys D ι →+* T)
    (hf : ∀ p, p ≠ 0 → IsUnit (f p)) : (Polys D ι)⁰ →* Tˣ where
  toFun s := (hf s (nonZeroDivisors.coe_ne_zero s)).unit
  map_one' := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    exact f.map_one
  map_mul' p q := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul, Submonoid.coe_mul, map_mul]

/-- Extend a polynomial embedding to the fractions when every nonzero denominator maps to
a unit. -/
def lift (f : Polys D ι →+* T) (hf : ∀ p, p ≠ 0 → IsUnit (f p)) : Frac D ι →+* T :=
  OreLocalization.universalHom f (denominatorUnits f hf) fun _ => (IsUnit.unit_spec _).symm

/-- The extension of a polynomial embedding agrees with it on polynomials. -/
@[simp] theorem lift_ofPoly (f : Polys D ι →+* T) (hf : ∀ p, p ≠ 0 → IsUnit (f p))
    (p : Polys D ι) : lift f hf (ofPoly p) = f p :=
  OreLocalization.universalHom_commutes _ _ _

end

end Counting.CentralMultivar
