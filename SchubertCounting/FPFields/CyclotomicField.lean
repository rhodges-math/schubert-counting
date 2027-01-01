module

public import SchubertCounting.FPFields.CyclotomicStr
public import SchubertCounting.FPFields.FieldEmbedding

/-!
# The coded extension containing a primitive root of unity

A table of the quotient by an irreducible factor of the sum of powers gives a coded field.
The original field occupies the first coordinates, and the residue class of the variable
is a primitive root of unity.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (L : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- The prime-field dimension after adjoining the primitive root. -/
noncomputable def cycExtDeg (z : List Bool) : ℕ := cycFacDeg F P D T hP z (L z) * D z

/-- The dimension for adjoining the primitive root is polynomial-time. -/
theorem cycExtDeg_unary (hD : UnaryFn D) (hT : T ∈ FP) (hL : UnaryFn L) :
    UnaryFn (cycExtDeg F P D T L hP) :=
  (cycFacDeg_unary hD hT id_mem_FP hL).mul hD

variable (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hT : T ∈ FP) (hL : UnaryFn L)

/-- The coded field after adjoining the primitive root. -/
noncomputable def cycExtField : FieldCode :=
  robCode P (cycExtDeg F P D T L hP) (fun z => cycTable F P D T hP z (L z))
    (fun z => Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (hDp z))
    hP (cycExtDeg_unary F P D T L hP hD hT hL) (cycTable_FP hD hT id_mem_FP hL)

/-- The cyclotomic quotient is an algebra over the prime field. -/
noncomputable instance cycExtAlgebra (z : List Bool) :
    Algebra (ZMod (P z)) ((cycExtField F P D T L hP hDp hD hT hL).K z) :=
  robAlgebra z

variable {F P D T L hP hDp hD hT hL} {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))

local notation "F₁" => cycExtField F P D T L hP hDp hD hT hL

include h1 henc ht in
/-- The coded extension contains the base field in its first coordinates and the coded
residue class of the variable is a primitive root. -/
theorem cycExt_spec (hl : (L z).Prime) (hl0 : (L z : F.K z) ≠ 0) :
    ∃ (c : Module.Basis (Fin (cycExtDeg F P D T L hP z)) (ZMod (P z)) ((F₁).K z))
      (_ : CoordEmbedding b c) (ζ : (F₁).K z),
      bv c 0 = 1 ∧ (∀ a, (F₁).enc z a = eltEnc (P z) c a) ∧
      cycTable F P D T hP z (L z) = tabEnc (P z) (cycExtDeg F P D T L hP z) (tabOf c) ∧
      IsPrimitiveRoot ζ (L z) ∧ cycRootS F P D T hP z (L z) = (F₁).enc z ζ := by
  obtain ⟨g, hgm, hgi, hgd, hd, -, hg⟩ :=
    cycFac_spec (hP := hP) b h1 henc ht hl hl0
  have : Fact (Irreducible g) := ⟨hgi⟩
  let n := cycFacDeg F P D T hP z (L z)
  let c₀ := towB b hgm hd
  have hpos : 0 < n := by
    change 0 < cycFacDeg F P D T hP z (L z)
    rw [← hd]
    exact hgi.natDegree_pos
  have hunit : bv c₀ 0 = 1 := bv_towB_zero b hgm hd hpos h1 (hDp z)
  have htab : cycTable F P D T hP z (L z) = tabEnc (P z) (n * D z) (tabOf c₀) := by
    rw [cycTable, ht, hg, adjoinTable_enc b henc hgm hd]
  let A := cycExtDeg F P D T L hP
  let T₁ := fun q => cycTable F P D T hP q (L q)
  have hv : ValidTab (P z) (A z) (T₁ z) := by
    change ValidTab (P z) (n * D z) (cycTable F P D T hP z (L z))
    rw [htab]
    exact validTab_towB b hgm hd hpos h1 (hDp z)
  let c := robBasis (P := P) (Nn := A) (T := T₁) (z := z) hv
  have hu : bv c 0 = 1 := robBasis_one (P := P) (Nn := A) (T := T₁) (z := z) hv
  have hc := robBasis_tab (P := P) (Nn := A) (T := T₁) (z := z) hv
  have henc₁ (a : (F₁).K z) : (F₁).enc z a = eltEnc (P z) c a :=
    robEnc_of_valid (P := P) (Nn := A) (T := T₁) (z := z) hv a
  have hcode : tabEnc (P z) (n * D z) (tabOf c₀) = tabEnc (P z) (n * D z) (tabOf c) :=
    htab.symm.trans hc
  let e := tableEquiv c₀ c hunit hu hcode
  let ζ := e (AdjoinRoot.root g)
  refine ⟨c, CoordEmbedding.ofAdjoin hgm hd hpos c hu h1 hcode, ζ, hu,
    henc₁, hc, ?_, ?_⟩
  · exact (isPrimitiveRoot_root hl hl0 hgd).map_of_injective e.injective
  · have hencζ : (F₁).enc z ζ = eltEnc (P z) c₀ (AdjoinRoot.root g) :=
      (henc₁ ζ).trans (eltEnc_tableEquiv c₀ c hunit hu hcode _)
    rw [hencζ, cycRootS, hg, powModS_enc _ hgm hd, polyEnc_eq b henc, eltEnc_towB]
    refine List.flatMap_congr fun i hi => ?_
    have hcr := crd_powB_root_pow hgm hd 1 i
    rw [pow_one, ite_eq_left (List.mem_range.mp hi)] at hcr
    rw [hcr]

end FPFields
