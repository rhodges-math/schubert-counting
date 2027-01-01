module

public import SchubertCounting.FPFields.AdjoinStr
public import SchubertCounting.FPFields.KummerIrred
public import SchubertCounting.FPFields.KummerRootStr

/-!
# Quadratic extensions of coded fields

In characteristic two use an Artin–Schreier polynomial. Otherwise the primitive square root
of unity is already present, so the Kummer root search immediately gives a quadratic
polynomial. The quadratic field is the whole fixed field of the square of Frobenius.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- The degree-two polynomial on codes for a quadratic extension. -/
noncomputable def quadPolyS (z : List Bool) : List Bool :=
  if P z = 2 then asPolyS (P z) (D z) (T z)
  else binomS F z 2 (rootRunS F P D T hP z 2 (P z * D z) (F.sub z (F.zero z) (F.one z)))

/-- The table of the quadratic extension. -/
noncomputable def quadTable (z : List Bool) : List Bool :=
  adjoinTable F z (P z) (D z) 2 (T z) (quadPolyS F P D T hP z)

variable {F P D T hP}

/-- The quadratic polynomial code is polynomial-time. -/
theorem quadPolyS_FP (hD : UnaryFn D) (hT : T ∈ FP) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun q => quadPolyS F P D T hP (Z q)) ∈ FP := by
  have hp := hP.comp hZ
  have hd := hD.comp hZ
  have h2 := UnaryFn.const 2
  exact FPPred.ite_mem_FP (FPPred.eq hp h2)
    (asPolyS_FP hp hd (fun _ => (hF _).out.pos) (mem_FP_comp hZ hT))
    (binomS_FP hZ h2 (rootRunS_FP hD hT hZ h2 (hp.mul hd)
      (F.sub_FP hZ (F.zero_FP' hZ) (F.one_FP' hZ))))

/-- Quadratic extension tables are polynomial-time. -/
theorem quadTable_FP (hD : UnaryFn D) (hT : T ∈ FP) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun q => quadTable F P D T hP (Z q)) ∈ FP :=
  adjoinTable_FP hZ (hP.comp hZ) (hD.comp hZ) (UnaryFn.const 2) (mem_FP_comp hZ hT)
    (quadPolyS_FP hD hT hZ)

variable {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))

include h1 henc ht in
/-- The quadratic construction computes an irreducible monic quadratic polynomial. -/
theorem quadPolyS_spec :
    ∃ f : (F.K z)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = 2 ∧
      quadPolyS F P D T hP z = polyEnc F z f 3 := by
  by_cases hp2 : P z = 2
  · obtain ⟨f, hm, hi, hd, he⟩ := asPolyS_spec b h1 henc
    refine ⟨f, hm, hi, hd.trans hp2, ?_⟩
    rw [quadPolyS, ite_eq_left hp2, ht, he, hp2]
  have : CharP (F.K z) (P z) := charP_of_zmod
  have hz2 : (2 : F.K z) ≠ 0 := by
    intro h
    have hdvd := (CharP.cast_eq_zero_iff (F.K z) (P z) 2).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with e | e
    · exact (hF z).out.ne_one e
    · exact hp2 e
  have hζ : IsPrimitiveRoot (-1 : F.K z) 2 := IsPrimitiveRoot.neg_one (P z) hp2
  have hdvd : 2 ∣ orderOf (-1 : F.K z) := by rw [IsPrimitiveRoot.iff_orderOf.mp hζ]
  obtain ⟨a, -, hno, hrun⟩ := rootRunS_no_root b h1 henc ht Nat.prime_two hz2 hζ
    (neg_ne_zero.mpr one_ne_zero) hdvd
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  have hstart : F.sub z (F.zero z) (F.one z) = F.enc z (-1) := by
    rw [F.zero_eq, F.one_eq, F.sub_enc, zero_sub]
  refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a (by decide), irreducible_binom_of_frobenius
      Nat.prime_two hζ hno, natDegree_X_pow_sub_C _, ?_⟩
  rw [quadPolyS, ite_eq_right hp2, hstart, hrun, binomS_enc]

include h1 henc ht in
/-- A valid table gives a valid table of twice its degree. -/
theorem quadTable_valid : ValidTab (P z) (2 * D z) (quadTable F P D T hP z) := by
  obtain ⟨f, hm, hi, hd, he⟩ := quadPolyS_spec b h1 henc ht
  have : Fact (Irreducible f) := ⟨hi⟩
  unfold quadTable
  rw [ht, he]
  exact adjoinTable_valid b henc hm hd h1

section Tables

variable {P D : List Bool → ℕ} {T : List Bool → List Bool} [hF : ∀ q, Fact (P q).Prime]

/-- The quadratic quotient of a valid coded field has a valid table. -/
theorem quadTable_rob_valid (hDp : ∀ q, 0 < D q) (hP : UnaryFn P) (hD : UnaryFn D)
    (hT : T ∈ FP) {z : List Bool} (hv : ValidTab (P z) (D z) (T z)) :
    ValidTab (P z) (2 * D z) (quadTable (robCode P D T hDp hP hD hT) P D T hP z) :=
  @quadTable_valid (robCode P D T hDp hP hD hT) P D T hP hF z
    (inferInstance : Algebra (ZMod (P z)) (GaloisField (P z) (robDeg P D T z)))
    (robBasis hv) (robBasis_one hv) (fun a => robEnc_of_valid hv a) (robBasis_tab hv)

end Tables

end FPFields
