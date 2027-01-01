module

public import SchubertCounting.FPFields.CyclotomicField
public import SchubertCounting.FPFields.KummerIrred
public import SchubertCounting.FPFields.MinpolyStr

/-!
# Prime-degree extensions away from the characteristic

After adjoining a primitive root of unity, construct an irreducible Kummer binomial.
The fixed space in its quotient gives an element of prime degree over the original field.
Solving a dependence of its powers gives the desired defining polynomial.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (L : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]
  (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hT : T ∈ FP) (hL : UnaryFn L)

local notation "F₁" => cycExtField F P D T L hP hDp hD hT hL
local notation "D₁" => cycExtDeg F P D T L hP
local notation "T₁" => (fun q => cycTable F P D T hP q (L q))

/-- The Kummer binomial found after adjoining the primitive root. -/
noncomputable def radicalPolyS (z : List Bool) : List Bool :=
  binomS (F₁) z (L z) (rootRunS (F₁) P (D₁) (T₁) hP z (L z) (P z * (D₁) z)
    (cycRootS F P D T hP z (L z)))

/-- The multiplication table of the quotient by the Kummer binomial. -/
noncomputable def radicalTable (z : List Bool) : List Bool :=
  adjoinTable (F₁) z (P z) ((D₁) z) (L z) ((T₁) z) (radicalPolyS F P D T L hP hDp hD hT hL z)

/-- The minimal polynomial of a selected generator of the prime-degree subfield. -/
noncomputable def kummerPolyS (z : List Bool) : List Bool :=
  let t := radicalTable F P D T L hP hDp hD hT hL z
  let m := L z * (D₁) z
  let x := fixedEltS P hP z (D z) m (D z * L z) t
  minpolyS P hP z (D z) m (L z) t x

/-- Constructing the Kummer binomial is polynomial-time. -/
theorem radicalPolyS_FP : radicalPolyS F P D T L hP hDp hD hT hL ∈ FP :=
  binomS_FP id_mem_FP hL (rootRunS_FP (P := P) (hP := hP)
    (cycExtDeg_unary F P D T L hP hD hT hL) (cycTable_FP hD hT id_mem_FP hL) id_mem_FP hL
    (hP.mul (cycExtDeg_unary F P D T L hP hD hT hL)) (cycRootS_FP hD hT id_mem_FP hL))

/-- The table of the Kummer quotient is polynomial-time. -/
theorem radicalTable_FP : radicalTable F P D T L hP hDp hD hT hL ∈ FP :=
  adjoinTable_FP id_mem_FP hP (cycExtDeg_unary F P D T L hP hD hT hL) hL
    (cycTable_FP hD hT id_mem_FP hL) (radicalPolyS_FP F P D T L hP hDp hD hT hL)

/-- Constructing the prime-degree defining polynomial is polynomial-time. -/
theorem kummerPolyS_FP : kummerPolyS F P D T L hP hDp hD hT hL ∈ FP :=
  let hm := hL.mul (cycExtDeg_unary F P D T L hP hD hT hL)
  let ht := radicalTable_FP F P D T L hP hDp hD hT hL
  minpolyS_FP P hP id_mem_FP ht (fixedEltS_FP P hP id_mem_FP ht hD hm (hD.mul hL)) hD hm hL

variable {F P D T L hP hDp hD hT hL} {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))

include h1 henc ht in
/-- The coefficient code computes a monic irreducible polynomial of the prescribed degree. -/
theorem kummerPolyS_spec (hl : (L z).Prime) (hl0 : (L z : F.K z) ≠ 0) :
    ∃ f : (F.K z)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = L z ∧
      kummerPolyS F P D T L hP hDp hD hT hL z = polyEnc F z f (L z + 1) := by
  obtain ⟨c, e₁, ζ, h1c, henc₁, ht₁, hζ, hζc⟩ :=
    cycExt_spec (hP := hP) (hDp := hDp) (hD := hD) (hT := hT) (hL := hL) b h1 henc ht hl hl0
  have hl₁ : (L z : (F₁).K z) ≠ 0 := by
    simpa only [map_natCast] using ((_root_.map_ne_zero e₁.hom).mpr hl0)
  have hdvd : L z ∣ orderOf ζ := by rw [IsPrimitiveRoot.iff_orderOf.mp hζ]
  obtain ⟨a, -, hno, hroot⟩ :=
    rootRunS_no_root (F := (F₁)) (P := P) (D := (D₁)) (T := (T₁)) (hP := hP)
      c h1c henc₁ ht₁ hl hl₁ hζ (hζ.ne_zero hl.ne_zero) hdvd
  let f : ((F₁).K z)[X] := X ^ L z - C a
  let := Fintype.ofEquiv _ c.equivFun.toEquiv.symm
  have hi : Fact (Irreducible f) := ⟨irreducible_binom_of_frobenius hl hζ hno⟩
  have hf : f.Monic := monic_X_pow_sub_C a hl.ne_zero
  have hd : f.natDegree = L z := natDegree_X_pow_sub_C _
  have hcode : radicalPolyS F P D T L hP hDp hD hT hL z = polyEnc (F₁) z f (L z + 1) := by
    rw [radicalPolyS, hζc, hroot, binomS_enc]
  let c' := towB c hf hd
  have h1c' : bv c' 0 = 1 := bv_towB_zero c hf hd hl.pos h1c (pos_of_bv h1c)
  have htab : radicalTable F P D T L hP hDp hD hT hL z =
      tabEnc (P z) (L z * (D₁) z) (tabOf c') := by
    unfold radicalTable
    dsimp only
    rw [ht₁, hcode, adjoinTable_enc c henc₁ hf hd]
  let e₂ : CoordEmbedding c c' :=
    ⟨IsScalarTower.toAlgHom (ZMod (P z)) ((F₁).K z) (AdjoinRoot f),
      crd_towB_algebraMap c hf hd hl.pos⟩
  have hle : D z ≤ (D₁) z :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let e := e₁.comp e₂ hle
  have hdim : L z * (D₁) z = (L z * cycFacDeg F P D T hP z (L z)) * D z :=
    (Nat.mul_assoc _ _ _).symm
  obtain ⟨x, hx, hdeg, hxcode⟩ :=
    fixedEltS_minpoly (hP := hP) c' h1c' e (hDp z) hl hdim
  let : Algebra (F.K z) (AdjoinRoot f) := e.hom.toRingHom.toAlgebra
  refine ⟨minpoly (F.K z) x, minpoly.monic hx, minpoly.irreducible hx, hdeg, ?_⟩
  have hle' := hle.trans (Nat.le_mul_of_pos_left ((D₁) z) hl.pos)
  unfold kummerPolyS
  dsimp only
  rw [htab, hxcode]
  exact minpolyS_enc (hP := hP) e h1 h1c' hle' henc x hx hdeg

end FPFields
