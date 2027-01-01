module

public import SchubertCounting.FPFields.KummerExtension
public import SchubertCounting.FPFields.TowerBlocks

/-!
# Coded extensions of prime degree

Use the trace polynomial when the characteristic is the extension degree. At the other
prime degrees use the Kummer subfield polynomial. Both give quotient tables in which the
old basis is the initial part of the new basis.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (L : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]
  (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hT : T ∈ FP) (hL : UnaryFn L)

/-- The polynomial code for a prime-degree extension. -/
noncomputable def primeExtPolyS (z : List Bool) : List Bool :=
  if P z = L z then asPolyS (P z) (D z) (T z) else kummerPolyS F P D T L hP hDp hD hT hL z

/-- The table for a prime-degree extension. -/
noncomputable def primeExtTable (z : List Bool) : List Bool :=
  adjoinTable F z (P z) (D z) (L z) (T z) (primeExtPolyS F P D T L hP hDp hD hT hL z)

/-- The polynomial code for a prime-degree extension is polynomial-time. -/
theorem primeExtPolyS_FP : primeExtPolyS F P D T L hP hDp hD hT hL ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hP hL) (asPolyS_FP hP hD (fun z => (hF z).out.pos) hT)
    (kummerPolyS_FP F P D T L hP hDp hD hT hL)

/-- The table for a prime-degree extension is polynomial-time. -/
theorem primeExtTable_FP : primeExtTable F P D T L hP hDp hD hT hL ∈ FP :=
  adjoinTable_FP id_mem_FP hP hD hL hT (primeExtPolyS_FP F P D T L hP hDp hD hT hL)

variable {F P D T L hP hDp hD hT hL} {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))

include h1 henc ht in
/-- The defining polynomial is monic and irreducible of the given prime degree. -/
theorem primeExtPolyS_spec (hl : (L z).Prime) :
    ∃ f : (F.K z)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = L z ∧
      primeExtPolyS F P D T L hP hDp hD hT hL z = polyEnc F z f (L z + 1) := by
  by_cases heq : P z = L z
  · obtain ⟨f, hf, hi, hd, hs⟩ := asPolyS_spec b h1 henc
    refine ⟨f, hf, hi, hd.trans heq, ?_⟩
    rw [primeExtPolyS, ite_eq_left heq, ht, hs, heq]
  have : CharP (F.K z) (P z) := charP_of_zmod
  have hl0 : (L z : F.K z) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hl).mp ((CharP.cast_eq_zero_iff (F.K z) (P z) (L z)).mp h) with e | e
    · exact (hF z).out.ne_one e
    · exact heq e
  obtain ⟨f, hf, hi, hd, hs⟩ :=
    kummerPolyS_spec (hP := hP) (hDp := hDp) (hD := hD) (hT := hT) (hL := hL) b h1 henc ht hl hl0
  exact ⟨f, hf, hi, hd, by rw [primeExtPolyS, ite_eq_right heq, hs]⟩

include h1 henc ht in
/-- A prime step yields a valid table in blocks over the original field. -/
theorem primeExtTable_blocks (hl : (L z).Prime) :
    ∃ c : Module.Basis (Fin (L z * D z)) (ZMod (P z)) (GaloisField (P z) (L z * D z)),
      ∃ e : CoordEmbedding b c, e.HasBasisBlocks ∧ bv c 0 = 1 ∧
        primeExtTable F P D T L hP hDp hD hT hL z = tabEnc (P z) (L z * D z) (tabOf c) := by
  obtain ⟨f, hf, hi, hd, hs⟩ :=
    primeExtPolyS_spec (hP := hP) (hDp := hDp) (hD := hD) (hT := hT) (hL := hL) b h1 henc ht hl
  have : Fact (Irreducible f) := ⟨hi⟩
  have hcode : primeExtTable F P D T L hP hDp hD hT hL z =
      tabEnc (P z) (L z * D z) (tabOf (towB b hf hd)) := by
    rw [primeExtTable, ht, hs, adjoinTable_enc b henc hf hd]
  obtain ⟨c, hc, ht'⟩ := validTab_towB b hf hd hl.pos h1 (hDp z)
  let e := CoordEmbedding.ofAdjoin hf hd hl.pos c hc h1 ht'
  exact ⟨c, e, CoordEmbedding.ofAdjoin_hasBasisBlocks hf hd hl.pos c hc h1 ht', hc, hcode.trans ht'⟩

section Tables

variable {P D L : List Bool → ℕ} {T : List Bool → List Bool} [hF : ∀ z, Fact (P z).Prime]

/-- The prime step on valid table codes preserves their initial coordinates. -/
theorem primeExtTable_rob_model (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D)
    (hT : T ∈ FP) (hL : UnaryFn L) {z : List Bool} (hv : ValidTab (P z) (D z) (T z))
    (hl : (L z).Prime) :
    ∃ c : Module.Basis (Fin (L z * D z)) (ZMod (P z)) (GaloisField (P z) (L z * D z)),
      ∃ e : CoordEmbedding (robBasis hv) c, e.HasBasisBlocks ∧ bv c 0 = 1 ∧
        primeExtTable (robCode P D T hDp hP hD hT) P D T L hP hDp hD hT hL z =
          tabEnc (P z) (L z * D z) (tabOf c) :=
  @primeExtTable_blocks (robCode P D T hDp hP hD hT) P D T L hP hF hDp hD hT hL z
    (inferInstance : Algebra (ZMod (P z)) (GaloisField (P z) (robDeg P D T z)))
    (robBasis hv) (robBasis_one hv) (fun a => robEnc_of_valid hv a) (robBasis_tab hv) hl

/-- A prime step respects any basis giving its input table. -/
theorem primeExtTable_from_basis (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D)
    (hT : T ∈ FP) (hL : UnaryFn L) {z : List Bool} {p d l : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (b : Module.Basis (Fin d) (ZMod p) K) (hb : bv b 0 = 1) (hp : P z = p) (hd : D z = d)
    (hl : L z = l) (ht : T z = tabEnc p d (tabOf b)) (hprime : l.Prime) :
    ∃ c : Module.Basis (Fin (l * d)) (ZMod p) (GaloisField p (l * d)),
      ∃ e : CoordEmbedding b c, e.HasBasisBlocks ∧ bv c 0 = 1 ∧
        primeExtTable (robCode P D T hDp hP hD hT) P D T L hP hDp hD hT hL z =
          tabEnc p (l * d) (tabOf c) := by
  subst p
  subst d
  subst l
  have hv : ValidTab (P z) (D z) (T z) := ht.symm ▸ validTab_of_basis hb
  obtain ⟨c, e, he, hc, hcode⟩ := primeExtTable_rob_model hP hDp hD hT hL hv hprime
  let ht₀ := ht.symm.trans (robBasis_tab hv)
  let e₀ := CoordEmbedding.ofTable hb (robBasis_one hv) ht₀
  have he₀ : e₀.HasBasisBlocks := CoordEmbedding.ofTable_hasBasisBlocks hb (robBasis_one hv) ht₀
  exact ⟨c, e₀.comp e le_rfl,
    e₀.comp_hasBasisBlocks e he₀ he Nat.one_pos (one_mul _).symm le_rfl, hc, hcode⟩

end Tables

end FPFields
