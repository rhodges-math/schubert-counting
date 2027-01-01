module

public import SchubertCounting.FPFields.FactorRun

/-!
# Table codes for finite extensions

The code of a monic polynomial gives the multiplication table of its quotient by computing
remainders of powers of the variable. Equal table codes identify the corresponding algebras
by the coordinate-preserving isomorphism.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

/-- The table of the quotient by a monic polynomial of degree `n` on codes. -/
def adjoinTable (F : FieldCode) (z : List Bool) (p D n : ℕ) (t s : List Bool) : List Bool :=
  extTab p D n t (fun m => powModS F z n m s)

/-- Quotient tables on codes are polynomial-time. -/
theorem adjoinTable_FP {F : FieldCode} {Z T S : List Bool → List Bool}
    {P D N : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hD : UnaryFn D) (hN : UnaryFn N)
    (hT : T ∈ FP) (hS : S ∈ FP) :
    (fun q => adjoinTable F (Z q) (P q) (D q) (N q) (T q) (S q)) ∈ FP := by
  exact extTab_FP hP hD hN hT
    (pmf := fun q m => powModS F (Z q) (N q) m (S q))
    (powModS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
      (hN.comp pairFst_mem_FP) UnaryFn.idx)

section Quotient

variable {p : ℕ} [hp : Fact p.Prime] {F : FieldCode} {z : List Bool} [Algebra (ZMod p) (F.K z)]
  {D n : ℕ} (b : Module.Basis (Fin D) (ZMod p) (F.K z))
  (henc : ∀ a, F.enc z a = eltEnc p b a) {f : (F.K z)[X]}

include henc in
/-- The quotient table is the table of the basis of powers times old basis vectors. -/
theorem adjoinTable_enc (hf : f.Monic) (hn : f.natDegree = n) :
    adjoinTable F z p D n (tabEnc p D (tabOf b)) (polyEnc F z f (n + 1)) =
      tabEnc p (n * D) (tabOf (towB b hf hn)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  unfold adjoinTable
  have hrem : (fun m => powModS F z n m (polyEnc F z f (n + 1))) =
      fun m => (List.range n).flatMap fun s => eltEnc p b ((X ^ m %ₘ f).coeff s) := by
    funext m
    rw [powModS_enc m hf hn, polyEnc_eq b henc]
  rw [hrem]
  exact extTab_enc b hf hn

include henc in
/-- An irreducible polynomial gives a valid quotient table. -/
theorem adjoinTable_valid (hf : f.Monic) (hn : f.natDegree = n) [hi : Fact (Irreducible f)]
    (h1 : bv b 0 = 1) :
    ValidTab p (n * D)
      (adjoinTable F z p D n (tabEnc p D (tabOf b)) (polyEnc F z f (n + 1))) := by
  rw [adjoinTable_enc b henc hf hn]
  exact validTab_towB b hf hn (hn ▸ hi.out.natDegree_pos) h1 (pos_of_bv h1)

end Quotient

section Coordinates

variable {p D : ℕ} [hp : Fact p.Prime] {R R' : Type*} [CommRing R] [CommRing R']
  [Algebra (ZMod p) R] [Algebra (ZMod p) R']
  (b : Module.Basis (Fin D) (ZMod p) R) (b' : Module.Basis (Fin D) (ZMod p) R')
  (h1 : bv b 0 = 1) (h1' : bv b' 0 = 1)
  (ht : tabEnc p D (tabOf b) = tabEnc p D (tabOf b'))

/-- Equal table codes identify the algebras by the map preserving their coordinates. -/
noncomputable def tableEquiv : R ≃ₐ[ZMod p] R' :=
  tabEquiv b b' h1 h1' (fun i hi j hj k hk => by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    apply ZMod.val_injective p
    rw [← tv_tabEnc _ hi hj hk, ← tv_tabEnc _ hi hj hk, ht])

/-- The algebra isomorphism of equal table codes preserves element codes. -/
theorem eltEnc_tableEquiv (a : R) :
    eltEnc p b' (tableEquiv b b' h1 h1' ht a) = eltEnc p b a := by
  unfold eltEnc
  exact List.flatMap_congr fun i _ => by rw [tableEquiv, crd_tabEquiv]

end Coordinates

end FPFields
