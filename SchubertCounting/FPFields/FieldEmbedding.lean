module

public import SchubertCounting.FPFields.AdjoinStr

/-!
# Reading the base field in extension coordinates

In the basis of powers times the old basis, the base field is the subspace with zero
coordinates above the old degree. The description persists along a tower of extensions.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming Polynomial

variable {p D M U : ℕ} {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) E]
  {b : Module.Basis (Fin D) (ZMod p) K} {b' : Module.Basis (Fin M) (ZMod p) L}
  {b'' : Module.Basis (Fin U) (ZMod p) E}

/-- An embedding of fields that extends the coordinate column with zeros. -/
structure CoordEmbedding (b : Module.Basis (Fin D) (ZMod p) K)
    (b' : Module.Basis (Fin M) (ZMod p) L) where
  /-- The field embedding. -/
  hom : K →ₐ[ZMod p] L
  /-- The coordinates are extended with zeros. -/
  crd_hom : ∀ a i, crd b' (hom a) i = if i < D then crd b a i else 0

namespace CoordEmbedding

/-- The embeddings along a tower compose. -/
def comp (e : CoordEmbedding b b') (e' : CoordEmbedding b' b'') (hD : D ≤ M) :
    CoordEmbedding b b'' where
  hom := e'.hom.comp e.hom
  crd_hom a i := by
    rw [AlgHom.comp_apply, e'.crd_hom, e.crd_hom]
    split_ifs <;> first | rfl | omega

/-- The embedding given by two copies of the same table keeps all coordinates. -/
noncomputable def ofTable [Fact p.Prime] {c : Module.Basis (Fin D) (ZMod p) L}
    (hb : bv b 0 = 1) (hc : bv c 0 = 1) (ht : tabEnc p D (tabOf b) = tabEnc p D (tabOf c)) :
    CoordEmbedding b c where
  hom := (tableEquiv b c hb hc ht).toAlgHom
  crd_hom a i := by
    change crd c (tableEquiv b c hb hc ht a) i = _
    rw [tableEquiv, crd_tabEquiv]
    unfold crd
    split_ifs <;> rfl

/-- The quotient embedding uses the first coordinates. -/
noncomputable def ofAdjoin [Fact p.Prime] {f : K[X]} (hf : f.Monic) [Fact (Irreducible f)]
    {n : ℕ} (hn : f.natDegree = n) (hpos : 0 < n)
    (c : Module.Basis (Fin (n * D)) (ZMod p) L) (hc : bv c 0 = 1) (hb : bv b 0 = 1)
    (ht : tabEnc p (n * D) (tabOf (towB b hf hn)) = tabEnc p (n * D) (tabOf c)) :
    CoordEmbedding b c :=
  let e := tableEquiv (towB b hf hn) c (bv_towB_zero b hf hn hpos hb (pos_of_bv hb)) hc ht
  { hom := e.toAlgHom.comp (IsScalarTower.toAlgHom (ZMod p) K (AdjoinRoot f))
    crd_hom := fun a i => by
      change crd c (e (algebraMap K (AdjoinRoot f) a)) i = _
      rw [show crd c (e (algebraMap K (AdjoinRoot f) a)) i =
          crd (towB b hf hn) (algebraMap K (AdjoinRoot f) a) i from crd_tabEquiv ..]
      exact crd_towB_algebraMap b hf hn hpos a i }

/-- The image is the subspace supported on the base coordinates. -/
theorem mem_range_iff (e : CoordEmbedding b b') {x : L} :
    x ∈ e.hom.range ↔ ∀ i < M, D ≤ i → crd b' x i = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ i _ hi
    change crd b' (e.hom a) i = 0
    rw [e.crd_hom, ite_eq_right (not_lt.mpr hi)]
  · intro hx
    refine ⟨∑ i ∈ range D, crd b' x i • bv b i, eq_of_crd b' fun i hi => ?_⟩
    change crd b' (e.hom _) i = _
    rw [e.crd_hom]
    split_ifs with h
    · exact crd_sum_smul b _ h
    · exact (hx i hi (not_lt.mp h)).symm

/-- The extension degree is the ratio of the coordinate dimensions. -/
theorem finrank [Fact p.Prime] (e : CoordEmbedding b b') {n : ℕ} (hD : 0 < D) (hM : M = n * D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    Module.finrank K L = n := by
  let : Algebra K L := e.hom.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq
    fun a => (e.hom.commutes a).symm
  have h := Module.finrank_mul_finrank (ZMod p) K L
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b', Fintype.card_fin,
    Fintype.card_fin, hM, Nat.mul_comm n D] at h
  exact Nat.eq_of_mul_eq_mul_left hD h

end CoordEmbedding

/-- Appending zero coordinates to embed a base element in an extension. -/
def liftCoords (p D M : ℕ) (s : List Bool) : List Bool :=
  s ++ List.replicate ((M - D) * p) false

/-- Extending a coordinate column with zeros is polynomial-time. -/
theorem liftCoords_FP {P D M : List Bool → ℕ} {X : List Bool → List Bool}
    (hP : UnaryFn P) (hD : UnaryFn D) (hM : UnaryFn M) (hX : X ∈ FP) :
    (fun q => liftCoords (P q) (D q) (M q) (X q)) ∈ FP :=
  Cobham.appendFn_mem_FP hX (((hM.sub hD).mul hP).replicate_mem_FP false)

private theorem flatMap_zero_coords (p n : ℕ) :
    (List.range n).flatMap (fun _ => ucode p 0) = List.replicate (n * p) false := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.replicate_add]
      simp [ucode]

/-- The base-field embedding is appending zero coordinates on codes. -/
theorem liftCoords_enc (e : CoordEmbedding b b') (hD : D ≤ M) (a : K) :
    liftCoords p D M (eltEnc p b a) = eltEnc p b' (e.hom a) := by
  have hM : D + (M - D) = M := by omega
  unfold liftCoords eltEnc
  have hr : List.range M = List.range (D + (M - D)) := congrArg List.range hM.symm
  rw [← flatMap_zero_coords, hr, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · exact List.flatMap_congr fun i hi => by
      rw [e.crd_hom, ite_eq_left (List.mem_range.mp hi)]
  · exact List.flatMap_congr fun i _ => by
      rw [e.crd_hom, ite_eq_right (by omega), ZMod.val_zero]

/-- A prime-field basis whose first vector is one gives a valid table of its field. -/
theorem validTab_of_basis [Fact p.Prime] (hb : bv b 0 = 1) :
    ValidTab p D (tabEnc p D (tabOf b)) := by
  have hcard : Nat.card K = p ^ D := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  let e := GaloisField.algEquivGaloisField p D hcard
  refine ⟨b.map e.toLinearEquiv, ?_, ?_⟩
  · have h : bv (b.map e.toLinearEquiv) 0 = e (bv b 0) := by unfold bv; split_ifs <;> simp
    rw [h, hb, map_one]
  · unfold tabEnc
    exact List.flatMap_congr fun i _ => by rw [tabOf_map]

/-- Reading the initial coordinates after extension recovers the original code. -/
theorem take_liftCoords {s : List Bool} (hs : s.length = D * p) :
    (liftCoords p D M s).take (D * p) = s := by
  rw [liftCoords, List.take_append_of_le_length hs.ge, List.take_of_length_le hs.le]

end FPFields
