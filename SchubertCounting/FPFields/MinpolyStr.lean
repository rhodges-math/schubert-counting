module

public import SchubertCounting.FPFields.KummerPowers
public import SchubertCounting.FPFields.FixedScalar

/-!
# Reading a minimal polynomial on codes

Compute the powers of the fixed element and solve their dependence over the prime field.
The coefficient blocks of the solution recover the monic minimal polynomial over the
base field.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming Polynomial

/-- The matrix of products of old basis vectors with powers of the chosen element on codes. -/
def powersMatS (p D M l : ℕ) (t x : List Bool) : List Bool :=
  (List.range (M * (l * D))).flatMap fun i => blockOf p
    (tmul p M t (unitS p M ((i % (l * D)) % D)) (tpow p M t x ((i % (l * D)) / D)))
    (i / (l * D))

/-- The matrix of products with powers is polynomial-time. -/
theorem powersMatS_FP {P D M L : List Bool → ℕ} {T X : List Bool → List Bool}
    (hP : UnaryFn P) (hD : UnaryFn D) (hM : UnaryFn M) (hL : UnaryFn L)
    (hT : T ∈ FP) (hX : X ∈ FP) (hp : ∀ q, 0 < P q) :
    (fun q => powersMatS (P q) (D q) (M q) (L q) (T q) (X q)) ∈ FP := by
  have hcols := hL.mul hD
  have hc := hcols.comp pairFst_mem_FP
  have hp' := hP.comp pairFst_mem_FP
  have hm' := hM.comp pairFst_mem_FP
  have ht' := mem_FP_comp pairFst_mem_FP hT
  have hx' := mem_FP_comp pairFst_mem_FP hX
  have hcol := UnaryFn.idx.mod hc
  have hbase := hD.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hM.mul hcols) (blockOf_mem_FP hp'
    (tmul_FP hp' hm' ht' (unitS_FP hp' hm' (hcol.mod hbase))
      (tpow_FP hp' hm' (fun _ => hp _) ht' hx' (hcol.div hbase)))
    (UnaryFn.idx.div hc))

variable (P : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- The monic polynomial from the matrix of the powers and the highest power on codes. -/
noncomputable def minpolyS (z : List Bool) (D M l : ℕ) (t x : List Bool) : List Bool :=
  let v := ((zmodCode P hP fun q => (hF q).out).solveS z M (l * D)
    (powersMatS (P z) D M l t x) (tpow (P z) M t x l)).drop 1
  ((List.range l).flatMap fun j =>
    subS (P z) D (zeroVecS (P z) D) (blockOf (D * P z) v j)) ++ oneVecS (P z) D

/-- The minimal polynomial is obtained in polynomial time. -/
theorem minpolyS_FP {Z T X : List Bool → List Bool} {D M L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hX : X ∈ FP) (hD : UnaryFn D) (hM : UnaryFn M)
    (hL : UnaryFn L) :
    (fun q => minpolyS P hP (Z q) (D q) (M q) (L q) (T q) (X q)) ∈ FP := by
  have hp := hP.comp hZ
  have hpos : ∀ q, 0 < P (Z q) := fun _ => (hF _).out.pos
  let F := zmodCode P hP fun q => (hF q).out
  have hv := drop_mem_FP (F.solveS_FP hZ (powersMatS_FP hp hD hM hL hT hX hpos)
    (tpow_FP hp hM hpos hT hX hL) hM (hL.mul hD)) (UnaryFn.const 1)
  have hneg := subS_FP hp hD pairFst_mem_FP (zeroVecS_FP hp hD pairFst_mem_FP)
    (blockOf_mem_FP ((hD.mul hp).comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hv)
      UnaryFn.idx)
  exact Cobham.appendFn_mem_FP (flatMap_range_mem_FP' hL hneg) (oneVecS_FP hp hD id_mem_FP)

variable {P hP} {z : List Bool} {F : FieldCode} {L : Type*} [Field L]
  [Algebra (ZMod (P z)) (F.K z)] [Algebra (ZMod (P z)) L] {D M l : ℕ}
  {b : Module.Basis (Fin D) (ZMod (P z)) (F.K z)} {c : Module.Basis (Fin M) (ZMod (P z)) L}
  (e : CoordEmbedding b c) (hb : bv b 0 = 1) (hc : bv c 0 = 1) (hD : D ≤ M)

include hb hc hD in
/-- The matrix on codes is the matrix of the old basis times powers. -/
theorem powersMatS_enc (x : L) :
    powersMatS (P z) D M l (tabEnc (P z) M (tabOf c)) (eltEnc (P z) c x) =
      (zmodCode P hP fun q => (hF q).out).matEnc z (powersMat e x) M (l * D) := by
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  refine List.flatMap_congr fun i hi => ?_
  have hd := pos_of_bv hb
  have hm : i / (l * D) < M := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact List.mem_range.mp hi)
  have hidx := Nat.mod_lt (i % (l * D)) hd
  rw [unitS_eq c (hidx.trans_le hD), ← e.hom_bv hD hidx, tpow_enc c (pos_of_bv hc) hc,
    tmul_enc, eltEnc, blockOf_flatMap (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hm]
  rfl

private theorem powerCoeff_vecEnc (v : ℕ → ZMod (P z)) :
    (zmodCode P hP fun q => (hF q).out).vecEnc z v (l * D) =
      (List.range l).flatMap fun j => eltEnc (P z) b (powerCoeff b v j) := by
  unfold FieldCode.vecEnc
  rw [flatMap_range_mul]
  refine List.flatMap_congr fun j _ => List.flatMap_congr fun i hi => ?_
  show ucode (P z) (v (j * D + i)).val = _
  rw [powerCoeff, crd_sum_smul b _ (List.mem_range.mp hi)]

include hb hc hD in
/-- The output of the dependence calculation is the coefficient code of the minimal polynomial. -/
theorem minpolyS_enc (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (x : L) :
    letI : Algebra (F.K z) L := e.hom.toRingHom.toAlgebra
    ∀ (_ : IsIntegral (F.K z) x), (minpoly (F.K z) x).natDegree = l →
      minpolyS P hP z D M l (tabEnc (P z) M (tabOf c)) (eltEnc (P z) c x) =
        polyEnc F z (minpoly (F.K z) x) (l + 1) := by
  let : Algebra (F.K z) L := e.hom.toRingHom.toAlgebra
  intro hx hl
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  let f := minpoly (F.K z) x
  let A := powersMat e x
  let y := crd c (x ^ l)
  let n := l * D
  let R := gjRun M (n + 1) (augMat A y n)
  let r := rowStart R M (n + 1)
  let v := solveVec R n r
  let F₀ := zmodCode P hP fun q => (hF q).out
  have ha : powersMatS (P z) D M l (tabEnc (P z) M (tabOf c)) (eltEnc (P z) c x) =
      F₀.matEnc z A M n := powersMatS_enc (hP := hP) e hb hc hD x
  have hy : tpow (P z) M (tabEnc (P z) M (tabOf c)) (eltEnc (P z) c x) l =
      F₀.vecEnc z y M := tpow_enc c (pos_of_bv hc) hc x l
  have hsolves : ∃ s, Solves A M n s y := by
    let u := fun j => -f.coeff j
    refine ⟨fun i => crd b (u (i / D)) (i % D), (powersMat_solves_iff e).mpr ?_⟩
    simp_rw [powerCoeff_crd]
    exact (pow_eq_minpoly_sum hx hl).symm
  obtain ⟨r₀, pc, hE⟩ := echInv_gjRun (augMat A y n) M (n + 1)
  have hr : r = r₀ := rowStart_eq hE
  have hE' : EchInv R M (n + 1) r pc := hr.symm ▸ hE
  have hfree : pivAt R (n + 1) r n = r := by
    refine le_antisymm firstIdx_le (le_of_not_gt fun hn => ?_)
    obtain ⟨s, hs⟩ := hsolves
    exact not_solves hE' hn s hs
  have hv : Solves A M n v y := solves_solveVec hE' hfree
  have hcoeff {j : ℕ} (hj : j < l) : -powerCoeff b v j = f.coeff j :=
    coeff_eq_of_power_sum hx hl ((powersMat_solves_iff e).mp hv) hj
  have hsol : (F₀.solveS z M n (F₀.matEnc z A M n) (F₀.vecEnc z y M)).drop 1 =
      F₀.vecEnc z v n :=
    (congrArg (List.drop 1) (F₀.solveS_enc (z := z) A y M n)).trans (List.drop_left' rfl)
  have hlast : f.coeff l = 1 := hl ▸ (minpoly.monic hx).coeff_natDegree
  let u := (F₀.solveS z M n (powersMatS (P z) D M l (tabEnc (P z) M (tabOf c))
    (eltEnc (P z) c x)) (tpow (P z) M (tabEnc (P z) M (tabOf c)) (eltEnc (P z) c x) l)).drop 1
  have hu : u = F₀.vecEnc z v n := by
    unfold u
    rw [ha, hy]
    exact hsol
  have hread : F₀.vecEnc z v n =
      (List.range l).flatMap fun j => eltEnc (P z) b (powerCoeff b v j) :=
    powerCoeff_vecEnc (z := z) (hP := hP) v
  change ((List.range l).flatMap fun j =>
    subS (P z) D (zeroVecS (P z) D) (blockOf (D * P z) u j)) ++ oneVecS (P z) D = _
  rw [hu, hread, polyEnc_eq b henc, List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [blockOf_flatMap (fun _ => length_eltEnc b _) _ _ hj', zeroVecS_eltEnc b, subS_eltEnc,
      zero_sub, hcoeff hj']
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hlast, oneVecS_eltEnc b (pos_of_bv hb) hb]

end FPFields
