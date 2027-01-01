module

public import SchubertCounting.FPFields.FactorStr
public import SchubertCounting.FPFields.FactorMath
public import SchubertCounting.FPFields.RobCode

/-!
# Correctness of the irreducible factor algorithm

Let the coded field `K` have an `𝔽_p`-basis `b` with `b₀ = 1` such that codes are coordinates
in `b` and `TK z` is the code of the structure constants of `b`. For a
monic squarefree `f` of degree `1 ≤ n ≤ N` over `K`:
* `FPFields.facStep_spec`: one step returns the code of a monic factor `g` of `f` of positive
  degree, with `g = f` if `f` is irreducible and `deg g < deg f` otherwise;
* `FPFields.facRun_spec`: **after `N` steps the code is that of a monic irreducible factor of
  `f`.**
-/

@[expose] public section

namespace FPFields

open Polynomial Complexity LinearProgramming FPLinearAlgebra

/-- The representative of an element of `K[X]/(f)` has degree below `deg f`. -/
theorem natDegree_rep {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) (hpos : 0 < f.natDegree)
    (a : AdjoinRoot f) : (AdjoinRoot.modByMonicHom hf a).natDegree < f.natDegree := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt q hf fun h => by rw [h, natDegree_one] at hpos; omega

/-- Codes of polynomials are codes of coordinates. -/
theorem polyEnc_eq {F : FieldCode} {p : ℕ} {z : List Bool} [Algebra (ZMod p) (F.K z)] {D : ℕ}
    (b : Module.Basis (Fin D) (ZMod p) (F.K z)) (henc : ∀ a, F.enc z a = eltEnc p b a)
    (g : (F.K z)[X]) (n : ℕ) :
    polyEnc F z g n = (List.range n).flatMap fun s => eltEnc p b (g.coeff s) :=
  List.flatMap_congr fun _ _ => henc _

section Generic

variable {F : FieldCode} {P Dd : List Bool → ℕ} {TK : List Bool → List Bool} {hP : UnaryFn P}
  [hF : ∀ z, Fact (P z).Prime] (z : List Bool) [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (Dd z)) (ZMod (P z)) (F.K z))
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (htab : TK z = tabEnc (P z) (Dd z) (tabOf b))
  (h1 : bv b 0 = 1)

include henc h1 in
/-- The code of a constant `j mod p`. -/
theorem constS_enc (j : ℕ) :
    constS (P z) (Dd z) j = F.enc z (algebraMap (ZMod (P z)) (F.K z) (j : ZMod (P z))) := by
  have hN := pos_of_bv h1
  rw [henc]
  refine List.flatMap_congr fun i _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, crd_smul, crd_one_of _ hN h1]
  split_ifs
  · rw [mul_one, ZMod.val_natCast]
  · rw [mul_zero, ZMod.val_zero]

variable {N : ℕ} {f : (F.K z)[X]} (hf : f.Monic) (hpos : 0 < f.natDegree)
  (hle : f.natDegree ≤ N)
include hf hpos

include hle henc htab h1 in
/-- **The kernel basis of the step** is the code of the kernel basis of `FPFields.fixA`. -/
theorem facKer_enc :
    facKer F P Dd TK hP z f.natDegree (polyEnc F z f (N + 1)) =
      (zmodCode P hP fun z => (hF z).out).matEnc z
        (kerB (K := ZMod (P z)) (fixA b hf rfl) (f.natDegree * Dd z))
        (f.natDegree * Dd z) (f.natDegree * Dd z) := by
  have hD0 := pos_of_bv h1
  have htake : (polyEnc F z f (N + 1)).take ((f.natDegree + 1) * F.w z) =
      polyEnc F z f (f.natDegree + 1) := take_polyEnc f (by omega)
  have hpm : (fun m => powModS F z f.natDegree m
      ((polyEnc F z f (N + 1)).take ((f.natDegree + 1) * F.w z))) = fun m =>
        (List.range f.natDegree).flatMap fun s => eltEnc (P z) b ((X ^ m %ₘ f).coeff s) := by
    funext m
    rw [htake, powModS_enc m hf rfl, polyEnc_eq b henc]
  unfold facKer
  rw [hpm, htab, extTab_enc b hf rfl,
    fixMat_enc (towB b hf rfl) (Nat.mul_pos hpos hD0) (bv_towB_zero b hf rfl hpos h1 hD0) 1]
  exact (zmodCode P hP fun z => (hF z).out).kerS_matEnc (fixA b hf rfl) _ _

omit hpos in
include henc in
/-- **The picked row** is the code of the representative of the picked fixed element. -/
theorem facRow_enc (KM : ℕ → ℕ → ZMod (P z)) {r : ℕ} (hr : r < f.natDegree * Dd z) :
    blockOf (f.natDegree * Dd z * P z) ((zmodCode P hP fun z => (hF z).out).matEnc z KM
      (f.natDegree * Dd z) (f.natDegree * Dd z)) r =
      polyEnc F z (AdjoinRoot.modByMonicHom hf (eltOf b hf rfl (KM r))) f.natDegree := by
  refine (blockOf_matEnc_row (zmodCode P hP fun z => (hF z).out) z KM hr).trans ?_
  have hv : (zmodCode P hP fun z => (hF z).out).vecEnc z (KM r) (f.natDegree * Dd z) =
      eltEnc (P z) (towB b hf rfl) (eltOf b hf rfl (KM r)) := by
    refine List.flatMap_congr fun c hc => ?_
    show ucode (P z) (KM r c).val = _
    rw [eltOf, crd_sum_smul _ _ (List.mem_range.mp hc)]
  rw [hv, eltEnc_towB, polyEnc_eq b henc]
  refine List.flatMap_congr fun j hj => ?_
  rw [crd_powB, ite_eq_left (List.mem_range.mp hj)]

include hle henc h1 in
/-- **The candidate factors on codes**: the gcd of `rep(a) - j` and `f`. -/
theorem facCand_enc (KM : ℕ → ℕ → ZMod (P z)) {r : ℕ} (hr : r < f.natDegree * Dd z)
    (j : ℕ) :
    facCand F P Dd z N f.natDegree (polyEnc F z f (N + 1))
      ((zmodCode P hP fun z => (hF z).out).matEnc z KM (f.natDegree * Dd z)
        (f.natDegree * Dd z)) r j =
      polyEnc F z (normalize (EuclideanDomain.gcd (AdjoinRoot.modByMonicHom hf
        (eltOf b hf rfl (KM r)) - C (algebraMap (ZMod (P z)) (F.K z) (j : ZMod (P z)))) f))
        (N + 1) := by
  have hg := natDegree_rep hf hpos (eltOf b hf rfl (KM r))
  unfold facCand
  rw [facRow_enc z b henc hf KM hr,
    ← polyEnc_pad _ (by omega : f.natDegree ≤ N + 1) (Or.inl hg), constS_enc z b henc h1 j,
    subCS_polyEnc _ _ (by omega)]
  refine gcdS_enc ?_ (by omega)
  refine (natDegree_sub_le _ _).trans_lt ?_
  rw [natDegree_C, max_eq_left (Nat.zero_le _)]
  omega

include hle henc htab h1 in
/-- **One step of the factor algorithm** returns the code of a monic factor `g` of positive
degree, with `g = f` if `f` is irreducible and `deg g < deg f` otherwise. -/
theorem facStep_spec (hsq : Squarefree f) : ∃ g : (F.K z)[X], g.Monic ∧ g ∣ f ∧
    0 < g.natDegree ∧ (Irreducible f → g = f) ∧
    (¬ Irreducible f → g.natDegree < f.natDegree) ∧
    facStep F P Dd TK hP z N (polyEnc F z f (N + 1)) = polyEnc F z g (N + 1) := by
  have hD0 := pos_of_bv h1
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  have hlen : ∀ g : (F.K z)[X], (polyEnc F z g (N + 1)).length = (N + 1) * F.w z :=
    fun g => by rw [polyEnc, FieldCode.length_vecEnc]
  have hdeg : degS F z (N + 1) (polyEnc F z f (N + 1)) = f.natDegree :=
    degS_polyEnc f (by omega)
  have hpick : pickS (P z) (f.natDegree * Dd z) 1 (facKer F P Dd TK hP z f.natDegree
      (polyEnc F z f (N + 1))) = pickRow (kerB (fixA b hf rfl) (f.natDegree * Dd z))
        (f.natDegree * Dd z) 1 := by
    rw [facKer_enc z b henc htab h1 hf hpos hle, pickS_matEnc]
  unfold facStep
  rw [hdeg, hpick, facKer_enc z b henc htab h1 hf hpos hle]
  by_cases hirr : Irreducible f
  · refine ⟨f, hf, dvd_refl f, hpos, fun _ => rfl, fun h => absurd hirr h, ?_⟩
    rw [pick_of_irreducible b hf rfl hpos h1 hD0 hirr]
    split_ifs <;> first | exact fitTo_of_length (hlen f) | exact absurd rfl ‹_›
  have hn2 : ¬ f.natDegree ≤ 1 := fun h => hirr (irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast (by omega : f.natDegree = 1)))
  have hpk : pickRow (kerB (fixA b hf rfl) (f.natDegree * Dd z)) (f.natDegree * Dd z) 1 <
      f.natDegree * Dd z := lt_of_le_of_ne firstIdx_le fun h =>
    hirr (irreducible_of_pick b hf rfl hpos h1 hD0 hsq h)
  obtain ⟨sj, hs1, hs2⟩ := split_of_pick b hf rfl hpos h1 hD0 hpk
  obtain ⟨cand, hcd⟩ : ∃ cand : ℕ → (F.K z)[X], ∀ j, cand j =
      normalize (EuclideanDomain.gcd (AdjoinRoot.modByMonicHom hf (eltOf b hf rfl
        (kerB (fixA b hf rfl) (f.natDegree * Dd z) (pickRow (kerB (fixA b hf rfl)
          (f.natDegree * Dd z)) (f.natDegree * Dd z) 1))) -
        C (algebraMap (ZMod (P z)) (F.K z) (j : ZMod (P z)))) f) := ⟨_, fun _ => rfl⟩
  have hc : ∀ j, facCand F P Dd z N f.natDegree (polyEnc F z f (N + 1))
      ((zmodCode P hP fun z => (hF z).out).matEnc z
        (kerB (K := ZMod (P z)) (fixA b hf rfl) (f.natDegree * Dd z))
        (f.natDegree * Dd z) (f.natDegree * Dd z))
      (pickRow (kerB (fixA b hf rfl) (f.natDegree * Dd z)) (f.natDegree * Dd z) 1) j =
      polyEnc F z (cand j) (N + 1) := fun j => by
    rw [hcd]; exact facCand_enc z b henc h1 hf hpos hle _ hpk j
  have hcdvd : ∀ j, cand j ∣ f := fun j => by
    rw [hcd]; exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hcne : ∀ j, EuclideanDomain.gcd (AdjoinRoot.modByMonicHom hf (eltOf b hf rfl
        (kerB (fixA b hf rfl) (f.natDegree * Dd z) (pickRow (kerB (fixA b hf rfl)
          (f.natDegree * Dd z)) (f.natDegree * Dd z) 1))) -
        C (algebraMap (ZMod (P z)) (F.K z) (j : ZMod (P z)))) f ≠ 0 := fun j h =>
    hf.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  have hdegc : ∀ j, degS F z (N + 1) (polyEnc F z (cand j) (N + 1)) = (cand j).natDegree :=
    fun j => degS_polyEnc _ ((natDegree_le_of_dvd (hcdvd j) hf.ne_zero).trans_lt (by omega))
  have hsh := firstIdx_congr (n := P z) (p := fun j => 0 < degS F z (N + 1) (facCand F P Dd z
      N f.natDegree (polyEnc F z f (N + 1)) ((zmodCode P hP fun z => (hF z).out).matEnc z
        (kerB (K := ZMod (P z)) (fixA b hf rfl) (f.natDegree * Dd z))
        (f.natDegree * Dd z) (f.natDegree * Dd z))
        (pickRow (kerB (fixA b hf rfl) (f.natDegree * Dd z)) (f.natDegree * Dd z) 1) j) ∧
      degS F z (N + 1) (facCand F P Dd z N f.natDegree (polyEnc F z f (N + 1))
        ((zmodCode P hP fun z => (hF z).out).matEnc z
          (kerB (K := ZMod (P z)) (fixA b hf rfl) (f.natDegree * Dd z))
          (f.natDegree * Dd z) (f.natDegree * Dd z))
        (pickRow (kerB (fixA b hf rfl) (f.natDegree * Dd z)) (f.natDegree * Dd z) 1) j) <
        f.natDegree)
    (q := fun j => 0 < (cand j).natDegree ∧ (cand j).natDegree < f.natDegree)
    fun j _ => by rw [hc j, hdegc j]
  have hlt : firstIdx (fun j => 0 < (cand j).natDegree ∧ (cand j).natDegree < f.natDegree)
      (P z) < P z := firstIdx_lt_iff.mpr ⟨sj.val, ZMod.val_lt sj, by
        rw [hcd, ZMod.natCast_zmod_val]; exact ⟨hs1, hs2⟩⟩
  have hspec := firstIdx_spec hlt
  refine ⟨cand _, by rw [hcd]; exact monic_normalize (hcne _), hcdvd _, hspec.1,
    fun h => absurd h hirr, fun _ => hspec.2, ?_⟩
  rw [ite_eq_right hn2, ite_eq_right hpk.ne]
  unfold facShift
  rw [hsh, hc]
  exact fitTo_of_length (hlen _)

include hle henc htab h1 in
/-- The state of the factor algorithm after `k` steps. -/
theorem facLoop_spec (hsq : Squarefree f) (k : ℕ) : ∃ g : (F.K z)[X], g.Monic ∧ g ∣ f ∧
    0 < g.natDegree ∧ (Irreducible g ∨ g.natDegree + k ≤ f.natDegree) ∧
    loopN (fun _ s => facStep F P Dd TK hP z N s) k (polyEnc F z f (N + 1)) =
      polyEnc F z g (N + 1) := by
  induction k with
  | zero => exact ⟨f, hf, dvd_refl f, hpos, Or.inr (by omega), rfl⟩
  | succ k ih =>
    obtain ⟨g, hg, hgf, hgpos, hor, hrun⟩ := ih
    have hgle : g.natDegree ≤ N := (natDegree_le_of_dvd hgf hf.ne_zero).trans hle
    obtain ⟨g', hg', hg'g, hg'pos, hirr, hred, hstep⟩ :=
      facStep_spec z b henc htab h1 hg hgpos hgle (Squarefree.squarefree_of_dvd hgf hsq)
    refine ⟨g', hg', hg'g.trans hgf, hg'pos, ?_, by rw [loopN_succ, hrun]; exact hstep⟩
    by_cases hi : Irreducible g
    · rw [hirr hi]; exact Or.inl hi
    · have := hred hi
      rcases hor with h | h
      · exact absurd h hi
      · exact Or.inr (by omega)

include hle henc htab h1 in
/-- **The factor algorithm returns the code of a monic irreducible factor** of a monic
squarefree `f` with `1 ≤ deg f ≤ N`. -/
theorem facRun_spec (hsq : Squarefree f) : ∃ g : (F.K z)[X], g.Monic ∧ Irreducible g ∧
    g ∣ f ∧ facRun F P Dd TK hP z N (polyEnc F z f (N + 1)) = polyEnc F z g (N + 1) := by
  obtain ⟨g, hg, hgf, hgpos, hor, hrun⟩ := facLoop_spec z b henc htab h1 hf hpos hle hsq N
  refine ⟨g, hg, hor.resolve_right (by omega), hgf, ?_⟩
  unfold facRun
  rw [fitTo_of_length (by rw [polyEnc, FieldCode.length_vecEnc])]
  exact hrun

end Generic

/-! ### Fields given by structure constants -/

section Tab

variable {P Dd : List Bool → ℕ} {TK : List Bool → List Bool} [hF : ∀ z, Fact (P z).Prime]
  {hDp : ∀ z, 0 < Dd z} {hP : UnaryFn P} {hD : UnaryFn Dd} {hT : TK ∈ FP}

/-- The fields of `FPFields.robCode` as algebras over `𝔽_p`. -/
noncomputable instance robAlgebra (z : List Bool) :
    Algebra (ZMod (P z)) ((robCode P Dd TK hDp hP hD hT).K z) :=
  inferInstanceAs (Algebra (ZMod (P z)) (GaloisField (P z) (robDeg P Dd TK z)))

end Tab

end FPFields
