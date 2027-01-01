module

public import SchubertCounting.FPFields.KummerMath
public import SchubertCounting.FPFields.ArtinSchreierStr

/-!
# Taking prime-order roots in a coded finite field

Factor the binomial and read the root of a linear factor. In the presence of a primitive root
of unity, the degree of the factor decides if a root exists. When the order of the current
element is divisible by the prime, each successful step multiplies its order by that prime.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming Polynomial

/-- Coefficients of the binomial with leading term of degree `l` and constant term `-c`. -/
def binomS (F : FieldCode) (z : List Bool) (l : ℕ) (c : List Bool) : List Bool :=
  subCS F z (FPPolynomials.monoP F z (l + 1) l (F.one z)) c

/-- A binomial from an encoded constant is the code of the corresponding polynomial. -/
theorem binomS_enc {F : FieldCode} {z : List Bool} (l : ℕ) (c : F.K z) :
    binomS F z l (F.enc z c) = polyEnc F z (X ^ l - C c) (l + 1) := by
  unfold binomS
  rw [F.one_eq, FPPolynomials.monoP_poly, C_1, one_mul]
  exact subCS_polyEnc (X ^ l) c (Nat.succ_pos l)

/-- The binomial coefficient code is polynomial-time. -/
theorem binomS_FP {F : FieldCode} {Z S : List Bool → List Bool} {L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hL : UnaryFn L) (hS : S ∈ FP) :
    (fun q => binomS F (Z q) (L q) (S q)) ∈ FP :=
  subCS_FP hZ (FPPolynomials.monoP_FP F hZ (hL.add (UnaryFn.const 1)) hL
    (F.one_FP' hZ)) hS

section Loop

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- Take a root of a binomial by factoring, keeping the element if the factor is nonlinear. -/
noncomputable def rootStepS (z : List Bool) (l : ℕ) (c : List Bool) : List Bool :=
  let g := facRun F P D T hP z l (binomS F z l c)
  fitTo (F.w z) (if degS F z (l + 1) g = 1 then F.sub z (F.zero z) (blockOf (F.w z) g 0)
    else c)

/-- Iterate the root search in a fixed field. -/
noncomputable def rootRunS (z : List Bool) (l k : ℕ) (c : List Bool) : List Bool :=
  loopN (fun _ => rootStepS F P D T hP z l) k (fitTo (F.w z) c)

variable {F P D T hP} {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))
  {l : ℕ} (hl : l.Prime) (hl0 : (l : F.K z) ≠ 0) {ζ : F.K z} (hζ : IsPrimitiveRoot ζ l)

include h1 henc ht hl hl0 hζ in
/-- The root step reads a root if one exists, and otherwise keeps the element. -/
theorem rootStepS_spec {c : F.K z} (hc : c ≠ 0) :
    ∃ r : F.K z, rootStepS F P D T hP z l (F.enc z c) = F.enc z r ∧
      ((∃ a : F.K z, a ^ l = c) → r ^ l = c) ∧ ((∀ a : F.K z, a ^ l ≠ c) → r = c) := by
  let f : (F.K z)[X] := X ^ l - C c
  have hfm : f.Monic := monic_X_pow_sub_C c hl.ne_zero
  have hfd : f.natDegree = l := natDegree_X_pow_sub_C _
  have hsq : Squarefree f := (separable_X_pow_sub_C c hl0 hc).squarefree
  obtain ⟨g, hgm, hgi, hgd, hg⟩ := facRun_spec (F := F) (P := P) (Dd := D) (TK := T)
    (hP := hP) z b henc ht h1 hfm (hfd.symm ▸ hl.pos) hfd.le hsq
  have hgle := natDegree_le_of_dvd hgd hfm.ne_zero
  rw [hfd] at hgle
  unfold rootStepS
  rw [binomS_enc, hg]
  dsimp only
  rw [degS_polyEnc _ (by omega)]
  by_cases hg1 : g.natDegree = 1
  · have hr := pow_root_of_linear hgm hg1 hgd
    refine ⟨-g.coeff 0, ?_, fun _ => hr, fun h => absurd hr (h _)⟩
    rw [ite_eq_left hg1, F.zero_eq, blockOf_polyEnc _ (Nat.succ_pos l), F.sub_enc,
      zero_sub, fitTo_of_length (F.length_enc _ _)]
  · refine ⟨c, ?_, fun h => ?_, fun _ => rfl⟩
    · rw [ite_eq_right hg1, fitTo_of_length (F.length_enc _ _)]
    · obtain ⟨a, ha⟩ := h
      exact (hg1 (natDegree_factor_of_root hl.pos hζ ha hgi hgd)).elim

include h1 henc ht hl hl0 hζ in
/-- Until the search stops, each step adds a factor of `l` to the order. -/
theorem rootRunS_order {c : F.K z} (hc : c ≠ 0) (hdvd : l ∣ orderOf c) (k : ℕ) :
    ∃ r : F.K z, r ≠ 0 ∧ rootRunS F P D T hP z l k (F.enc z c) = F.enc z r ∧
      ((∀ a : F.K z, a ^ l ≠ r) ∨ l ^ (k + 1) ∣ orderOf r) := by
  classical
  induction k with
  | zero =>
      exact ⟨c, hc, fitTo_of_length (F.length_enc _ _), Or.inr (by simpa using hdvd)⟩
  | succ k ih =>
      obtain ⟨r, hr, hrun, htest⟩ := ih
      obtain ⟨s, hs, hroot, hkeep⟩ := rootStepS_spec b h1 henc ht hl hl0 hζ hr
      have hnext : rootRunS F P D T hP z l (k + 1) (F.enc z c) = F.enc z s := by
        rw [rootRunS, loopN_succ, ← rootRunS, hrun, hs]
      by_cases h : ∃ a : F.K z, a ^ l = r
      · have hp := hroot h
        have hsn : s ≠ 0 := by
          intro h0
          rw [h0, zero_pow hl.ne_zero] at hp
          exact hr hp.symm
        have hd := htest.resolve_left (fun hno => by obtain ⟨a, ha⟩ := h; exact hno a ha)
        have hod := orderOf_of_pow hl hp ((dvd_pow_self l (Nat.succ_ne_zero k)).trans hd)
        refine ⟨s, hsn, hnext, Or.inr ?_⟩
        rw [hod, pow_succ']
        exact Nat.mul_dvd_mul_left _ hd
      · have hno : ∀ a : F.K z, a ^ l ≠ r := fun a ha => h ⟨a, ha⟩
        rw [hkeep hno] at hnext
        exact ⟨r, hr, hnext, Or.inl hno⟩

include h1 henc ht hl hl0 hζ in
/-- After `p D` steps a nonzero element without an `l`-th root has been found. -/
theorem rootRunS_no_root {c : F.K z} (hc : c ≠ 0) (hdvd : l ∣ orderOf c) :
    ∃ r : F.K z, r ≠ 0 ∧ (∀ a : F.K z, a ^ l ≠ r) ∧
      rootRunS F P D T hP z l (P z * D z) (F.enc z c) = F.enc z r := by
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  obtain ⟨r, hr, hrun, htest⟩ := rootRunS_order b h1 henc ht hl hl0 hζ hc hdvd (P z * D z)
  refine ⟨r, hr, htest.resolve_right ?_, hrun⟩
  intro h
  have hp : P z ^ D z ≤ 2 ^ (P z * D z) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (show P z < 2 ^ P z from Nat.lt_two_pow_self).le _
  have hpos : 0 < orderOf r := Nat.pos_of_ne_zero (mt orderOf_eq_zero_iff_eq_zero.mp hr)
  have hcard := card_eq_pow_basis b
  have hlt : P z ^ D z < orderOf r :=
    hp.trans_lt ((Nat.pow_le_pow_left hl.two_le _).trans_lt
      ((Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self _)).trans_le (Nat.le_of_dvd hpos h)))
  exact (hlt.not_ge (hcard ▸ orderOf_le_card_univ (x := r)))

end Loop

section Complexity

variable {F : FieldCode} {P D L K : List Bool → ℕ} {T Z X : List Bool → List Bool}
  {hP : UnaryFn P} [hF : ∀ z, Fact (P z).Prime]

/-- One root search is polynomial-time. -/
theorem rootStepS_FP (hD : UnaryFn D) (hT : T ∈ FP) (hZ : Z ∈ FP) (hL : UnaryFn L)
    (hX : X ∈ FP) :
    (fun q => rootStepS F P D T hP (Z q) (L q) (X q)) ∈ FP := by
  have hfact := facRun_FP (F := F) (hP := hP) hD hT hZ (binomS_FP (F := F) hZ hL hX) hL
  have hw := F.w_unary.comp hZ
  exact fitTo_mem_FP hw (FPPred.ite_mem_FP
    (FPPred.eq (degS_unary (F := F) hZ hfact (hL.add (UnaryFn.const 1))) (UnaryFn.const 1))
    (F.sub_FP hZ (F.zero_FP' hZ) (blockOf_mem_FP hw hfact (UnaryFn.const 0))) hX)

/-- Iterated root search with a polynomial-time number of steps is polynomial-time. -/
theorem rootRunS_FP (hD : UnaryFn D) (hT : T ∈ FP) (hZ : Z ∈ FP) (hL : UnaryFn L)
    (hK : UnaryFn K) (hX : X ∈ FP) :
    (fun q => rootRunS F P D T hP (Z q) (L q) (K q) (X q)) ∈ FP :=
  loopN_mem_FP (step := fun q _ r => rootStepS F P D T hP (Z q) (L q) r)
    (rootStepS_FP hD hT (mem_FP_comp ctx₂_mem_FP hZ) (hL.comp ctx₂_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (fitTo_mem_FP (F.w_unary.comp hZ) hX) hK (F.w_unary.comp hZ)
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

end Complexity

end FPFields
