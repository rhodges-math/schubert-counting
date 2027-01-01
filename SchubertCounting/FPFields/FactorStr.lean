module

public import SchubertCounting.FPFields.FixSpace
public import SchubertCounting.FPFields.PolyCode

/-!
# The irreducible factor algorithm on codes

The field `K` is given by structure constants (`FPFields.tabCode`), and a polynomial over `K` by
the codes of its coefficients, `N + 1` slots. One step (`FPFields.facStep`) on the code of a
monic `f` of degree `n`:
* if `n ≤ 1`, keep `f`;
* compute the structure constants of `K[X]/(f)` (`FPFields.extTab`, from the remainders
  `X^m mod f`), the matrix of `x ↦ x^p - x` (`FPFields.fixMat`) and its kernel basis over `𝔽_p`
  (`FPFields.facKer`);
* if no free row has a nonzero coordinate outside the prime field (`FPFields.pickS`), keep `f`;
* otherwise, with the picked fixed element `a`, take the first `j < p` for which the monic gcd of
  `rep(a) - j` and `f` has degree strictly between `0` and `n` (`FPFields.facShift`), and replace
  `f` by this gcd (`FPFields.facCand`).
`FPFields.facRun` runs `N` steps. Everything is polynomial-time (`FPFields.facRun_FP`).
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra

/-- The code of the constant `s mod p` in a field given by structure constants. -/
def constS (p D s : ℕ) : List Bool :=
  (List.range D).flatMap fun i => ucode p (if i = 0 then s % p else 0)

variable (F : FieldCode) (P Dd : List Bool → ℕ)
  (TK : List Bool → List Bool) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- The kernel basis of `x ↦ x^p - x` on `K[X]/(f)`, `f` of degree `n` with code `s`. -/
noncomputable def facKer (z : List Bool) (n : ℕ) (s : List Bool) : List Bool :=
  (zmodCode P hP fun z => (hF z).out).kerS z (n * Dd z) (n * Dd z)
    (fixMat (P z) (n * Dd z) (extTab (P z) (Dd z) n (TK z)
      (fun m => powModS F z n m (s.take ((n + 1) * F.w z)))) 1)

/-- The candidate factor for the shift `j`: the gcd of `rep(a) - j` and `f`. -/
noncomputable def facCand (z : List Bool) (N n : ℕ) (s ks : List Bool) (r j : ℕ) : List Bool :=
  gcdS F z (N + 1) (subCS F z (blockOf (n * Dd z * P z) ks r ++
    (List.range (N + 1 - n)).flatMap fun _ => F.zero z) (constS (P z) (Dd z) j)) s

/-- The first shift giving a proper factor. -/
noncomputable def facShift (z : List Bool) (N n : ℕ) (s ks : List Bool) (r : ℕ) : ℕ :=
  firstIdx (fun j => 0 < degS F z (N + 1) (facCand F P Dd z N n s ks r j) ∧
    degS F z (N + 1) (facCand F P Dd z N n s ks r j) < n) (P z)

/-- **One step of the factor algorithm** on the code `s` (`N + 1` slots). -/
noncomputable def facStep (z : List Bool) (N : ℕ) (s : List Bool) : List Bool :=
  fitTo ((N + 1) * F.w z)
    (if degS F z (N + 1) s ≤ 1 then s else
      if pickS (P z) (degS F z (N + 1) s * Dd z) 1
          (facKer F P Dd TK hP z (degS F z (N + 1) s) s) = degS F z (N + 1) s * Dd z then s
      else facCand F P Dd z N (degS F z (N + 1) s) s
        (facKer F P Dd TK hP z (degS F z (N + 1) s) s)
        (pickS (P z) (degS F z (N + 1) s * Dd z) 1
          (facKer F P Dd TK hP z (degS F z (N + 1) s) s))
        (facShift F P Dd z N (degS F z (N + 1) s) s
          (facKer F P Dd TK hP z (degS F z (N + 1) s) s)
          (pickS (P z) (degS F z (N + 1) s * Dd z) 1
            (facKer F P Dd TK hP z (degS F z (N + 1) s) s))))

/-- **The factor algorithm**: `N` steps from the code `s₀`. -/
noncomputable def facRun (z : List Bool) (N : ℕ) (s₀ : List Bool) : List Bool :=
  loopN (fun _ s => facStep F P Dd TK hP z N s) N (fitTo ((N + 1) * F.w z) s₀)

/-! ### Polynomial time -/

/-- Codes of basis vectors are polynomial-time. -/
theorem unitS_FP {Pp Mm C : List Bool → ℕ} (hPp : UnaryFn Pp) (hMm : UnaryFn Mm) (hC : UnaryFn C) :
    (fun q => unitS (Pp q) (Mm q) (C q)) ∈ FP :=
  flatMap_range_mem_FP' hMm (ucode_FP (hPp.comp pairFst_mem_FP) (UnaryFn.ite
    (FPPred.eq UnaryFn.idx (hC.comp pairFst_mem_FP))
    ((UnaryFn.const 1).mod (hPp.comp pairFst_mem_FP)) (UnaryFn.const 0)))

/-- Codes of constants are polynomial-time. -/
theorem constS_FP {Pp Mm C : List Bool → ℕ} (hPp : UnaryFn Pp) (hMm : UnaryFn Mm) (hC : UnaryFn C) :
    (fun q => constS (Pp q) (Mm q) (C q)) ∈ FP :=
  flatMap_range_mem_FP' hMm (ucode_FP (hPp.comp pairFst_mem_FP) (UnaryFn.ite
    (FPPred.eq UnaryFn.idx (UnaryFn.const 0))
    ((hC.comp pairFst_mem_FP).mod (hPp.comp pairFst_mem_FP)) (UnaryFn.const 0)))

/-- The matrix of `x ↦ x^{p^k} - x` on codes is polynomial-time. -/
theorem fixMat_FP {Pp Mm Kk : List Bool → ℕ} {T : List Bool → List Bool} (hPp : UnaryFn Pp)
    (hMm : UnaryFn Mm) (hKk : UnaryFn Kk) (hT : T ∈ FP) (hpos : ∀ q, 0 < Pp q) :
    (fun q => fixMat (Pp q) (Mm q) (T q) (Kk q)) ∈ FP := by
  have hp1 := hPp.comp pairFst_mem_FP
  have hm1 := hMm.comp pairFst_mem_FP
  have hu := unitS_FP hp1 hm1 (UnaryFn.idx.mod hm1)
  exact flatMap_range_mem_FP' (hMm.mul hMm) (blockOf_mem_FP hp1 (subS_FP hp1 hm1 id_mem_FP
    (tfrob_FP hp1 hm1 (fun _ => hpos _) (mem_FP_comp pairFst_mem_FP hT) hu
      (hKk.comp pairFst_mem_FP)) hu) (UnaryFn.idx.div hm1))

/-- The picked row on codes is a polynomial-time number. -/
theorem pickS_unary {Pp Mm B : List Bool → ℕ} {KS : List Bool → List Bool} (hPp : UnaryFn Pp)
    (hMm : UnaryFn Mm) (hB : UnaryFn B) (hK : KS ∈ FP) :
    UnaryFn fun q => pickS (Pp q) (Mm q) (B q) (KS q) := by
  have c1 : (fun y : List Bool => pairFst y) ∈ FP := pairFst_mem_FP
  have c2 := ctx₂_mem_FP
  have hd := (FPPred.eq (uval_unary (blockOf_mem_FP (hPp.comp c1) (mem_FP_comp c1 hK)
    ((UnaryFn.idx.mul (hMm.comp c1)).add UnaryFn.idx))) (UnaryFn.const 0)).not
  have hin := (FPPred.le (hB.comp c2) UnaryFn.idx).and (FPPred.eq (uval_unary (blockOf_mem_FP
    (hPp.comp c2) (mem_FP_comp c2 hK) ((UnaryFn.idxOuter.mul (hMm.comp c2)).add UnaryFn.idx)))
    (UnaryFn.const 0)).not
  have hex := FPPred.exists_lt (hMm.comp c1) hin
  refine UnaryFn.firstIdx_of_iff hMm (hd.and hex) fun q f _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

variable {F P Dd TK hP}

/-- The kernel basis of the step is polynomial-time. -/
theorem facKer_FP (hD : UnaryFn Dd) (hT : TK ∈ FP) {Zc S : List Bool → List Bool}
    {Nn : List Bool → ℕ} (hZ : Zc ∈ FP) (hS : S ∈ FP) (hN : UnaryFn Nn) :
    (fun q => facKer F P Dd TK hP (Zc q) (Nn q) (S q)) ∈ FP := by
  have hpos : ∀ z, 0 < P z := fun z => (hF z).out.pos
  have hMD : UnaryFn fun q => Nn q * Dd (Zc q) := hN.mul (hD.comp hZ)
  have hpm : (fun y => powModS F (Zc (pairFst y)) (Nn (pairFst y)) (pairSnd y).length
      ((S (pairFst y)).take ((Nn (pairFst y) + 1) * F.w (Zc (pairFst y))))) ∈ FP :=
    powModS_FP (mem_FP_comp pairFst_mem_FP hZ) (take_mem_FP (mem_FP_comp pairFst_mem_FP hS)
      (((hN.comp pairFst_mem_FP).add (UnaryFn.const 1)).mul
        (F.w_unary.comp (mem_FP_comp pairFst_mem_FP hZ)))) (hN.comp pairFst_mem_FP) UnaryFn.idx
  have htab := extTab_FP (pmf := fun q m => powModS F (Zc q) (Nn q) m
    ((S q).take ((Nn q + 1) * F.w (Zc q)))) (hP.comp hZ) (hD.comp hZ) hN (mem_FP_comp hZ hT) hpm
  refine (zmodCode P hP fun z => (hF z).out).kerS_FP hZ
    (fixMat_FP (hP.comp hZ) hMD (UnaryFn.const 1) htab fun q => hpos _) hMD hMD fun q => ?_
  exact length_flatMap_range_const _ _ _ fun _ => length_blockOf _ _ _

omit hF in
include hP in
/-- The candidates are polynomial-time. -/
theorem facCand_FP (hD : UnaryFn Dd) {Zc S KS : List Bool → List Bool}
    {Nn Mn R J : List Bool → ℕ} (hZ : Zc ∈ FP) (hS : S ∈ FP) (hK : KS ∈ FP) (hN : UnaryFn Nn)
    (hMn : UnaryFn Mn) (hR : UnaryFn R) (hJ : UnaryFn J) :
    (fun q => facCand F P Dd (Zc q) (Nn q) (Mn q) (S q) (KS q) (R q) (J q)) ∈ FP := by
  have hz1 := mem_FP_comp pairFst_mem_FP hZ
  refine gcdS_FP hZ (subCS_FP hZ (Cobham.appendFn_mem_FP (blockOf_mem_FP
    ((hMn.mul (hD.comp hZ)).mul (hP.comp hZ)) hK hR) (flatMap_range_mem_FP'
      ((hN.add (UnaryFn.const 1)).sub hMn) (mem_FP_comp hz1 F.zero_FP)))
    (constS_FP (hP.comp hZ) (hD.comp hZ) hJ)) hS (hN.add (UnaryFn.const 1))

omit hF in
include hP in
/-- The shift is a polynomial-time number. -/
theorem facShift_unary (hD : UnaryFn Dd) {Zc S KS : List Bool → List Bool}
    {Nn Mn R : List Bool → ℕ} (hZ : Zc ∈ FP) (hS : S ∈ FP) (hK : KS ∈ FP) (hN : UnaryFn Nn)
    (hMn : UnaryFn Mn) (hR : UnaryFn R) :
    UnaryFn fun q => facShift F P Dd (Zc q) (Nn q) (Mn q) (S q) (KS q) (R q) := by
  have c1 : (fun y : List Bool => pairFst y) ∈ FP := pairFst_mem_FP
  have hz1 := mem_FP_comp c1 hZ
  have hc := facCand_FP (F := F) (hP := hP) hD hz1 (mem_FP_comp c1 hS) (mem_FP_comp c1 hK)
    (hN.comp c1) (hMn.comp c1) (hR.comp c1) UnaryFn.idx
  have hd := degS_unary (F := F) hz1 hc ((hN.comp c1).add (UnaryFn.const 1))
  refine UnaryFn.firstIdx_of_iff (hP.comp hZ) ((FPPred.lt (UnaryFn.const 0) hd).and
    (FPPred.lt hd (hMn.comp c1))) fun q j _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- **One step is polynomial-time.** -/
theorem facStep_FP (hD : UnaryFn Dd) (hT : TK ∈ FP) {Zc S : List Bool → List Bool}
    {Nn : List Bool → ℕ} (hZ : Zc ∈ FP) (hS : S ∈ FP) (hN : UnaryFn Nn) :
    (fun q => facStep F P Dd TK hP (Zc q) (Nn q) (S q)) ∈ FP := by
  have hdeg := degS_unary (F := F) hZ hS (hN.add (UnaryFn.const 1))
  have hk := facKer_FP (F := F) (P := P) (TK := TK) (hP := hP) hD hT hZ hS hdeg
  have hMD := hdeg.mul (hD.comp hZ)
  have hpk := pickS_unary (hP.comp hZ) hMD (UnaryFn.const 1) hk
  have hsh := facShift_unary (F := F) (hP := hP) hD hZ hS hk hN hdeg hpk
  exact fitTo_mem_FP ((hN.add (UnaryFn.const 1)).mul (F.w_unary.comp hZ))
    (FPPred.ite_mem_FP (FPPred.le hdeg (UnaryFn.const 1)) hS
      (FPPred.ite_mem_FP (FPPred.eq hpk hMD) hS
        (facCand_FP (F := F) (hP := hP) hD hZ hS hk hN hdeg hpk hsh)))

/-- **The factor algorithm is polynomial-time.** -/
theorem facRun_FP (hD : UnaryFn Dd) (hT : TK ∈ FP) {Z S : List Bool → List Bool}
    {Nn : List Bool → ℕ} (hZ : Z ∈ FP) (hS : S ∈ FP) (hN : UnaryFn Nn) :
    (fun q => facRun F P Dd TK hP (Z q) (Nn q) (S q)) ∈ FP := by
  have c2 := ctx₂_mem_FP
  have hw := (hN.add (UnaryFn.const 1)).mul (F.w_unary.comp hZ)
  exact loopN_mem_FP (step := fun q _ s => facStep F P Dd TK hP (Z q) (Nn q) s)
    (facStep_FP hD hT (mem_FP_comp c2 hZ) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hN.comp c2))
    (fitTo_mem_FP hw hS) hN hw (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

end FPFields
