module

public import SchubertCounting.Paper.CountingFPSkewSys

/-!
# The rank of `C Q⁻¹ B` over `𝔻_K` in polynomial time

From the code of a linear system `(Q₀ + ∑_ℓ Q_ℓ [ℓ], B, C)` over the coded field `K`
(`Counting.SkewFP.sysCode`), the elimination on codes of full canonical forms
(`Counting.SkewFP.CanonOps.elimS`: pivots inside `Q`, then inside the output block) and the count
of output pivots give the rank of `C Q⁻¹ B` over `𝔻_K` at the given integer costs
(`Counting.SkewFP.CanonOps.rankS`).

* `Counting.SkewFP.CanonOps.rankS_eq`: for invertible `Q` and code width at least
  `widthD g (m + p)`, `rankS` is the rank of `C Q⁻¹ B`.
* `Counting.SkewFP.CanonOps.rankS_unary`: `rankS` is polynomial-time whenever the canonical
  arithmetic of `CanonOps` and the code width are.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Finset Matrix

namespace CanonOps

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- Elimination with pivots restricted to the square of the system. -/
def squareElimS (z σ : List Bool) (nm np nq : ℕ) : List Bool :=
  O.runS false (nm + np) (nm + nq) nm z (O.initS z σ nm np nq)

/-- **The elimination on the code of a system**: pivots inside `Q`, then inside
the output block. -/
def elimS (z σ : List Bool) (nm np nq : ℕ) : List Bool :=
  O.runS true (nm + np) (nm + nq) nm z (O.squareElimS z σ nm np nq)

/-- The canonical code of entry `(i, j)` of the output of the system. -/
def outputEntryS (z σ : List Bool) (nm np nq i j : ℕ) : List Bool :=
  entCode F G D z (O.squareElimS z σ nm np nq) ((nm + i) * (nm + nq) + (nm + j))

/-- The pivot flag of entry `v` (row-major) of the output block. -/
def outFlag (z σ : List Bool) (nm np nq v : ℕ) : Bool :=
  entFlag F G D z (O.elimS z σ nm np nq) ((nm + v / nq) * (nm + nq) + (nm + v % nq))

/-- **The rank on codes**: the number of pivots in the output block. -/
def rankS (z σ : List Bool) (nm np nq : ℕ) : ℕ :=
  ((Finset.range (np * nq)).filter fun v => O.outFlag z σ nm np nq v = true).card

/-- A phase on codes keeps the length of the stored matrix. -/
theorem length_runS (ph : Bool) (Nr Nc M : ℕ) (z : List Bool) {s : List Bool}
    (hs : s.length = Nr * Nc * (entW F G D z + 1)) :
    (O.runS ph Nr Nc M z s).length = Nr * Nc * (entW F G D z + 1) :=
  length_loopN (fun _ _ ht => O.length_stepS ph Nr Nc M z ht) hs _

variable {z : List Bool} {nm np nq : ℕ}

/-- The square elimination on codes represents the first phase of the elimination. -/
theorem squareElimS_rel (sys : LinSystem (F.K z) (Fin (G z)) (Fin nm) (Fin nq) (Fin np))
    (hD : widthD (G z) (nm + np) ≤ D z) :
    let st := serSys₁ sys (A z) (posOf finSumFinEquiv.symm finSumFinEquiv.symm)
    StRel F G D z finSumFinEquiv.symm finSumFinEquiv.symm
      (O.squareElimS z (sysCode F z sys) nm np nq) st.1 st.2 ∧
      ElimInv F G z sys.bord₀ sys.bordℓ st.1 st.2 := by
  have hpos := posOf_surjective (er := (finSumFinEquiv.symm : Fin (nm + np) ≃ _))
    (ec := (finSumFinEquiv.symm : Fin (nm + nq) ≃ _))
  have hcard : Fintype.card (Fin nm ⊕ Fin np) = nm + np := by simp
  have hD' : widthD (G z) (Fintype.card (Fin nm ⊕ Fin np)) ≤ D z := by rwa [hcard]
  have hI0 := O.initS_rel sys ((two_le_widthD _ _).trans hD)
  have hE0 : ElimInv F G z sys.bord₀ sys.bordℓ (bordMat sys (A z)) ∅ := by
    refine ⟨pivInv_empty _, fun i j => ?_⟩
    obtain ⟨u, hu⟩ := hpos (i, j)
    obtain ⟨Y, hY, -, -⟩ := hI0.code u
    rw [hu] at hY
    exact ⟨Y, hY⟩
  have hal₁ : ∀ u : Fin ((nm + np) * (nm + nq)),
      LinSystem.allow₁ (posOf finSumFinEquiv.symm finSumFinEquiv.symm u) =
        allowS false nm (u / (nm + nq)) (u % (nm + nq)) := fun u => by
    simp [LinSystem.allow₁, allowS, posOf, isLeft_finSumFinEquiv_symm]
  dsimp only
  rw [squareElimS, runS, serSys₁, hcard]
  exact O.runS_rel (ElimInv F G z sys.bord₀ sys.bordℓ)
    (fun _ _ _ hI hA => hI.step hA) (fun _ _ hI => stepBound_of hD' hI) hal₁ (nm + np + 1) hI0 hE0

/-- The first phase returns canonical codes of the entries of the output `C Q⁻¹ B`. -/
theorem outputEntryS_eq (sys : LinSystem (F.K z) (Fin (G z)) (Fin nm) (Fin nq) (Fin np))
    (hD : widthD (G z) (nm + np) ≤ D z)
    {Qi : Matrix (Fin nm) (Fin nm) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1)
    (i : Fin np) (j : Fin nq) :
    ∃ X, X.dim ≤ D z ∧ IsCanonOf (A z) X ((sys.outMat (A z) * Qi * sys.inMat (A z)) i j) ∧
      O.outputEntryS z (sysCode F z sys) nm np nq i j = canonCode F z (G z) (D z) X := by
  have hpos := posOf_surjective (er := (finSumFinEquiv.symm : Fin (nm + np) ≃ _))
    (ec := (finSumFinEquiv.symm : Fin (nm + nq) ≃ _))
  obtain ⟨hR, -⟩ := O.squareElimS_rel sys hD
  obtain ⟨-, -, -, -, he⟩ := serSys₁_spec (sys := sys) hpos h₁ h₂
  have hi : nm + i.val < nm + np := Nat.add_lt_add_left i.2 nm
  have hj : nm + j.val < nm + nq := Nat.add_lt_add_left j.2 nm
  obtain ⟨X, hX, hd, hc⟩ := hR.code ⟨_, mk_lt_mul hi hj⟩
  rw [posOf_mk hi hj, finSumFinEquiv_symm_natAdd' i.2, finSumFinEquiv_symm_natAdd' j.2] at hX
  refine ⟨X, hd, ?_, hc⟩
  rw [← he]
  exact hX

/-- **The rank of `C Q⁻¹ B` on codes.** For a system with invertible
`Q = Q₀ + ∑_ℓ Q_ℓ [ℓ]` over `𝔻_K` and code width at least `widthD g (m + p)`, the
rank on codes is the rank of `C Q⁻¹ B`. -/
theorem rankS_eq (sys : LinSystem (F.K z) (Fin (G z)) (Fin nm) (Fin nq) (Fin np))
    (hD : widthD (G z) (nm + np) ≤ D z)
    {Qi : Matrix (Fin nm) (Fin nm) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1) :
    O.rankS z (sysCode F z sys) nm np nq = rightRank (sys.outMat (A z) * Qi * sys.inMat (A z)) := by
  have hpos := posOf_surjective (er := (finSumFinEquiv.symm : Fin (nm + np) ≃ _))
    (ec := (finSumFinEquiv.symm : Fin (nm + nq) ≃ _))
  have hcard : Fintype.card (Fin nm ⊕ Fin np) = nm + np := by simp
  have hD' : widthD (G z) (Fintype.card (Fin nm ⊕ Fin np)) ≤ D z := by rwa [hcard]
  have hal₂ : ∀ u : Fin ((nm + np) * (nm + nq)),
      LinSystem.allow₂ (posOf finSumFinEquiv.symm finSumFinEquiv.symm u) =
        allowS true nm (u / (nm + nq)) (u % (nm + nq)) := fun u => by
    simp [LinSystem.allow₂, allowS, posOf, isRight_finSumFinEquiv_symm]
  obtain ⟨hR₁, hE₁⟩ := O.squareElimS_rel sys hD
  unfold serSys₁ at hR₁ hE₁
  rw [hcard] at hR₁ hE₁
  obtain ⟨hR₂, -⟩ := O.runS_rel (ElimInv F G z sys.bord₀ sys.bordℓ)
    (fun _ _ _ hI hA => hI.step hA) (fun _ _ hI => stepBound_of hD' hI) hal₂ (nm + np + 1) hR₁ hE₁
  rw [Prod.mk.eta] at hR₂
  obtain ⟨-, hrank⟩ := serSys_rank (sys := sys) hpos h₁ h₂
  have e₂ : serSys₂ sys (A z) (posOf finSumFinEquiv.symm finSumFinEquiv.symm) =
      serRun LinSystem.allow₂ (posOf finSumFinEquiv.symm finSumFinEquiv.symm) (nm + np + 1)
        (serRun LinSystem.allow₁ (posOf finSumFinEquiv.symm finSumFinEquiv.symm) (nm + np + 1)
          (bordMat sys (A z), ∅)) := by
    unfold serSys₂ serSys₁
    rw [hcard]
  rw [hrank, e₂]
  set S₂ := (serRun LinSystem.allow₂ (posOf finSumFinEquiv.symm finSumFinEquiv.symm) (nm + np + 1)
    (serRun LinSystem.allow₁ (posOf finSumFinEquiv.symm finSumFinEquiv.symm) (nm + np + 1)
      (bordMat sys (A z), ∅))).2
  have hflag : ∀ v (hv : v < np * nq), O.outFlag z (sysCode F z sys) nm np nq v = true ↔
      (Sum.inr ⟨v / nq, div_lt_of_lt_mul' hv⟩, Sum.inr ⟨v % nq, mod_lt_of_lt_mul' hv⟩) ∈ S₂ := by
    intro v hv
    have hr : nm + v / nq < nm + np := by have := div_lt_of_lt_mul' hv; omega
    have hc : nm + v % nq < nm + nq := by have := mod_lt_of_lt_mul' hv; omega
    have ht := mk_lt_mul hr hc
    have := hR₂.flag ⟨_, ht⟩
    rw [posOf_mk hr hc, finSumFinEquiv_symm_natAdd' (div_lt_of_lt_mul' hv),
      finSumFinEquiv_symm_natAdd' (mod_lt_of_lt_mul' hv)] at this
    rw [outFlag, elimS, runS]
    exact (Bool.eq_iff_iff.1 this).trans (by rw [decide_eq_true_iff])
  unfold rankS
  rw [outPiv]
  refine Finset.card_bij' (fun v hv => ((⟨v / nq, div_lt_of_lt_mul' (Finset.mem_range.1
      (Finset.mem_filter.1 hv).1)⟩ : Fin np), (⟨v % nq, mod_lt_of_lt_mul' (Finset.mem_range.1
      (Finset.mem_filter.1 hv).1)⟩ : Fin nq))) (fun x _ => (x.1 : ℕ) * nq + x.2) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, (hflag v (Finset.mem_range.1 hv.1)).1 hv.2⟩
  · intro x hx
    have hx2 : (x.2 : ℕ) < nq := x.2.2
    have hl := mk_lt_mul x.1.2 hx2
    obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := (x.1 : ℕ)) hx2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, (hflag _ hl).2 ?_⟩
    have e : ((⟨_, div_lt_of_lt_mul' hl⟩ : Fin np), (⟨_, mod_lt_of_lt_mul' hl⟩ : Fin nq)) = x :=
      Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hm := (Finset.mem_filter.1 hx).2
    rw [← e] at hm
    exact hm
  · intro v _
    exact Nat.div_add_mod' v nq
  · intro x _
    have hx2 : (x.2 : ℕ) < nq := x.2.2
    obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := (x.1 : ℕ)) hx2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Pivoting the square of a system on codes is polynomial-time. -/
theorem squareElimS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Z Sg : List Bool → List Bool}
    {Nm Np Nq : List Bool → ℕ} (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hNm : UnaryFn Nm)
    (hNp : UnaryFn Np) (hNq : UnaryFn Nq) :
    (fun q => O.squareElimS (Z q) (Sg q) (Nm q) (Np q) (Nq q)) ∈ FP := by
  have hNr := hNm.add hNp
  have hNc := hNm.add hNq
  have hZ₁ := lift_FP hZ
  have hZ₂ : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  have hNN := hNr.mul hNc
  have hCS : (fun y => blockOf (F.w (Z (pairFst (pairFst y)))) (Sg (pairFst (pairFst y)))
      (((pairSnd y).length + 1) * ((Nm (pairFst (pairFst y)) + Np (pairFst (pairFst y))) *
        (Nm (pairFst (pairFst y)) + Nq (pairFst (pairFst y)))) +
          (pairSnd (pairFst y)).length)) ∈ FP :=
    blockOf_mem_FP (F.w_unary.comp hZ₂) (mem_FP_comp ctx₂_mem_FP hSg)
      (((UnaryFn.idx.add (UnaryFn.const 1)).mul (hNN.comp ctx₂_mem_FP)).add UnaryFn.idxOuter)
  have hent := O.affS_FP hG hD hZ₁ (CS := fun y l => blockOf (F.w (Z (pairFst y))) (Sg (pairFst y))
      ((l + 1) * ((Nm (pairFst y) + Np (pairFst y)) * (Nm (pairFst y) + Nq (pairFst y))) +
        (pairSnd y).length))
    (blockOf_mem_FP (F.w_unary.comp hZ₁) (lift_FP hSg) UnaryFn.idx) hCS
  have hinit : (fun q => O.initS (Z q) (Sg q) (Nm q) (Np q) (Nq q)) ∈ FP :=
    flatMap_range_mem_FP' hNN (mem_FP_comp (fitTo_mem_FP (entW_unary F hG hD hZ₁) hent)
      (Cobham.cons_mem_FP false))
  exact O.runS_FP hG hD (Ph := fun _ => false) (constFn_mem_FP [false]) hZ hinit
    hNr hNc hNm fun q => O.length_initS _ _ _ _ _

/-- An output entry of a system can be computed in polynomial time on codes. -/
theorem outputEntryS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Z Sg : List Bool → List Bool}
    {Nm Np Nq I J : List Bool → ℕ} (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hNm : UnaryFn Nm)
    (hNp : UnaryFn Np) (hNq : UnaryFn Nq) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => O.outputEntryS (Z q) (Sg q) (Nm q) (Np q) (Nq q) (I q) (J q)) ∈ FP :=
  entCode_FP F hG hD hZ (O.squareElimS_FP hG hD hZ hSg hNm hNp hNq)
    (((hNm.add hI).mul (hNm.add hNq)).add (hNm.add hJ))

/-- **The rank on codes is polynomial-time**, given polynomial-time canonical arithmetic and
code width. -/
theorem rankS_unary (hG : UnaryFn G) (hD : UnaryFn D) {Z Sg : List Bool → List Bool}
    {Nm Np Nq : List Bool → ℕ} (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hNm : UnaryFn Nm)
    (hNp : UnaryFn Np) (hNq : UnaryFn Nq) :
    UnaryFn fun q => O.rankS (Z q) (Sg q) (Nm q) (Np q) (Nq q) := by
  have hNr := hNm.add hNp
  have hNc := hNm.add hNq
  have hZ₁ := lift_FP hZ
  have h₁ := O.squareElimS_FP hG hD hZ hSg hNm hNp hNq
  have h₂ := O.runS_FP hG hD (Ph := fun _ => true) (constFn_mem_FP [true]) hZ h₁
    hNr hNc hNm fun q => O.length_runS _ _ _ _ _ (O.length_initS _ _ _ _ _)
  have hNq₁ := hNq.comp pairFst_mem_FP
  have hNm₁ := hNm.comp pairFst_mem_FP
  have hf := entFlag_FP F hG hD hZ₁ (lift_FP h₂)
    ((hNm₁.add (UnaryFn.idx.div hNq₁)).mul (hNm₁.add (hNq.comp pairFst_mem_FP)) |>.add
      (hNm₁.add (UnaryFn.idx.mod hNq₁)))
  exact (UnaryFn.count (hNp.mul hNq) (FPPred.of_flag hf)).of_eq fun q => by
    simp only [rankS, outFlag, elimS, pairFst_pair, pairSnd_pair, List.length_replicate]
    congr 1

end CanonOps

end SkewFP

end Counting
