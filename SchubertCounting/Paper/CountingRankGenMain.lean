module

public import SchubertCounting.Paper.CountingRankGenIter

/-!
# The least maximizing pair: generating both lattices

The two sequences `R_l`, `V_l` of the pair iteration are increasing. On `R_*/πR_*` the images of
the initial columns and their successive images under the maps `A_f K_{ij}` span by the pair
iteration. If two consecutive spans agree, that span is invariant under every such map and must
already be the whole space. The space has dimension `s`, so products of length at most `s - 1`
suffice. Thus they generate `R_*`, proving `R_{s-1} = R_*`. Applying the `K_{ij}` gives
`V_{s-1} = V_*`.

Over the field `K` of a minimizing substitution, with `R̃`, `Ṽ` the extensions of the least pair:
the lattices `T_l = R_l + πR̃` increase between `πR̃` and `R̃`; if `T_{l+1} ⊆ T_l`, the pair
`(∑ K_{ij} T_l, T_l)` attains `d` (its conjugated pencil is a unit, `isIntUnit_of_slices`), so it
contains `(Ṽ, R̃)` by leastness over `K` and `T_l = R̃`. The volumes of the `T_l` lie in
`[vol R̃, vol R̃ + s]` and drop at each strict step, and `T_0 ≠ πR̃` unless `T_0 = R̃`; hence
`T_{s-1} = R̃`, and Nakayama (`subset_of_subset_latSum`) gives `R̃ = R_{s-1}`. The spans in
`R_*/πR_*` of the proof are the lattices `T_l`.

* `isMaxPairK_extend`: the extension of a maximizing pair attains `d` over `K`;
* `extendSet_eq_pair`: the iteration clause of the least maximizing pair.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

omit [Fintype F] in
/-- The extension of an inclusion of lattices. -/
theorem latOf_map_subset {X Y : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hXY : latOf X ⊆ latOf Y) : latOf (X.map (extendL K r)) ⊆ latOf (Y.map (extendL K r)) := by
  obtain ⟨U, hU, rfl⟩ := exists_intMat_of_latOf_subset hXY
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨U.map (extendL K r) *ᵥ c,
    fun i => isIntL_mulVec (fun i j => isIntL_mapL (hU i j)) hc i, ?_⟩
  rw [Matrix.map_mul, mulVec_mulVec]

omit [Fintype F] in
/-- **The extension of a maximizing pair** with `Σ𝒪^s ⊆ R` attains `d` over `K`. -/
theorem isMaxPairK_extend {d : ℤ} {V R : Set (Fin s → Laur (SkewD k r))}
    (hd : P.IsMaximizing d V R) (hS : latOf P.sigmaMat ⊆ R) :
    P.IsMaxPairK K d (extendSet K V) (extendSet K R) := by
  obtain ⟨⟨_, _, hA⟩, vV, vR, ⟨GV, -, hGV, hdV⟩, ⟨GR, -, hGR, hdR⟩, e⟩ := hd
  have eV : extendSet K V = latOf (GV.map (extendL K r)) := by rw [← hGV, extendSet_latOf]
  have eR : extendSet K R = latOf (GR.map (extendL K r)) := by rw [← hGR, extendSet_latOf]
  have hVv : HasVol (extendSet K V) vV := ⟨_, hdV.mapL.isUnit, eV.symm, hdV.mapL⟩
  have hRv : HasVol (extendSet K R) vR := ⟨_, hdR.mapL.isUnit, eR.symm, hdR.mapL⟩
  refine ⟨⟨hVv.isLattice, hRv.isLattice, fun f x hx => ?_⟩, ⟨vV, vR, hVv, hRv, e⟩, ?_⟩
  · rw [eV] at hx
    rw [eR]
    obtain ⟨c, hc, rfl⟩ := hx
    have hsub : latOf (P.rawMat k f * GV) ⊆ latOf GR := by
      rintro _ ⟨c', hc', rfl⟩
      rw [← mulVec_mulVec, hGR]
      exact hA f _ (hGV ▸ ⟨c', hc', rfl⟩)
    refine latOf_map_subset hsub ⟨c, hc, ?_⟩
    rw [rawMat_extend, Matrix.map_mul, mulVec_mulVec]
  · rw [eR]
    exact latOf_map_subset (hGR ▸ hS)

omit [Fintype F] in
/-- `Σ𝒪^s` over `𝔻_K` has a volume. -/
theorem hasVolSigma (K : Type) [Field K] [Algebra k K] :
    ∃ v, HasVol (latOf (P.sigmaMat.map (extendL K r))) v :=
  ⟨_, _, (CostChange.isOrdDet_diagonal (D := SkewD k r) P.g).mapL.isUnit, rfl,
    (CostChange.isOrdDet_diagonal (D := SkewD k r) P.g).mapL⟩

/-- **The least maximizing pair, the iteration.** For a substitution `Y` of size `h > 0` over a
finite extension `K` of the finite field `𝕜` with `orddet H(Y) = h d`, and `Hi = H(Y)⁻¹`, the
extension of the least maximizing pair is `(V_{s-1}, R_{s-1})`, and it contains every `(V_l, R_l)`.
-/
theorem extendSet_eq_pair [Finite k] [FiniteDimensional k K] (hh : 0 < h) {d : ℤ}
    {Y : F → Matrix (Fin h) (Fin h) K} (hY : IsOrdDet (P.secondPencil K Y) (h * d))
    {Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))}
    (hH : P.secondPencil K Y * Hi = 1) (hH' : Hi * P.secondPencil K Y = 1)
    {Vs Rs : Set (Fin s → Laur (SkewD k r))} (hL : P.IsLeastMaxPair d Vs Rs) :
    extendSet K Rs = P.pairR Hi (s - 1) ∧ extendSet K Vs = P.pairV Hi (s - 1) ∧
      ∀ l, P.pairR Hi l ⊆ extendSet K Rs ∧ P.pairV Hi l ⊆ extendSet K Vs := by
  set Rt := extendSet K Rs
  set Vt := extendSet K Vs
  obtain ⟨⟨hVl, hRl, hA⟩, ⟨vV, vR, hvV, hvR, e⟩, hS⟩ := P.isMaxPairK_extend (K := K) hL.1 hL.2.1
  have hVc := isRClosed_of_isLattice hVl
  have hRc := isRClosed_of_isLattice hRl
  have hK : ∀ i j, ∀ w ∈ Rt, invSlice Hi i j w ∈ Vt := by
    obtain ⟨GV, hGV, hGVe, -⟩ := id hvV
    obtain ⟨GR, hGR, hGRe, -⟩ := id hvR
    obtain ⟨GVi, hVi⟩ := hGV.exists_right_inv
    obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
    have hX := P.isIntUnit_conj_K hY ⟨hVl, hRl, hA⟩ hvV hvR e hGVe hGRe hRi
    intro i j w hw
    have := invSlice_mem hVi hRi (mul_eq_one_comm_of_divisionRing hRi) hH hX i j
      (show w ∈ latOf GR by rw [hGRe]; exact hw)
    rw [hGVe] at this
    exact this
  have hsub := fun l => P.pair_subset Hi hVc hRc hS hA hK l
  -- the lattices `T_l = R_l + πR̃`
  set T : ℕ → Set (Fin s → Laur (SkewD K r)) := fun l => latSum (P.pairR Hi l) (piImg 1 Rt)
  have hπc : IsRClosed (piImg 1 Rt) := isRClosed_of_isLattice (hvR.piImg 1).isLattice
  have hπsub : piImg 1 Rt ⊆ Rt := piImg_subset hRc (by norm_num)
  have hπT : ∀ l, piImg 1 Rt ⊆ T l := fun l y hy =>
    ⟨0, (P.isRClosed_pairR Hi l).1, y, hy, (zero_add y).symm⟩
  have hRT : ∀ l, P.pairR Hi l ⊆ T l := fun l x hx => ⟨x, hx, 0, hπc.1, (add_zero x).symm⟩
  have hTsub : ∀ l, T l ⊆ Rt := by
    rintro l _ ⟨x, hx, y, hy, rfl⟩
    exact hRc.2.1 _ ((hsub l).1 hx) _ (hπsub hy)
  have hTc : ∀ l, IsRClosed (T l) := fun l => isRClosed_latSum (P.isRClosed_pairR Hi l) hπc
  obtain ⟨l0, hW0⟩ := exists_isWin hRl
  have hcast : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) - 1 = n := fun n => by push_cast; ring
  have hTl : ∀ l, IsLattice (T l) := fun l => isLattice_of_isWin (hTc l)
    ⟨(piLat_subset_piImg (by rw [hcast]; exact hW0.1)).trans (hπT l),
      (hTsub l).trans (hW0.2.trans (piLat_mono (by push_cast; omega)))⟩
  choose c hc using fun l => (hTl l).exists_hasVol
  have hπA : ∀ y ∈ Rt, ∀ f i j,
      P.rawMat K f *ᵥ invSlice Hi i j (rMul y (piPow 1)) ∈ piImg 1 Rt := by
    intro y hy f i j
    rw [show invSlice Hi i j (rMul y (piPow 1)) = genSlice Hi i j (rMul y (piPow 1)) from rfl,
      genSlice_rMul, mulVec_rMul, rMul_piPow]
    exact ⟨_, hA f _ (hK i j y hy), rfl⟩
  -- a fixed point is `R̃`
  have hfix : ∀ l, T (l + 1) ⊆ T l → T l = Rt := by
    intro l hl
    set V' := rSpan {z | ∃ i j w, w ∈ T l ∧ z = genSlice Hi i j w}
    have hV'sub : V' ⊆ Vt :=
      rSpan_min hVc fun _ ⟨i, j, w, hw, he⟩ => he ▸ hK i j w (hTsub l hw)
    obtain ⟨l1, hW1⟩ := exists_isWin hVl
    have hlow : piImg 1 Vt ⊆ V' := by
      rintro _ ⟨v, hv, rfl⟩
      refine mem_rSpan_genSlice hH' ⟨0, hh⟩ fun a => ?_
      rw [P.secondPencil_ins]
      refine (hTc l).sum_mem _ fun f _ => (hTc l).2.2 _ (hπT l ?_) _ (isIntL_constL _)
      rw [piDiag_mulVec_comm]
      exact ⟨_, hA f v hv, rfl⟩
    have hV'l : IsLattice V' := isLattice_of_isWin (isRClosed_rSpan _)
      ⟨(piLat_subset_piImg (by rw [hcast]; exact hW1.1)).trans hlow,
        hV'sub.trans (hW1.2.trans (piLat_mono (by push_cast; omega)))⟩
    have hfeas : ∀ f, ∀ x ∈ V', P.rawMat K f *ᵥ x ∈ T l := by
      intro f
      have hcl : IsRClosed {x | P.rawMat K f *ᵥ x ∈ T l} :=
        ⟨by rw [Set.mem_ofPred_eq, mulVec_zero]; exact (hTc l).1,
          fun x hx y hy => by rw [Set.mem_ofPred_eq, mulVec_add]; exact (hTc l).2.1 _ hx _ hy,
          fun x hx o ho => by rw [Set.mem_ofPred_eq, mulVec_rMul]; exact (hTc l).2.2 _ hx o ho⟩
      refine rSpan_min hcl ?_
      rintro _ ⟨i, j, w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      show P.rawMat K f *ᵥ genSlice Hi i j (x + y) ∈ T l
      rw [genSlice_add, mulVec_add]
      refine (hTc l).2.1 _ (hl (hRT (l + 1) ?_)) _ ?_
      · rw [pairR_succ]
        exact subset_rSpan _ (Or.inr ⟨f, _, subset_rSpan _ ⟨i, j, x, hx, rfl⟩, rfl⟩)
      · obtain ⟨y', hy', rfl⟩ := hy
        show P.rawMat K f *ᵥ invSlice Hi i j ((diagonal fun _ => piPow 1) *ᵥ y') ∈ T l
        rw [← rMul_piPow]
        exact hπT l (hπA y' hy' f i j)
    obtain ⟨vV', hvV'⟩ := hV'l.exists_hasVol
    obtain ⟨GV', hGV', hGV'e, -⟩ := id hvV'
    obtain ⟨GT, hGT, hGTe, -⟩ := id (hc l)
    obtain ⟨GV'i, hV'i⟩ := hGV'.exists_right_inv
    obtain ⟨GTi, hTi⟩ := hGT.exists_left_inv
    have hfp : IsFeasPair (P.rawMat K) V' (T l) := ⟨hV'l, hTl l, hfeas⟩
    have hXi := isIntMat_conjMat (A := P.rawMat K) hfp hGV'e hGTe hTi Y
    rw [map_extendL_self, map_extendL_self, matPencil_rawMat] at hXi
    have hXu := isIntUnit_of_slices hV'i (mul_eq_one_comm_of_divisionRing hV'i)
      (mul_eq_one_comm_of_divisionRing hTi) hTi hH hH' hXi
      (fun i j w hw => hGV'e ▸ subset_rSpan _ ⟨i, j, w, hGTe ▸ hw, rfl⟩)
    have hdiff := P.diff_eq_of_isIntUnit_K hh hY hvV' (hc l) hGV'e hGTe hTi hXu
    have hmk : P.IsMaxPairK K d V' (T l) :=
      ⟨hfp, ⟨vV', c l, hvV', hc l, hdiff⟩, (P.sigma_subset_pairR Hi l).trans (hRT l)⟩
    exact (hTsub l).antisymm (P.extendSet_subset_K hh hY hL hmk).2
  -- counting volumes
  have hvπ := hvR.piImg 1
  have hmono : ∀ l, T l ⊆ T (l + 1) := by
    rintro l _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, P.pairR_mono Hi l hx, y, hy, rfl⟩
  have hge : ∀ l, vR ≤ c l := fun l => ((hc l).le_of_subset hvR (hTsub l)).1
  have hcount : ∀ l, T l = Rt ∨ c l ≤ vR + s - 1 - l := by
    intro l
    induction l with
    | zero =>
      by_cases h0 : c 0 = vR + s * 1
      · left
        have hT0 : piImg 1 Rt = T 0 := (hvπ.le_of_subset (hc 0) (hπT 0)).2 h0.symm
        refine hfix 0 ?_
        rw [← hT0]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        refine hπc.2.1 _ ?_ _ hy
        rw [pairR_succ] at hx
        refine rSpan_min hπc (Set.union_subset (fun z hz => hT0 ▸ hRT 0 hz) ?_) hx
        rintro _ ⟨f, z, hz, rfl⟩
        have hcl : IsRClosed {x | P.rawMat K f *ᵥ x ∈ piImg 1 Rt} :=
          ⟨by rw [Set.mem_ofPred_eq, mulVec_zero]; exact hπc.1,
            fun x hx y hy => by rw [Set.mem_ofPred_eq, mulVec_add]; exact hπc.2.1 _ hx _ hy,
            fun x hx o ho => by rw [Set.mem_ofPred_eq, mulVec_rMul]; exact hπc.2.2 _ hx o ho⟩
        refine rSpan_min hcl ?_ hz
        rintro _ ⟨i, j, w, hw, rfl⟩
        obtain ⟨y', hy', rfl⟩ := hT0 ▸ hRT 0 hw
        show P.rawMat K f *ᵥ invSlice Hi i j ((diagonal fun _ => piPow 1) *ᵥ y') ∈ piImg 1 Rt
        rw [← rMul_piPow]
        exact hπA y' hy' f i j
      · right
        have := (hvπ.le_of_subset (hc 0) (hπT 0)).1
        push_cast
        omega
    | succ l ih =>
      rcases ih with ih | ih
      · exact Or.inl ((hTsub _).antisymm (ih ▸ hmono l))
      · by_cases hs : T (l + 1) ⊆ T l
        · exact Or.inl ((hTsub _).antisymm ((hfix l hs).symm ▸ hmono l))
        · right
          have h1 := (hc l).le_of_subset (hc (l + 1)) (hmono l)
          have h2 : c l ≠ c (l + 1) := fun he => hs (h1.2 he).symm.subset
          push_cast
          omega
  have hTs : T (s - 1) = Rt := by
    rcases hcount (s - 1) with h1 | h1
    · exact h1
    · have h2 := hge (s - 1)
      have h3 : c (s - 1) = vR := by
        rcases Nat.eq_zero_or_pos s with hs | hs
        · subst hs; simp at h1 h2 ⊢; omega
        · rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; omega
      exact ((hc _).le_of_subset hvR (hTsub _)).2 h3
  -- Nakayama
  obtain ⟨vσ, hvσ⟩ := P.hasVolSigma K
  obtain ⟨m, hm⟩ := exists_isWin hvσ.isLattice
  have hRs : Rt ⊆ P.pairR Hi (s - 1) :=
    subset_of_subset_latSum (P.isRClosed_pairR Hi _)
      (hm.1.trans (P.sigma_subset_pairR Hi _)) hW0.2 (fun x hx => by
        change x ∈ T (s - 1); rw [hTs]; exact hx)
  have hReq : Rt = P.pairR Hi (s - 1) := hRs.antisymm (hsub _).1
  refine ⟨hReq, (?_ : Vt ⊆ P.pairV Hi (s - 1)).antisymm (hsub _).2, hsub⟩
  intro v hv
  refine mem_rSpan_genSlice hH' ⟨0, hh⟩ fun a => ?_
  rw [P.secondPencil_ins, ← hReq]
  exact hRc.sum_mem _ fun f _ => hRc.2.2 _ (hA f v hv) _ (isIntL_constL _)

end OptData

end Counting
