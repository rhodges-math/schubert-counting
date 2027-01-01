module

public import SchubertCounting.Paper.CountingDigitsNakayama
public import SchubertCounting.Paper.CountingDigitsBounded
public import SchubertCounting.Paper.CountingRankOptExist
public import SchubertCounting.Paper.CountingCompletionStrictImage
public import SchubertCounting.Paper.CountingRankDigitBorder

/-!
# The least maximizing pair and its block splitting

There is a least maximizing pair `(V_*, R_*)` with `Σ𝒪^s ⊆ R_*`, ordered by inclusion in both
coordinates. If each `A_f` is supported on one pair of row and variable blocks, the two
lattices split over their respective blocks.

Existence and leastness are obtained over `𝔻` by volumes: sums and intersections
of maximizing pairs are maximizing (`opt_latSum_inter`, the dimension identity), and a pair with
the largest `vol R` among maximizing pairs with `Σ𝒪^s ⊆ R` (bounded by `vol Σ𝒪^s`) is contained in
every other, since a lattice contained in another of the same volume equals it. The splitting
uses the same comparison: the rows of `R_*` whose block projections stay in `R_*`, and the
variables mapped into `R_*` by every `A_f`, form maximizing pairs.

* `HasVol.le_of_subset`: `S ⊆ T` gives `vol T ≤ vol S`, with equality only if `S = T`;
* `OptData.IsMaximizing.inter`: intersections of maximizing pairs are maximizing;
* `OptData.exists_isLeastMaxPair`: the least maximizing pair;
* `OptData.IsLeastMaxPair.split`: block splitting.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Vol

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- Columns of `X` in `latOf Y`: `X = Y U` with `U` integral. -/
theorem exists_intMat_of_latOf_subset {X Y : Matrix n n (Laur D)} (h : latOf X ⊆ latOf Y) :
    ∃ U, IsIntMat U ∧ X = Y * U := by
  have : ∀ j, ∃ u : n → Laur D, (∀ i, IsIntL (u i)) ∧ X *ᵥ Pi.single j 1 = Y *ᵥ u :=
    fun j => h ⟨Pi.single j 1, fun i => by
      rw [Pi.single_apply]; split_ifs
      · exact isIntL_one
      · exact isIntL_zero, rfl⟩
  choose u hu hXu using this
  refine ⟨fun i j => u j i, fun i j => hu j i, Matrix.ext fun i j => ?_⟩
  have := congrFun (hXu j) i
  rw [mulVec_single_apply, mul_one] at this
  rw [this]
  rfl

/-- **Volumes under inclusion.** If `S ⊆ T` then `vol T ≤ vol S`, and equal volumes force
`S = T`. -/
theorem HasVol.le_of_subset {S T : Set (n → Laur D)} {vS vT : ℤ} (hS : HasVol S vS)
    (hT : HasVol T vT) (h : S ⊆ T) : vT ≤ vS ∧ (vS = vT → S = T) := by
  obtain ⟨GS, -, rfl, hdS⟩ := hS
  obtain ⟨GT, hGT, rfl, hdT⟩ := hT
  obtain ⟨U, hU, hSU⟩ := exists_intMat_of_latOf_subset h
  obtain ⟨GTi, hTi⟩ := hGT.exists_left_inv
  have hUe : U = GTi * GS := by rw [hSU, ← Matrix.mul_assoc, hTi, Matrix.one_mul]
  have hUd : IsOrdDet U (-vT + vS) := hUe ▸ (hdT.inv hTi).mul hdS
  refine ⟨by linarith [hUd.nonneg hU], fun he => ?_⟩
  rw [he, neg_add_cancel] at hUd
  rw [hSU, latOf_mul_unit _ ((isOrdDet_zero_iff hU).mp hUd)]

end Vol

/-- The projection of a column onto the coordinates `i` with `β i = u`. -/
def blockProj {s : ℕ} {D : Type*} [DivisionRing D] {τ : Type} [DecidableEq τ] (β : Fin s → τ)
    (u : τ) (x : Fin s → Laur D) : Fin s → Laur D :=
  fun i => if β i = u then x i else 0

section Proj

variable {s : ℕ} {D : Type*} [DivisionRing D] {τ : Type} [DecidableEq τ] (β : Fin s → τ) (u : τ)

/-- Block projection commutes with diagonal matrices. -/
theorem blockProj_diagonal_mulVec (c : Fin s → Laur D) (v : Fin s → Laur D) :
    blockProj β u (diagonal c *ᵥ v) = diagonal c *ᵥ blockProj β u v := by
  funext i
  simp only [blockProj, mulVec_diagonal]
  split_ifs <;> simp

/-- Block projection preserves diagonal lattices. -/
theorem blockProj_mem_latOf_diagonal {c : Fin s → Laur D} {x : Fin s → Laur D}
    (hx : x ∈ latOf (diagonal c)) : blockProj β u x ∈ latOf (diagonal c) := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨blockProj β u v, fun i => ?_, (blockProj_diagonal_mulVec β u c v)⟩
  simp only [blockProj]
  split_ifs
  exacts [hv i, isIntL_zero]

/-- Block projections of a right `𝒪`-closed set form a right `𝒪`-closed set. -/
theorem isRClosed_projSet {R : Set (Fin s → Laur D)} (hR : IsRClosed R) :
    IsRClosed {x | x ∈ R ∧ ∀ u, blockProj β u x ∈ R} := by
  refine ⟨⟨hR.1, fun u => ?_⟩, fun x hx y hy => ⟨hR.2.1 x hx.1 y hy.1, fun u => ?_⟩,
    fun x hx o ho => ⟨hR.2.2 x hx.1 o ho, fun u => ?_⟩⟩
  · convert hR.1 using 1
    funext i; simp [blockProj]
  · convert hR.2.1 _ (hx.2 u) _ (hy.2 u) using 1
    funext i; simp only [blockProj, Pi.add_apply]; split_ifs <;> simp
  · convert hR.2.2 _ (hx.2 u) o ho using 1
    funext i; simp only [blockProj, rMul]; split_ifs <;> simp

end Proj

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} (P : OptData k r s F)

/-- **Intersections of maximizing pairs are maximizing.** -/
theorem IsMaximizing.inter {d : ℤ} (hd : P.IsMaxValue d)
    {V R V' R' : Set (Fin s → Laur (SkewD k r))}
    (h : P.IsMaximizing d V R) (h' : P.IsMaximizing d V' R') :
    P.IsMaximizing d (V ∩ V') (R ∩ R') := by
  obtain ⟨hf, vV, vR, hvV, hvR, e⟩ := h
  obtain ⟨hf', vV', vR', hvV', hvR', e'⟩ := h'
  obtain ⟨-, hI, vI, wI, hvI, hwI, eI⟩ := opt_latSum_inter (A := P.rawMat k) (m := d)
    (fun V R vV vR hf => hd.1 V R vV vR hf) hf hf' hvV hvR hvV' hvR' e e'
  exact ⟨hI, vI, wI, hvI, hwI, eI⟩

/-- **The least maximizing pair, existence and leastness.** If `d` is the maximum of
`vol R - vol V`,
there is a least maximizing pair `(V_*, R_*)` with `Σ𝒪^s ⊆ R_*`. -/
theorem exists_isLeastMaxPair {d : ℤ} (hd : P.IsMaxValue d) :
    ∃ Vs Rs, P.IsLeastMaxPair d Vs Rs := by
  obtain ⟨V₀, R₀, hd₀⟩ := hd.2
  obtain ⟨V₁, R₁, h₁, hS₁⟩ := P.exists_maximizing_sigma hd₀
  have hSg := CostChange.isOrdDet_diagonal (D := SkewD k r) P.g
  have hvS : HasVol (latOf P.sigmaMat) (∑ i, P.g i) := ⟨_, hSg.isUnit, rfl, hSg⟩
  obtain ⟨vm, ⟨Vs, Rs, hs, hSs, hvs⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun v => ∃ V R, P.IsMaximizing d V R ∧ latOf P.sigmaMat ⊆ R ∧ HasVol R v)
    ⟨_, fun v ⟨_, _, _, hSR, hv⟩ => (hvS.le_of_subset hv hSR).1⟩
    ⟨_, V₁, R₁, h₁, hS₁, h₁.2.choose_spec.choose_spec.2.1⟩
  refine ⟨Vs, Rs, hs, hSs, fun V R h hSR => ?_⟩
  have hI := IsMaximizing.inter P hd hs h
  obtain ⟨-, vI, wI, hvI, hwI, eI⟩ := id hI
  obtain ⟨-, vVs, vRs, hvVs, hvRs, es⟩ := id hs
  have hvm := HasVol.unique hvs hvRs
  have hge := hmax wI ⟨_, _, hI, Set.subset_inter hSs hSR, hwI⟩
  have hR := hwI.le_of_subset hvRs Set.inter_subset_left
  have hRe : Rs ∩ R = Rs := hR.2 (by omega)
  have hV := hvI.le_of_subset hvVs Set.inter_subset_left
  have hVe : Vs ∩ V = Vs := hV.2 (by omega)
  exact ⟨hVe ▸ Set.inter_subset_right, hRe ▸ Set.inter_subset_right⟩

/-- Zero entries of `B_f` stay zero in `A_f`. -/
theorem rawMat_eq_zero (K : Type*) [Field K] [Algebra k K] {f : F} {i j : Fin s}
    (h : P.B f i j = 0) : P.rawMat K f i j = 0 := by
  simp [rawMat, h, ncEval]

/-- `A_f` supported in the row block `u`: its other block projections vanish. -/
theorem blockProj_rawMat {τ : Type} [DecidableEq τ] (β : Fin s → τ) {f : F} {u : τ}
    (hf : ∀ i j, P.B f i j ≠ 0 → β i = u) (x : Fin s → Laur (SkewD k r)) (u' : τ) :
    blockProj β u' (P.rawMat k f *ᵥ x) = if u = u' then P.rawMat k f *ᵥ x else 0 := by
  funext i
  simp only [blockProj]
  by_cases hi : β i = u'
  · split_ifs with hu
    · rfl
    · simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [P.rawMat_eq_zero k (not_not.mp fun hB => hu ((hf i j hB).symm.trans hi)), zero_mul]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
    split_ifs with hu
    · subst hu
      simp only [mulVec, dotProduct]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [P.rawMat_eq_zero k (not_not.mp fun hB => hi (hf i j hB)), zero_mul]
    · rfl

/-- `A_f` supported in the variable block `v`: `A_f P_{v'}` is `A_f` or zero. -/
theorem rawMat_blockProj {τ' : Type} [DecidableEq τ'] (γ : Fin s → τ') {f : F} {v : τ'}
    (hf : ∀ i j, P.B f i j ≠ 0 → γ j = v) (x : Fin s → Laur (SkewD k r)) (v' : τ') :
    P.rawMat k f *ᵥ blockProj γ v' x = if v = v' then P.rawMat k f *ᵥ x else 0 := by
  funext i
  simp only [mulVec, dotProduct, blockProj]
  split_ifs with hv
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · simp only [mul_zero, zero_eq_mul]
      exact Or.inl (P.rawMat_eq_zero k (not_not.mp fun hB => hj ((hf i j hB).trans hv)))
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [P.rawMat_eq_zero k (not_not.mp fun hB => hv ((hf i j hB).symm.trans hj))]
      simp
    · simp

private theorem mulVec_rMul {A : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (x : Fin s → Laur (SkewD k r)) (o : Laur (SkewD k r)) : A *ᵥ rMul x o = rMul (A *ᵥ x) o := by
  funext i
  simp only [mulVec, dotProduct, rMul, Finset.sum_mul, mul_assoc]

/-- **The least maximizing pair, block splitting.** If each `B_f` is supported on one pair of row
and variable blocks, the least maximizing pair splits over the blocks. -/
theorem IsLeastMaxPair.split {d : ℤ} (hd : P.IsMaxValue d) {Vs Rs : Set (Fin s → Laur (SkewD k r))}
    (h : P.IsLeastMaxPair d Vs Rs) {τ τ' : Type} (β : Fin s → τ) (γ : Fin s → τ')
    [DecidableEq τ] [DecidableEq τ'] (hB : ∀ f, ∃ u v, ∀ i j, P.B f i j ≠ 0 → β i = u ∧ γ j = v) :
    (∀ x ∈ Rs, ∀ u, blockProj β u x ∈ Rs) ∧ ∀ x ∈ Vs, ∀ v, blockProj γ v x ∈ Vs := by
  obtain ⟨⟨hf, vV, vR, hvV, hvR, e⟩, hSs, hleast⟩ := h
  have hRc := isRClosed_of_isLattice hf.2.1
  have hVc := isRClosed_of_isLattice hf.1
  constructor
  · obtain ⟨l, hW⟩ := exists_isWin hf.2.1
    have hWin : IsWin l {x | x ∈ Rs ∧ ∀ u, blockProj β u x ∈ Rs} :=
      ⟨fun x hx => ⟨hW.1 hx, fun u => hW.1 (blockProj_mem_latOf_diagonal β u hx)⟩,
        fun x hx => hW.2 hx.1⟩
    have hRl := isLattice_of_isWin (isRClosed_projSet β hRc) hWin
    obtain ⟨vR', hvR'⟩ := hRl.exists_hasVol
    have hfeas : P.IsFeasible Vs {x | x ∈ Rs ∧ ∀ u, blockProj β u x ∈ Rs} := by
      refine ⟨hf.1, hRl, fun f x hx => ⟨hf.2.2 f x hx, fun u => ?_⟩⟩
      obtain ⟨u₀, v₀, hu⟩ := hB f
      rw [P.blockProj_rawMat β (fun i j hb => (hu i j hb).1) x u]
      split_ifs
      exacts [hf.2.2 f x hx, hRc.1]
    have hS' : latOf P.sigmaMat ⊆ {x | x ∈ Rs ∧ ∀ u, blockProj β u x ∈ Rs} :=
      fun x hx => ⟨hSs hx, fun u => hSs (blockProj_mem_latOf_diagonal β u hx)⟩
    have h1 := (hvR'.le_of_subset hvR fun x hx => hx.1).1
    have h2 := hd.1 _ _ _ _ hfeas hvV hvR'
    have hsub := (hleast _ _ ⟨hfeas, vV, vR', hvV, hvR', by omega⟩ hS').2
    exact fun x hx u => (hsub hx).2 u
  · obtain ⟨l, hW⟩ := exists_isWin hf.1
    set V'' := {x | x ∈ piLat s (-l) ∧ ∀ f, P.rawMat k f *ᵥ x ∈ Rs} with hV''
    have hc : IsRClosed V'' := by
      refine ⟨⟨(isRClosed_latOf _).1, fun f => by rw [mulVec_zero]; exact hRc.1⟩,
        fun x hx y hy => ⟨(isRClosed_latOf _).2.1 x hx.1 y hy.1, fun f => ?_⟩,
        fun x hx o ho => ⟨(isRClosed_latOf _).2.2 x hx.1 o ho, fun f => ?_⟩⟩
      · rw [mulVec_add]; exact hRc.2.1 _ (hx.2 f) _ (hy.2 f)
      · rw [mulVec_rMul]; exact hRc.2.2 _ (hx.2 f) o ho
    have hsub : Vs ⊆ V'' := fun x hx => ⟨hW.2 hx, fun f => hf.2.2 f x hx⟩
    have hVl := isLattice_of_isWin hc ⟨hW.1.trans hsub, fun x hx => hx.1⟩
    obtain ⟨vV'', hvV''⟩ := hVl.exists_hasVol
    have hfeas : P.IsFeasible V'' Rs := ⟨hVl, hf.2.1, fun f x hx => hx.2 f⟩
    have h1 := (hvV.le_of_subset hvV'' hsub)
    have h2 := hd.1 _ _ _ _ hfeas hvV'' hvR
    have heq : Vs = V'' := h1.2 (by omega)
    intro x hx v
    rw [heq]
    refine ⟨blockProj_mem_latOf_diagonal γ v (hW.2 hx), fun f => ?_⟩
    obtain ⟨u₀, v₀, hv⟩ := hB f
    rw [P.rawMat_blockProj γ (fun i j hb => (hv i j hb).2) x v]
    split_ifs
    exacts [hf.2.2 f x hx, hRc.1]

end OptData

end Counting
