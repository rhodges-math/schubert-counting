module

public import SchubertCounting.Paper.CountingRankGenField
public import SchubertCounting.Paper.CountingDigitsTrialOpt
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Leastness after extending constants (for the least maximizing pair)

On extending constants further, the same iteration proves minimality over the extension. Two
minimizing substitutions can be compared over a common finite extension, where the pairs must
coincide. In particular the pair is fixed by all automorphisms of the field of definition over
`𝕜`. Feasibility and the lattice containments descend as well.

For a finite extension `K` of the finite field `𝕜` with a minimizing substitution, the extension
of the least maximizing pair over `𝔻` is contained in every pair over `𝔻_K` attaining `d` with
`Σ𝒪^s ⊆ R` (`extendSet_subset_K`). The intersection of the conjugates of such a pair under
`Aut(K/𝕜)` attains `d` (sums and intersections, with the volume bound over `K`), is stable, hence
descends (`subset_extendSet_desc`) to a pair over `𝔻` attaining `d`, which contains the least pair.

* `galImg τ V`: the conjugate of a set of columns; `IsMaxPairK`: pairs over `𝔻_K` attaining `d`;
* `IsMaxPairK.galImg`, `IsMaxPairK.inter`: conjugates and intersections;
* `extendSet_subset_K`: **leastness over `K`**.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r s : ℕ} {K : Type} [Field K] [Algebra k K]

/-- The conjugate `τ(V)` of a set of columns over `𝔻_K`. -/
noncomputable def galImg (τ : K ≃ₐ[k] K) (V : Set (Fin s → Laur (SkewD K r))) :
    Set (Fin s → Laur (SkewD K r)) :=
  galVec τ '' V

/-- `τ τ⁻¹ = 1` on columns. -/
theorem galVec_symm (τ : K ≃ₐ[k] K) (x : Fin s → Laur (SkewD K r)) :
    galVec τ (galVec τ.symm x) = x :=
  funext fun p => galL_symm τ (x p)

/-- `σ (τ x) = (στ) x` on columns. -/
theorem galVec_mul (σ τ : K ≃ₐ[k] K) (x : Fin s → Laur (SkewD K r)) :
    galVec σ (galVec τ x) = galVec (σ * τ) x := by
  funext p
  refine laur_ext fun a => ?_
  simp only [galVec, galL, coeffL_mapL]
  exact Subtype.ext (MNSeries.ext (funext fun g => rfl))

/-- `τ(latOf G) = latOf (τ G)`. -/
theorem galImg_latOf (τ : K ≃ₐ[k] K) (G : Matrix (Fin s) (Fin s) (Laur (SkewD K r))) :
    galImg τ (latOf G) = latOf (G.map (galL τ)) :=
  image_latOf (galL τ) (galL τ.symm) (fun _ hx => isIntL_mapL hx) (fun _ hx => isIntL_mapL hx)
    (galL_symm τ) G

/-- Conjugates keep volumes. -/
theorem HasVol.galImg (τ : K ≃ₐ[k] K) {V : Set (Fin s → Laur (SkewD K r))} {v : ℤ}
    (h : HasVol V v) : HasVol (galImg τ V) v := by
  obtain ⟨G, -, rfl, hG⟩ := h
  exact ⟨_, hG.mapL.isUnit, (galImg_latOf τ G).symm, hG.mapL⟩

/-- Matrices over `𝔻` commute with `τ`. -/
theorem galVec_mulVec_extend (τ : K ≃ₐ[k] K) (A : Matrix (Fin s) (Fin s) (Laur (SkewD k r)))
    (x : Fin s → Laur (SkewD K r)) :
    galVec τ (A.map (extendL K r) *ᵥ x) = A.map (extendL K r) *ᵥ galVec τ x := by
  funext p
  simp only [galVec, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, galL_extendL]

namespace OptData

variable {F : Type} [Fintype F] (P : OptData k r s F)

/-- A pair over `𝔻_K` attaining `d`, with `Σ𝒪^s ⊆ R`. -/
def IsMaxPairK (K : Type) [Field K] [Algebra k K] (d : ℤ) (V R : Set (Fin s → Laur (SkewD K r))) :
    Prop :=
  IsFeasPair (P.rawMat K) V R ∧ (∃ vV vR, HasVol V vV ∧ HasVol R vR ∧ vR - vV = d) ∧
    latOf (P.sigmaMat.map (extendL K r)) ⊆ R

omit [Fintype F] in
/-- Conjugates of pairs attaining `d` attain `d`. -/
theorem IsMaxPairK.galImg {d : ℤ} {V R : Set (Fin s → Laur (SkewD K r))}
    (h : P.IsMaxPairK K d V R) (τ : K ≃ₐ[k] K) :
    P.IsMaxPairK K d (Counting.galImg τ V) (Counting.galImg τ R) := by
  obtain ⟨⟨_, _, hA⟩, ⟨vV, vR, hV, hR, e⟩, hS⟩ := h
  refine ⟨⟨(hV.galImg τ).isLattice, (hR.galImg τ).isLattice, ?_⟩,
    ⟨vV, vR, hV.galImg τ, hR.galImg τ, e⟩, fun x hx => ?_⟩
  · rintro f _ ⟨x, hx, rfl⟩
    refine ⟨_, hA f x hx, ?_⟩
    rw [rawMat_extend, galVec_mulVec_extend]
  · refine ⟨galVec τ.symm x, hS ?_, galVec_symm τ x⟩
    obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨galVec τ.symm c, fun i => isIntL_mapL (hc i), ?_⟩
    exact galVec_mulVec_extend τ.symm _ c

variable {h : ℕ} {Y : F → Matrix (Fin h) (Fin h) K}

/-- Intersections of pairs attaining `d` attain `d` (given the volume bound over `K`). -/
theorem IsMaxPairK.inter (hh : 0 < h) {d : ℤ} (hY : IsOrdDet (P.secondPencil K Y) (h * d))
    {V R V' R' : Set (Fin s → Laur (SkewD K r))} (h₁ : P.IsMaxPairK K d V R)
    (h₂ : P.IsMaxPairK K d V' R') : P.IsMaxPairK K d (V ∩ V') (R ∩ R') := by
  obtain ⟨hf, ⟨vV, vR, hV, hR, e⟩, hS⟩ := h₁
  obtain ⟨hf', ⟨vV', vR', hV', hR', e'⟩, hS'⟩ := h₂
  obtain ⟨-, hI, vI, wI, hvI, hwI, eI⟩ := opt_latSum_inter (A := P.rawMat K) (m := d)
    (fun _ _ _ _ hf hv hr => P.volume_bound_K hh hY hf hv hr) hf hf' hV hR hV' hR' e e'
  exact ⟨hI, ⟨vI, wI, hvI, hwI, eI⟩, Set.subset_inter hS hS'⟩

/-- Intersections with finitely many conjugates. -/
theorem IsMaxPairK.inter_galImg (hh : 0 < h) {d : ℤ} (hY : IsOrdDet (P.secondPencil K Y) (h * d))
    {V R : Set (Fin s → Laur (SkewD K r))} (hVR : P.IsMaxPairK K d V R)
    (S : Finset (K ≃ₐ[k] K)) :
    P.IsMaxPairK K d {x | x ∈ V ∧ ∀ τ ∈ S, x ∈ Counting.galImg τ V}
      {x | x ∈ R ∧ ∀ τ ∈ S, x ∈ Counting.galImg τ R} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hVR
  | insert a S ha ih =>
    have e : ∀ W : Set (Fin s → Laur (SkewD K r)),
        {x | x ∈ W ∧ ∀ τ ∈ insert a S, x ∈ Counting.galImg τ W} =
          {x | x ∈ W ∧ ∀ τ ∈ S, x ∈ Counting.galImg τ W} ∩ Counting.galImg a W := by
      intro W
      ext x
      simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [e, e]
    exact ih.inter P hh hY (hVR.galImg P a)

omit [Fintype F] in
/-- `extendSet` is monotone. -/
theorem extendSet_mono {V W : Set (Fin s → Laur (SkewD k r))} (h : V ⊆ W) :
    extendSet K V ⊆ extendSet K W :=
  rSpan_min (isRClosed_rSpan _) ((Set.image_mono h).trans (subset_rSpan _))

/-- **Leastness over `K`.** For `𝕜` finite and a minimizing substitution over a finite extension
`K`, the extension of the least maximizing pair over `𝔻` lies in every pair over `𝔻_K` attaining
`d` with `Σ𝒪^s ⊆ R`. -/
theorem extendSet_subset_K [Finite k] [FiniteDimensional k K] (hh : 0 < h) {d : ℤ}
    (hY : IsOrdDet (P.secondPencil K Y) (h * d))
    {Vs Rs : Set (Fin s → Laur (SkewD k r))} (hL : P.IsLeastMaxPair d Vs Rs)
    {V R : Set (Fin s → Laur (SkewD K r))} (hVR : P.IsMaxPairK K d V R) :
    extendSet K Vs ⊆ V ∧ extendSet K Rs ⊆ R := by
  classical
  have : Finite K := Module.finite_of_finite k
  have : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  set V'' := {x | x ∈ V ∧ ∀ τ ∈ (Finset.univ : Finset (K ≃ₐ[k] K)), x ∈ Counting.galImg τ V}
  set R'' := {x | x ∈ R ∧ ∀ τ ∈ (Finset.univ : Finset (K ≃ₐ[k] K)), x ∈ Counting.galImg τ R}
  have h'' : P.IsMaxPairK K d V'' R'' := hVR.inter_galImg P hh hY Finset.univ
  -- stability under every `σ`
  have hst : ∀ W : Set (Fin s → Laur (SkewD K r)), ∀ (σ : K ≃ₐ[k] K) x,
      x ∈ {x | x ∈ W ∧ ∀ τ ∈ (Finset.univ : Finset (K ≃ₐ[k] K)), x ∈ Counting.galImg τ W} →
      galVec σ x ∈ {x | x ∈ W ∧ ∀ τ ∈ (Finset.univ : Finset (K ≃ₐ[k] K)),
        x ∈ Counting.galImg τ W} := by
    intro W σ x hx
    have hτ : ∀ τ, galVec σ x ∈ Counting.galImg τ W := fun τ => by
      obtain ⟨w, hw, hwx⟩ := hx.2 (σ⁻¹ * τ) (Finset.mem_univ _)
      exact ⟨w, hw, by rw [← hwx, galVec_mul, ← mul_assoc, mul_inv_cancel, one_mul]⟩
    refine ⟨?_, fun τ _ => hτ τ⟩
    obtain ⟨w, hw, hwx⟩ := hx.2 σ⁻¹ (Finset.mem_univ _)
    rw [← hwx, galVec_mul, mul_inv_cancel]
    convert hw using 1
    funext p
    exact laur_ext fun a => Subtype.ext (MNSeries.ext (funext fun g => rfl))
  -- descent of `(V'', R'')`
  have hdesc : ∀ W : Set (Fin s → Laur (SkewD K r)), IsLattice W →
      (∀ (σ : K ≃ₐ[k] K) x, x ∈ W → galVec σ x ∈ W) →
      W = extendSet K {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ W} ∧
        ∃ v, HasVol {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ W} v ∧
          HasVol W v := by
    intro W hW hWs
    have hc := isRClosed_of_isLattice hW
    have heq : W = extendSet K {y : Fin s → Laur (SkewD k r) |
        (fun p => extendL K r (y p)) ∈ W} :=
      (subset_extendSet_desc hc hWs).antisymm (rSpan_min hc fun _ ⟨y, hy, he⟩ => he ▸ hy)
    obtain ⟨l, hl⟩ := exists_isWin hW
    have hdc : IsRClosed {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ W} := by
      refine ⟨?_, fun x hx y hy => ?_, fun x hx o ho => ?_⟩
      · show (fun p => extendL K r ((0 : Fin s → Laur (SkewD k r)) p)) ∈ W
        convert hc.1 using 1
        funext p; simp
      · show (fun p => extendL K r ((x + y) p)) ∈ W
        convert hc.2.1 _ hx _ hy using 1
        funext p; simp
      · show (fun p => extendL K r (rMul x o p)) ∈ W
        convert hc.2.2 _ hx (extendL K r o) (isIntL_mapL ho) using 1
        funext p; simp [rMul]
    have hwin : IsWin l {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ W} := by
      refine ⟨fun y hy => hl.1 ?_, fun y hy => ?_⟩
      · rw [mem_piLat] at hy ⊢
        intro i t ht
        rw [extendL_eq_mapL, coeffL_mapL, hy i t ht, map_zero]
      · exact mem_piLat_of_map (extendD_injective (K := K) (r := r)) (hl.2 hy)
    obtain ⟨G, hG, hGe⟩ := isLattice_of_isWin hdc hwin
    obtain ⟨v, hv⟩ := (isLattice_of_isWin hdc hwin).exists_hasVol
    refine ⟨heq, v, hv, ?_⟩
    obtain ⟨G', -, hG'e, hG'v⟩ := hv
    rw [heq, ← hG'e, extendSet_latOf]
    exact ⟨_, hG'v.mapL.isUnit, rfl, hG'v.mapL⟩
  obtain ⟨⟨hVl, hRl, hA⟩, ⟨vV, vR, hvV, hvR, e⟩, hS⟩ := h''
  obtain ⟨hVe, wV, hwV, hwV'⟩ := hdesc V'' hVl (hst V)
  obtain ⟨hRe, wR, hwR, hwR'⟩ := hdesc R'' hRl (hst R)
  have hmk : P.IsMaximizing d {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ V''}
      {y | (fun p => extendL K r (y p)) ∈ R''} := by
    refine ⟨⟨hwV.isLattice, hwR.isLattice, fun f x hx => ?_⟩, wV, wR, hwV, hwR, ?_⟩
    · have := hA f _ hx
      rw [rawMat_extend, extendL_eq_mapL, map_mulVec_mapL] at this
      simpa [extendL_eq_mapL] using this
    · rw [← HasVol.unique hvV hwV', ← HasVol.unique hvR hwR', e]
  have hSk : latOf P.sigmaMat ⊆ {y | (fun p => extendL K r (y p)) ∈ R''} := by
    rintro _ ⟨c, hc, rfl⟩
    refine hS ⟨fun p => extendL K r (c p), fun i => isIntL_mapL (hc i), ?_⟩
    rw [extendL_eq_mapL, map_mulVec_mapL]
  obtain ⟨hV1, hR1⟩ := hL.2.2 _ _ hmk hSk
  refine ⟨(extendSet_mono hV1).trans ?_, (extendSet_mono hR1).trans ?_⟩
  · rw [← hVe]; exact fun x hx => hx.1
  · rw [← hRe]; exact fun x hx => hx.1

end OptData

end Counting
