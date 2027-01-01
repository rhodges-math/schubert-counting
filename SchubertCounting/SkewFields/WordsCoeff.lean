module

public import SchubertCounting.SkewFields.Words

/-! # Coefficients of words: deletion and the two groups

* `SkewFields.CentralCoeffs.wordCoeff_deleteLast`: the coefficient of `J_ℓ f` at the word `w` is
  the coefficient of `f` at the string `w ℓ` (zero if `w ℓ` is unreduced).
* `SkewFields.CentralCoeffs.free k a`: for `G = F` at costs `a`, `K₀ = k`, and the coefficient at
  `w` is the ordinary coefficient (`SkewFields.CentralCoeffs.free_coeffAt`).
* `SkewFields.CentralCoeffs.ext k a`: for `G = F × ℤ`, `K₀ = k((z))`, and the
  coefficient at `w` is the series `∑_j f([w] z^j) z^j`
  (`SkewFields.CentralCoeffs.coeff_ext_coeffAt`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function

variable {ι : Type*}

/-- `w ℓ` is reduced exactly when `w` is reduced and does not end in `ℓ⁻¹`. -/
theorem isReduced_append_singleton {w : Word ι} {ℓ : ι × Bool} :
    FreeGroup.IsReduced (w ++ [ℓ]) ↔
      FreeGroup.IsReduced w ∧ w.getLast? ≠ some (letterInv ℓ) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_append]
  simp only [List.isChain_singleton, true_and, List.head?_cons, Option.mem_def,
    Option.some.injEq, forall_eq']
  refine and_congr_right fun _ => ?_
  constructor
  · intro h e
    have := h _ e
    simp [letterInv] at this
  · intro h x hx h1
    by_contra h2
    apply h
    rw [hx]
    congr 1
    refine Prod.ext h1 ?_
    simp only [letterInv]
    revert h2
    cases x.2 <;> cases ℓ.2 <;> simp

section Deletion

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {P : FreeProj ι G} {k : Type*} [Field k] [DecidableEq ι]

/-- Deleting a final `ℓ` moves the part over `w ℓ` to the part over `w`, for reduced `w` not ending
in `ℓ⁻¹`. -/
theorem restrictFree_deleteLast {w : Word ι} {ℓ : ι × Bool} (hw : FreeGroup.IsReduced w)
    (hl : w.getLast? ≠ some (letterInv ℓ)) (f : MNSeries G k) :
    restrictFree P (FreeGroup.mk w) (deleteLast P ℓ f) =
      restrictFree P (FreeGroup.mk (w ++ [ℓ])) f * MNSeries.of (P.letter ℓ)⁻¹ := by
  ext g
  rw [coeff_restrictFree, MNSeries.coeff_mul_of, inv_inv, coeff_restrictFree, coeff_deleteLast]
  have hπ : P.π (g * P.letter ℓ) = P.π g * FreeGroup.mk [ℓ] := by
    rw [map_mul, FreeProj.letter, P.π_σ]
  by_cases hg : P.π g = FreeGroup.mk w
  · have hend : ¬EndsIn P g (letterInv ℓ) := by
      rw [EndsIn, hg, FreeGroup.toWord_mk, hw.reduce_eq]; exact hl
    rw [ite_eq_left hg, ite_eq_right hend,
      ite_eq_left (by rw [hπ, hg, FreeGroup.mul_mk])]
  · rw [ite_eq_right hg, ite_eq_right]
    rw [hπ, ← FreeGroup.mul_mk]
    exact fun h => hg (mul_right_cancel h)

omit [MulLeftMono G] in
/-- After deleting a final `ℓ` there is no part over a reduced word ending in `ℓ⁻¹`. -/
theorem restrictFree_deleteLast_of_getLast {w : Word ι} {ℓ : ι × Bool}
    (hw : FreeGroup.IsReduced w) (hl : w.getLast? = some (letterInv ℓ)) (f : MNSeries G k) :
    restrictFree P (FreeGroup.mk w) (deleteLast P ℓ f) = 0 := by
  ext g
  rw [coeff_restrictFree, coeff_deleteLast, MNSeries.coeff_zero]
  by_cases hg : P.π g = FreeGroup.mk w
  · have hend : EndsIn P g (letterInv ℓ) := by
      rw [EndsIn, hg, FreeGroup.toWord_mk, hw.reduce_eq]; exact hl
    rw [ite_eq_left hg, ite_eq_left hend]
  · rw [ite_eq_right hg]

end Deletion

namespace CentralCoeffs

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {P : FreeProj ι G} {k K : Type*} [Field k] [Field K] (C : CentralCoeffs P k K)
  [DecidableEq ι]

/-- Deleting a final letter shifts the coefficient function: `(J_ℓ f)(w) = f(w ℓ)`. -/
theorem wordCoeff_deleteLast (ℓ : ι × Bool) (f : MNSeries G k) (w : Word ι) :
    C.wordCoeff (deleteLast P ℓ f) w = C.wordCoeff f (w ++ [ℓ]) := by
  by_cases hw : FreeGroup.IsReduced w
  · by_cases hl : w.getLast? = some (letterInv ℓ)
    · rw [C.wordCoeff_of_not_isReduced (fun h => (isReduced_append_singleton.mp h).2 hl),
        C.wordCoeff_of_isReduced hw, coeffAt_eq_iff, restrictFree_deleteLast_of_getLast hw hl,
        map_zero, mul_zero]
    · rw [C.wordCoeff_of_isReduced hw,
        C.wordCoeff_of_isReduced (isReduced_append_singleton.mpr ⟨hw, hl⟩), coeffAt_eq_iff,
        restrictFree_deleteLast hw hl, C.restrictFree_eq, ← FreeGroup.mul_mk, map_mul, map_mul]
      have hE := C.isCentral_emb (C.coeffAt (FreeGroup.mk w * FreeGroup.mk [ℓ]) f)
      rw [FreeProj.letter, mul_assoc, mul_assoc, hE.mul_comm,
        ← mul_assoc (MNSeries.of (P.σ (FreeGroup.mk [ℓ])) : MNSeries G k), ← map_mul,
        mul_inv_cancel, map_one, one_mul]
  · rw [C.wordCoeff_of_not_isReduced hw,
      C.wordCoeff_of_not_isReduced (fun h => hw (isReduced_append_singleton.mp h).1)]

end CentralCoeffs

variable [LinearOrder ι] [WellFoundedLT ι] (k : Type*) [Field k] (a : ι → ℤ)

/-- For `G = F` the central coefficients are the constants `k`. -/
def CentralCoeffs.free : CentralCoeffs (costProj a) k k where
  emb := MNSeries.C
  isCentral_emb c g hg := by
    rw [MNSeries.C_apply, MNSeries.coeff_single] at hg
    by_cases h1 : g = 1
    · rw [h1, map_one]; rfl
    · exact absurd (ite_eq_right h1) hg
  exists_emb h hh := ⟨h.coeff 1, by
    ext g
    rw [MNSeries.C_apply, MNSeries.coeff_single]
    by_cases hg : g = 1
    · rw [ite_eq_left hg, hg]
    · rw [ite_eq_right hg]
      by_contra hne
      exact hg (costProj_π_eq_one.mp (hh g (Ne.symm hne)))⟩

/-- For the free group, the central coefficient at `w` is the ordinary coefficient at `w`. -/
theorem CentralCoeffs.free_coeffAt [DecidableEq ι] (w : FreeGroup ι)
    (f : MNSeries (CostGroup ι a) k) :
    (CentralCoeffs.free k a).coeffAt w f = f.coeff ((costProj a).σ w) := by
  have h := congrArg (fun s => MNSeries.coeff s 1) ((CentralCoeffs.free k a).emb_coeffAt w f)
  simp only [MNSeries.coeff_of_mul, inv_inv, mul_one, coeff_restrictFree, (costProj a).π_σ,
    ite_true] at h
  exact (MNSeries.coeff_single_same _ _).symm.trans h

/-- For `G = F × ℤ` the central coefficients are `K₀ = k((z))`. -/
def CentralCoeffs.ext : CentralCoeffs (ExtGroup.proj a) k (Laurent k) where
  emb := ExtGroup.zEmb k a
  isCentral_emb c g hg := by
    rw [← ExtGroup.mk_word_zexp g, ExtGroup.coeff_zEmb_mk] at hg
    by_cases hw : ExtGroup.word g = 1
    · exact hw
    · exact absurd (ite_eq_right hw) hg
  exists_emb h hh := by
    have hpwo : (support fun j => h.coeff (ExtGroup.zHom a j)).IsPWO := by
      refine (Set.isWF_iff_no_descending_seq.mpr fun f hf hmem => ?_).isPWO
      exact Set.isWF_iff_no_descending_seq.mp h.isPWO_support.isWF (ExtGroup.zHom a ∘ f)
        (ExtGroup.zHom_strictMono.comp_strictAnti hf) hmem
    refine ⟨⟨fun j => h.coeff (ExtGroup.zHom a j), hpwo⟩, ?_⟩
    ext g
    rw [← ExtGroup.mk_word_zexp g, ExtGroup.coeff_zEmb_mk]
    by_cases hw : ExtGroup.word g = 1
    · rw [ite_eq_left hw, hw]; rfl
    · rw [ite_eq_right hw]
      by_contra hne
      exact hw (hh _ (Ne.symm hne))

/-- For `F × ℤ`, the central coefficient at `w` has coefficient `f([w] z^j)` at `z^j`. -/
theorem CentralCoeffs.coeff_ext_coeffAt [DecidableEq ι] (w : FreeGroup ι)
    (f : MNSeries (ExtGroup ι a) k) (j : ℤ) :
    ((CentralCoeffs.ext k a).coeffAt w f).coeff (Multiplicative.ofAdd j) =
      f.coeff (ExtGroup.mk a w j) := by
  have h := congrArg (fun s => MNSeries.coeff s (ExtGroup.mk a 1 j))
    ((CentralCoeffs.ext k a).emb_coeffAt w f)
  have hm : (ExtGroup.proj a).σ w * ExtGroup.mk a 1 j = ExtGroup.mk a w j :=
    ExtGroup.ext_iff'.mpr ⟨by simp [ExtGroup.word_mul, ExtGroup.proj_σ],
      by simp [ExtGroup.zexp_mul, ExtGroup.proj_σ]⟩
  simp only [MNSeries.coeff_of_mul, inv_inv, hm, coeff_restrictFree, ExtGroup.proj_π,
    ExtGroup.word_mk, ite_true] at h
  rw [← h]
  change _ = (ExtGroup.zEmb k a _).coeff _
  rw [ExtGroup.coeff_zEmb_mk, ite_eq_left rfl]

end SkewFields
