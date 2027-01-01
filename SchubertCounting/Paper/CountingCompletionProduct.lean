module

public import SchubertCounting.Paper.CountingCompletionProdTerm

/-!
# Multiplication by a series in the old space

`ℳ = 𝕜((F × ℤ))` with central coefficients `K₀ = 𝕜((z))`; `B ∈ 𝕜((F))` enters through
`Counting.constEmb`. The old space `V` is a finite-dimensional space of functions on words that
vanish on unreduced words and is closed under the first-letter parts (`Counting.firstPart`),
as in the canonical completion.

* `Counting.cutRed_mem`: `V` is closed under `R_p` for reduced `p`.
* `Counting.restTerm_mem_oldSpan`: `R_p ∂_p((A - A_p)B) ∈ K₀V` (recovered from finitely
  many suffix evaluations, coefficient by coefficient).
* **`Counting.productOld`**: the derivatives of `AB` span at most `(1 + |𝒜|) S` dimensions modulo
  `K₀V`, where `S` is the Hankel rank of `A` over `K₀` and the factor `1 + |𝒜|` counts the
  last-letter records (`Option (ι × Bool)`).
-/

@[expose] public section

namespace Counting

open SkewFields

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ} {k : Type*} [Field k]

/-- The part of `g` supported on the words beginning with `ℓ`. -/
def firstPart (ℓ : ι × Bool) (g : Word ι → k) : Word ι → k :=
  fun s => if s.head? = some ℓ then g s else 0

omit [WellFoundedLT ι] in
/-- `m` is the inverse letter of `ℓ` iff the pair `ℓ m` is not reduced. -/
theorem inv_letter_iff (ℓ m : ι × Bool) : m = (ℓ.1, !ℓ.2) ↔ ¬ (ℓ.1 = m.1 → ℓ.2 = m.2) := by
  rcases ℓ with ⟨l1, l2⟩
  rcases m with ⟨m1, m2⟩
  by_cases h : l1 = m1 <;> cases l2 <;> cases m2 <;> simp [h, eq_comm]

omit [WellFoundedLT ι] in
/-- **`V` is closed under `R_p`** for reduced `p`. -/
theorem cutRed_mem (V : Submodule k (Word ι → k))
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) {p : Word ι} (hp : FreeGroup.IsReduced p)
    {g : Word ι → k} (hg : g ∈ V) : cutRed k p g ∈ V := by
  rw [cutRed_eq_last k hp]
  rcases p.getLast? with _ | ℓ
  · convert hg using 1
    funext s
    rw [Option.toList_none, cutRed_apply, List.nil_append]
    split_ifs with hs
    · rfl
    · exact (hVred g hg s hs).symm
  · convert V.sub_mem hg (hVpart g hg (ℓ.1, !ℓ.2)) using 1
    funext s
    rw [Option.toList_some, cutRed_apply, Pi.sub_apply, firstPart]
    rcases s with _ | ⟨m, t⟩
    · simp [FreeGroup.IsReduced.singleton]
    · have key : FreeGroup.IsReduced ([ℓ] ++ m :: t) ↔
          (ℓ.1 = m.1 → ℓ.2 = m.2) ∧ FreeGroup.IsReduced (m :: t) := List.isChain_cons_cons
      have hi := inv_letter_iff ℓ m
      simp only [key, List.head?_cons, Option.some_inj]
      by_cases hm : FreeGroup.IsReduced (m :: t)
      · by_cases hR : ℓ.1 = m.1 → ℓ.2 = m.2
        · rw [ite_eq_left (key.2 ⟨hR, hm⟩), ite_eq_right (fun h => hi.1 h hR), sub_zero]
        · rw [ite_eq_right (fun h => hR (key.1 h).1), ite_eq_left (hi.2 hR), sub_self]
      · simp [hm, hVred g hg _ hm]

/-- The coefficient function on `F × ℤ` is injective. -/
theorem wordCoeff_ext_injective : Function.Injective (CentralCoeffs.ext k a).wordCoeff :=
  fun X Y h => MNSeries.ext (funext fun x => by
    have h1 := congrArg (fun G => coeffL (G (ExtGroup.word x).toWord) (ExtGroup.zexp x)) h
    simp only [CentralCoeffs.wordCoeff_of_isReduced _ FreeGroup.isReduced_toWord,
      FreeGroup.mk_toWord] at h1
    rw [coeffL, coeffL, CentralCoeffs.coeff_ext_coeffAt, CentralCoeffs.coeff_ext_coeffAt,
      ExtGroup.mk_word_zexp] at h1
    exact h1)

/-- Finite `K₀`-combinations of coefficient functions are coefficient functions. -/
theorem wordCoeff_sum_emb {J : Type*} (s : Finset J) (c : J → Laurent k)
    (X : J → MNSeries (ExtGroup ι a) k) :
    ∑ i ∈ s, c i • (CentralCoeffs.ext k a).wordCoeff (X i) =
      (CentralCoeffs.ext k a).wordCoeff (∑ i ∈ s, (CentralCoeffs.ext k a).emb (c i) * X i) := by
  funext w
  simp [Finset.sum_apply, CentralCoeffs.wordCoeff_sum, CentralCoeffs.wordCoeff_emb_mul]

/-- `R_p ∂_p((A - A_p)B)`. -/
noncomputable def restTerm (p : Word ι) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) : Word ι → Laurent k :=
  cutRed (Laurent k) p (wordDeriv ((CentralCoeffs.ext k a).wordCoeff
    ((A - prefixPart p A) * constEmb a k B)) p)

/-- **`R_p ∂_p((A - A_p)B)` lies in `K₀V`**. -/
theorem restTerm_mem_oldSpan (V : Submodule k (Word ι → k)) [FiniteDimensional k V]
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) (hB : ∀ v, wordDeriv ((CentralCoeffs.free k a).wordCoeff B) v ∈ V)
    {p : Word ι} (hp : FreeGroup.IsReduced p) : restTerm p A B ∈ oldSpan (K := k) V := by
  classical
  refine mem_oldSpan_of_coeffL V _ fun j => ?_
  set c : ExtGroup ι a → k := fun x => (A - prefixPart p A).coeff x
  set G : ExtGroup ι a → Word ι → k := fun x =>
    if p <+: (ExtGroup.word x).toWord ∨ ExtGroup.zexp x ≠ j then 0 else
      cutRed k p (wordDeriv ((CentralCoeffs.free k a).wordCoeff B)
        ((ExtGroup.word x)⁻¹ * FreeGroup.mk p).toWord)
  have hc : ∀ x, p <+: (ExtGroup.word x).toWord → c x = 0 := fun x hx => by
    simp only [c, MNSeries.coeff_sub, coeff_prefixPart, ite_eq_left hx, sub_self]
  have hzero : ∀ s x, ¬ FreeGroup.IsReduced (p ++ s) → G x s = 0 := fun s x hs => by
    simp only [G]
    split_ifs
    · rfl
    · rw [cutRed_apply, ite_eq_right hs]
  have hterm : ∀ s x, FreeGroup.IsReduced (p ++ s) → c x * G x s = c x *
      if ExtGroup.zexp x = j then B.coeff (CostGroup.ofFreeGroup a
        ((ExtGroup.word x)⁻¹ * FreeGroup.mk (p ++ s))) else 0 := fun s x hs => by
    by_cases hpre : p <+: (ExtGroup.word x).toWord
    · rw [hc x hpre, zero_mul, zero_mul]
    by_cases hz : ExtGroup.zexp x = j
    · obtain ⟨e1, e2⟩ := cancel_suffix hp hpre hs
      simp only [G, hpre, hz, ne_eq, not_true_eq_false, or_self, ite_false, ite_true,
        cutRed_apply, ite_eq_left hs, wordDeriv_apply, e1]
      rw [CentralCoeffs.wordCoeff_of_isReduced _ e2, CentralCoeffs.free_coeffAt]
      rfl
    · simp only [G, hz, ne_eq, not_false_eq_true, or_true, ite_true, ite_false, Pi.zero_apply]
  have key : (fun s => coeffL (restTerm p A B s) j) = fun s => ∑ᶠ x, c x * G x s := by
    funext s
    rw [restTerm, cutRed_apply]
    by_cases hs : FreeGroup.IsReduced (p ++ s)
    · rw [ite_eq_left hs, wordDeriv_apply, CentralCoeffs.wordCoeff_of_isReduced _ hs, coeffL,
        CentralCoeffs.coeff_ext_coeffAt, coeff_mul_constEmb]
      exact finsum_congr fun x => (hterm s x hs).symm
    · rw [ite_eq_right hs]
      simp [hzero s _ hs, coeffL_zero]
  rw [key]
  refine finsum_mem V c G (fun x => ?_) (fun s => ?_)
  · simp only [G]
    split_ifs
    · exact V.zero_mem
    · exact cutRed_mem V hVred hVpart hp (hB _)
  · by_cases hs : FreeGroup.IsReduced (p ++ s)
    · refine (MNSeries.finite_mulTerms (A - prefixPart p A) (constEmb a k B)
        (ExtGroup.mk a (FreeGroup.mk (p ++ s)) j)).subset fun x hx => ?_
      rw [Function.mem_support, hterm s x hs, ← mul_constEmb_term] at hx
      exact hx
    · simp [hzero s _ hs]

/-- The image modulo `K₀V` of `R_r((∂_p A) B)` for a reduced `p` with last-letter record `r`. -/
noncomputable def recordImage (V : Submodule k (Word ι → k)) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) (r : Option (ι × Bool))
    (p : {p : Word ι // FreeGroup.IsReduced p ∧ p.getLast? = r}) :
    (Word ι → Laurent k) ⧸ oldSpan (K := k) V :=
  (oldSpan (K := k) V).mkQ (cutRed (Laurent k) r.toList
    ((CentralCoeffs.ext k a).wordCoeff (derivSeries p.1 A * constEmb a k B)))

/-- The images for one record span at most the Hankel rank of `A` over `K₀`. -/
theorem rank_recordImage_le (V : Submodule k (Word ι → k)) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) (r : Option (ι × Bool)) :
    Module.rank (Laurent k) (Submodule.span (Laurent k) (Set.range (recordImage V A B r))) ≤
      Module.rank (Laurent k) (derivSpan ((CentralCoeffs.ext k a).wordCoeff A)) := by
  classical
  refine (rank_span_le_of_rel
    (fun p : {p : Word ι // FreeGroup.IsReduced p ∧ p.getLast? = r} =>
      wordDeriv ((CentralCoeffs.ext k a).wordCoeff A) p.1) _ fun c hc => ?_).trans
    (Submodule.rank_mono (Submodule.span_mono ?_))
  · rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc ⊢
    have hc' : ∑ i ∈ c.support,
        c i • (CentralCoeffs.ext k a).wordCoeff (derivSeries i.1 A) = 0 := by
      rw [← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [wordCoeff_derivSeries]
    rw [wordCoeff_sum_emb] at hc'
    have hF0 : (CentralCoeffs.ext k a).wordCoeff 0 = 0 :=
      funext fun w => CentralCoeffs.wordCoeff_zero _ w
    have hZ := wordCoeff_ext_injective (hc'.trans hF0.symm)
    have e : ∑ i ∈ c.support, c i • recordImage V A B r i =
        ((oldSpan (K := k) V).mkQ ∘ₗ cutRed (Laurent k) r.toList)
          (∑ i ∈ c.support,
            c i • (CentralCoeffs.ext k a).wordCoeff (derivSeries i.1 A * constEmb a k B)) := by
      simp only [map_sum, map_smul, recordImage, LinearMap.comp_apply]
    rw [e, wordCoeff_sum_emb]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, hZ, zero_mul, hF0, map_zero]
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, rfl⟩

/-- **Multiplication by a series in the old space.** Let `A ∈ ℳ` have Hankel rank
`S` over `K₀` and let all derivatives of `B ∈ 𝕜((F))` lie in the old space `V`. Then the
derivatives of `AB` span at most `(1 + |𝒜|) S` dimensions modulo `K₀V`. -/
theorem productOld [Fintype ι] (V : Submodule k (Word ι → k)) [FiniteDimensional k V]
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) (A : MNSeries (ExtGroup ι a) k)
    (B : SeriesField k ι a) (hB : ∀ v, wordDeriv ((CentralCoeffs.free k a).wordCoeff B) v ∈ V) :
    Module.rank (Laurent k) ((derivSpan ((CentralCoeffs.ext k a).wordCoeff
        (A * constEmb a k B))).map (oldSpan (K := k) V).mkQ) ≤
      Fintype.card (Option (ι × Bool)) *
        Module.rank (Laurent k) (derivSpan ((CentralCoeffs.ext k a).wordCoeff A)) := by
  classical
  have hle : (derivSpan ((CentralCoeffs.ext k a).wordCoeff (A * constEmb a k B))).map
      (oldSpan (K := k) V).mkQ ≤ Finset.univ.sup fun r =>
        Submodule.span (Laurent k) (Set.range (recordImage V A B r)) := by
    rw [derivSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    by_cases hp : FreeGroup.IsReduced p
    · have h0 : (oldSpan (K := k) V).mkQ (restTerm p A B) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (restTerm_mem_oldSpan V hVred hVpart A B hB hp)
      have hmem : (oldSpan (K := k) V).mkQ (wordDeriv ((CentralCoeffs.ext k a).wordCoeff
          (A * constEmb a k B)) p) = recordImage V A B p.getLast? ⟨p, hp, rfl⟩ := by
        rw [wordDeriv_mul_split, map_add]
        change _ + (oldSpan (K := k) V).mkQ (restTerm p A B) = _
        rw [h0, add_zero, recordImage, cutRed_eq_last (Laurent k) hp]
      exact Finset.le_sup (f := fun r => Submodule.span (Laurent k)
        (Set.range (recordImage V A B r))) (Finset.mem_univ p.getLast?)
          (Submodule.subset_span ⟨⟨p, hp, rfl⟩, hmem.symm⟩)
    · have hz : wordDeriv ((CentralCoeffs.ext k a).wordCoeff (A * constEmb a k B)) p = 0 :=
        funext fun s => by
          rw [wordDeriv_apply, CentralCoeffs.wordCoeff_of_not_isReduced _
            fun h => hp (h.infix (List.prefix_append p s).isInfix)]
          rfl
      rw [hz, map_zero]
      exact Submodule.zero_mem _
  calc _ ≤ Module.rank (Laurent k) ↥(Finset.univ.sup fun r =>
        Submodule.span (Laurent k) (Set.range (recordImage V A B r))) := Submodule.rank_mono hle
    _ ≤ ∑ r, Module.rank (Laurent k)
        (Submodule.span (Laurent k) (Set.range (recordImage V A B r))) := rank_finset_sup_le _ _
    _ ≤ Finset.univ.card • Module.rank (Laurent k)
        (derivSpan ((CentralCoeffs.ext k a).wordCoeff A)) :=
      Finset.sum_le_card_nsmul _ _ _ fun r _ => rank_recordImage_le V A B r
    _ = _ := by rw [Finset.card_univ, nsmul_eq_mul]

end Counting
