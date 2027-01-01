module

public import SchubertCounting.Paper.CountingFPCanonState

/-!
# The rounds of the canonical form on codes

Starting from the empty list, round `j` of the full canonical form lists the words
selected at bound `j` (`SkewFields.canonUpTo`, `Counting.CanonFP.round_spec`). After the rounds
`0, …, D` the list is the set of canonical words (`Counting.CanonFP.runS_spec`) when the Hankel
rank is at most `D`; the rounds are polynomial-time (`Counting.CanonFP.runS_FP`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Submodule

/-- Distinct candidates have distinct words. -/
theorem candW_inj {g D : ℕ} {T : List (List (Fin g × Bool))} (hnd : T.Nodup) {t₁ t₂ : ℕ}
    (h₁ : t₁ < nCand g D) (h₂ : t₂ < nCand g D) (v₁ : ValidW T t₁) (v₂ : ValidW T t₂)
    (h : candW T t₁ = candW T t₂) : t₁ = t₂ := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; unfold nCand at h₁ h₂; omega
  have hne : ∀ t, t ≠ 0 → candW T t ≠ [] := fun t ht => by
    unfold candW; rw [dite_eq_right (by omega)]; simp
  rcases Nat.eq_zero_or_pos t₁ with e₁ | e₁ <;> rcases Nat.eq_zero_or_pos t₂ with e₂ | e₂
  · omega
  · exact absurd (h.symm.trans (by simp [candW, e₁])) (hne t₂ (by omega))
  · exact absurd (h.trans (by simp [candW, e₂])) (hne t₁ (by omega))
  · have i₁ := v₁.resolve_left (by omega)
    have i₂ := v₂.resolve_left (by omega)
    unfold candW at h
    rw [dite_eq_right (by omega), dite_eq_right (by omega)] at h
    obtain ⟨hw, hl⟩ := List.append_inj' h rfl
    rw [List.getD_eq_getElem _ _ i₁, List.getD_eq_getElem _ _ i₂] at hw
    have hi := (hnd.getElem_inj_iff).1 hw
    have hl' := congrArg letIdx (List.singleton_inj.1 hl)
    rw [letIdx_letOf, letIdx_letOf] at hl'
    have a₁ := Nat.div_add_mod (t₁ - 1) (2 * g)
    have a₂ := Nat.div_add_mod (t₂ - 1) (2 * g)
    rw [hi, hl'] at a₁
    omega

section Spec

variable {F : FieldCode} {z : List Bool} {g R d D : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
  {cmp : WordCmp} {r : List (Fin g × Bool) → List (Fin g × Bool) → Prop}
  [IsStrictTotalOrder (List (Fin g × Bool)) r]

/-- **A round of the canonical form on codes**: after words `T` whose candidates
contain the words selected at bound `k`, the round lists, without repetitions and in at most
`D` slots, exactly the words selected at bound `k`. -/
theorem round_spec (hd : d ≤ R)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v))
    (hrank : hankelRank Rp.eval ≤ D) {k : ℕ} {T : List (List (Fin g × Bool))} (hnd : T.Nodup)
    (hT : T.length ≤ D) (hTl : ∀ q ∈ T, q.length < D) (hlen : ∀ q ∈ T, q.length + 1 ≤ k)
    (hsub : ∀ p ∈ canonUpTo Rp.eval r k, IsCand T p) :
    let Tn := roundW (keptB F z (repCode F z g R Rp) cmp g R D (listCode g D T)) T (nCand g D)
    (∀ y, y ∈ Tn ↔ y ∈ canonUpTo Rp.eval r k) ∧ Tn.Nodup ∧
      nKept F z (repCode F z g R Rp) cmp g R D (listCode g D T) ≤ D := by
  intro Tn
  set P := padRep R Rp
  set kept := keptB F z (repCode F z g R Rp) cmp g R D (listCode g D T)
  have hP : P.eval = Rp.eval := funext (padRep_eval hd Rp)
  have hcandset : ∀ x, candW T '' {t' | t' < nCand g D ∧ (ValidW T t' ∧ r (candW T t') x)} =
      {y | IsCand T y ∧ r y x} := fun x => by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, isCand_iff hT]
    constructor
    · rintro ⟨t', ⟨ht', hv, hr⟩, rfl⟩
      exact ⟨⟨t', ht', hv, rfl⟩, hr⟩
    · rintro ⟨⟨t', ht', hv, rfl⟩, hr⟩
      exact ⟨t', ⟨ht', hv, hr⟩, rfl⟩
  have hkept : ∀ t < nCand g D, kept t = true ↔ ValidW T t ∧ (fun s => Rp.eval (candW T t ++ s))
      ∉ span (F.K z) ((fun q s => Rp.eval (q ++ s)) '' {y | IsCand T y ∧ r y (candW T t)}) := by
    intro t ht
    rw [keptB_iff Rp hd hT hTl hcmp ht, ← Set.image_image (vecW P) (candW T), hcandset,
      vecW_mem_span_iff, hP]
  have hmem : ∀ y, y ∈ Tn ↔ y ∈ canonUpTo Rp.eval r k := fun y => by
    rw [mem_roundW, mem_canonUpTo_iff_cand hsub hlen, isCand_iff hT]
    constructor
    · rintro ⟨t, ht, hk, rfl⟩
      exact ⟨⟨t, ht, ((hkept t ht).1 hk).1, rfl⟩, ((hkept t ht).1 hk).2⟩
    · rintro ⟨⟨t, ht, hv, rfl⟩, hn⟩
      exact ⟨t, ht, (hkept t ht).2 ⟨hv, hn⟩, rfl⟩
  have hnodup : Tn.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    have si := pickB_spec hi
    have sj := pickB_spec hj
    have e := candW_inj hnd si.1 sj.1 ((hkept _ si.1).1 si.2.1).1 ((hkept _ sj.1).1 sj.2.1).1 hij
    rw [← si.2.2, ← sj.2.2, e]
  refine ⟨hmem, hnodup, ?_⟩
  have hset : canonUpTo Rp.eval r k = ↑Tn.toFinset := Set.ext fun y => by
    rw [Finset.mem_coe, List.mem_toFinset, hmem]
  have := (ncard_le_of_linearIndependent
    (linearIndependent_canonUpTo (K := F.K z) (f := Rp.eval) (r := r) k) hrank).2
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup] at this
  simpa [Tn, roundW, nKept] using this

/-- The rounds `0, …, j - 1` on codes, from the empty list: the list code of the words selected
at bound `j - 1`. -/
theorem loopN_roundS (hd : d ≤ R)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v))
    (hrank : hankelRank Rp.eval ≤ D) (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) :
    ∀ j ≤ D + 1, ∃ T : List (List (Fin g × Bool)),
      loopN (fun _ c => roundS F z (repCode F z g R Rp) cmp g R D c) j (listCode g D []) =
        listCode g D T ∧ T.Nodup ∧ T.length ≤ D ∧ (∀ q ∈ T, q.length + 1 ≤ j) ∧
        (∀ p ∈ canonUpTo Rp.eval r j, IsCand T p) ∧
        (1 ≤ j → ∀ y, y ∈ T ↔ y ∈ canonUpTo Rp.eval r (j - 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp, cand_of_canonUpTo_zero, by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, hc, hnd, hT, hlen, hsub, -⟩ := ih (by omega)
    have hTl : ∀ q ∈ T, q.length < D := fun q hq => by have := hlen q hq; omega
    obtain ⟨hmem, hnd', hk⟩ := round_spec Rp hd hcmp hrank hnd hT hTl hlen hsub
    have hmem' : ∀ y, y ∈ roundW (keptB F z (repCode F z g R Rp) cmp g R D (listCode g D T)) T
        (nCand g D) ↔ y ∈ canonUpTo Rp.eval r j := hmem
    refine ⟨_, ?_, hnd', ?_, fun q hq => ?_, cand_of_canonUpTo_succ hR hmem', fun _ => hmem'⟩
    · rw [loopN_succ, hc, roundS_listCode hT hTl hk]
    · simpa [roundW, nKept] using hk
    · have := ((hmem' q).1 hq).1
      omega

end Spec

/-! ### All rounds -/

/-- The list code of the empty list. -/
def initS (g D : ℕ) : List Bool := ucode (D + 1) 0 ++ (List.range D).flatMap fun _ => emptyW g D

/-- The list code of the empty list. -/
theorem initS_eq (g D : ℕ) : initS g D = listCode g D [] := by
  unfold initS listCode
  simp [emptyW_eq]

/-- **The rounds `0, …, D` of the canonical form on codes.** -/
def runS (F : FieldCode) (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) : List Bool :=
  loopN (fun _ c => roundS F z s cmp g R D c) (D + 1) (initS g D)

section RunSpec

variable {F : FieldCode} {z : List Bool} {g R d D : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
  {cmp : WordCmp} {r : List (Fin g × Bool) → List (Fin g × Bool) → Prop}
  [IsStrictTotalOrder (List (Fin g × Bool)) r]

/-- **The canonical words on codes**: when the Hankel rank is at most `D`, the
rounds give the list code of the canonical words, without repetitions. -/
theorem runS_spec (hd : d ≤ R)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v))
    (hrank : hankelRank Rp.eval ≤ D) (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hwf : WellFounded fun p q => (fun s => Rp.eval (p ++ s)) ≠ 0 ∧ r p q) :
    ∃ T : List (List (Fin g × Bool)), runS F z (repCode F z g R Rp) cmp g R D = listCode g D T ∧
      T.Nodup ∧ T.length ≤ D ∧ (∀ q ∈ T, q.length ≤ D) ∧ ∀ y, y ∈ T ↔ y ∈ canonSet Rp.eval r := by
  obtain ⟨T, hc, hnd, hT, hlen, -, hmem⟩ := loopN_roundS Rp hd hcmp hrank hR (D + 1) le_rfl
  obtain ⟨hfin, hcard⟩ := ncard_le_of_linearIndependent
    (linearIndependent_canonSet (K := F.K z) (f := Rp.eval) (r := r)) hrank
  have he := canonUpTo_eq_canonSet hR hwf hfin (k := D) (by omega)
  refine ⟨T, by rw [runS, initS_eq]; exact hc, hnd, hT, fun q hq => by have := hlen q hq; omega,
    fun y => ?_⟩
  rw [hmem (by omega) y, Nat.add_sub_cancel, he]

end RunSpec

variable {F : FieldCode} {Z S : List Bool → List Bool} {G Rr Dd : List Bool → ℕ}
  {cmp : List Bool → WordCmp}

/-- The list code of the empty list is polynomial-time. -/
theorem initS_FP (hG : UnaryFn G) (hD : UnaryFn Dd) : (fun q => initS (G q) (Dd q)) ∈ FP :=
  Cobham.appendFn_mem_FP (ucode_FP (hD.add (UnaryFn.const 1)) (UnaryFn.const 0))
    (flatMap_range_mem_FP' hD (emptyW_FP (hG.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)))

/-- **The rounds on codes are polynomial-time.** -/
theorem runS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) (hD : UnaryFn Dd) :
    (fun q => runS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q)) ∈ FP := by
  have h2 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst (pairFst y))) ∈ FP :=
    fun h => mem_FP_comp ctx₂_mem_FP h
  have hA : (fun y : List Bool => pairSnd (pairFst y)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact loopN_mem_FP (step := fun q _ c =>
    roundS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) c)
    (roundS_FP hcmp (h2 hZ) (h2 hS) (hG.comp ctx₂_mem_FP) (hR.comp ctx₂_mem_FP)
      (hD.comp ctx₂_mem_FP) hA) (initS_FP hG hD) (hD.add (UnaryFn.const 1))
    ((hD.add (UnaryFn.const 1)).add (hD.mul (hD.mul (((UnaryFn.const 2).mul hG).add
      (UnaryFn.const 1))))) (fun _ _ _ _ => length_roundS _ _ _ _ _ _ _ _) fun q => by
      rw [initS_eq, length_listCode [] (by simp)]

end CanonFP

end Counting
