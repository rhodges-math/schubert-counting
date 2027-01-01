module

public import SchubertCounting.Paper.CountingMarshRietschPredecessor

/-! # The induction of Lemma 4.38 through predecessors

Following the proof of Lemma 4.38, which adapts [MR04, Proposition 5.2], every flag of
`B⁺P_{τ_(j)}E•` arises from a unique choice, through step `j`, of a distinguished subexpression
with arbitrary product and of its parameters. At step `j` the flag has a unique predecessor
(Lemma 4.37(ii)), the predecessor has unique choices by induction, and the replacements of the
subspace of dimension `i_j` are the flags `G_{j-1} x_{i_j}(r) P_{s_{i_j}} E•`, `r ∈ D`
(Lemma 4.37(i)). Writing `G_{j-1} = L P_ρ`, these are the permitted choices at step `j`: if
`ρ s_{i_j} > ρ`, then `r = 0` selects `s_{i_j}` and `r ≠ 0` omits it with `q_j = r⁻¹`
(`y(q) E• = x(q⁻¹) P_s E•` after `G_{j-1}`); if `ρ s_{i_j} < ρ`, the letter is a descent and is
selected with `c_j = r`.

Choices are recorded positionally: `st k` is the step and `p k` the parameter at position `k`
(positions counted from `0`); only the positions `k < j` matter for `chartPrefix … j`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

namespace MarshRietsch

/-- The permutation contributed by a step: `s_i` at a selection, `1` at an omission. -/
def letterStepPerm (i : Fin (n - 1)) : DeodharStep → Equiv.Perm (Fin n)
  | .stay => 1
  | _ => adjSwap i

/-- The condition on the partial product `ρ` for a step: `ρ s_i > ρ` for a selection that
increases the length and for an omission, `ρ s_i < ρ` for a descent. -/
def StepAllowed (ρ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : DeodharStep → Prop
  | .down => ρ (letterRight i) < ρ (letterLeft i)
  | _ => ρ (letterLeft i) < ρ (letterRight i)

/-- The coordinate `r` of Lemma 4.37(i) of a step: `0` for an increasing selection, `q⁻¹` for an
omission with parameter `q`, and `c` for a descent with parameter `c`. -/
def stepCoord : DeodharStep → D → D
  | .up, _ => 0
  | .stay, t => t⁻¹
  | .down, t => t

/-- Appending one letter multiplies the positional product by its factor. -/
theorem positionProd_append_single (w : List (Fin (n - 1))) (st : List DeodharStep)
    (hl : st.length = w.length) (i : Fin (n - 1)) (x : DeodharStep) (p : ℕ → D) :
    positionProd (w ++ [i]) (st ++ [x]) p = positionProd w st p * stepMatrix i x (p w.length) := by
  induction w generalizing st p with
  | nil =>
    cases st with
    | nil => simp [positionProd]
    | cons _ _ => simp at hl
  | cons a w ih =>
    cases st with
    | nil => simp at hl
    | cons y st =>
      simp only [List.cons_append, positionProd, List.length_cons]
      rw [ih st (by simpa using hl), Matrix.mul_assoc]

/-- Appending one letter to a valid sequence of steps is valid exactly when the new step is
allowed at the partial product. -/
theorem deodharValid_append_single (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1)))
    (st : List DeodharStep) (hl : st.length = w.length) (i : Fin (n - 1)) (x : DeodharStep) :
    DeodharValid σ (w ++ [i]) (st ++ [x]) ↔
      DeodharValid σ w st ∧ StepAllowed (σ * deodharPerm w st) i x := by
  induction w generalizing σ st with
  | nil =>
    cases st with
    | nil => cases x <;> simp [DeodharValid, StepAllowed, deodharPerm]
    | cons _ _ => simp at hl
  | cons a w ih =>
    cases st with
    | nil => simp at hl
    | cons y st =>
      cases y <;> simp only [List.cons_append, DeodharValid, deodharPerm,
        ih _ st (by simpa using hl), mul_assoc, and_assoc]

end MarshRietsch

/-- The product `G_j` of the factors chosen through step `j`, with step `st k` and parameter
`p k` at position `k < j`. -/
noncomputable def chartPrefix (word : List (Fin (n - 1))) (st : ℕ → DeodharStep) (p : ℕ → D)
    (j : ℕ) : Matrix (Fin n) (Fin n) D :=
  positionProd (word.take j) ((List.range j).map st) p

/-- The choices through step `j` are permitted: they form a distinguished subexpression of the
prefix (each step allowed at its partial product), with nonzero parameters at omissions. -/
def ChartPrefixValid (word : List (Fin (n - 1))) (st : ℕ → DeodharStep) (p : ℕ → D) (j : ℕ) :
    Prop :=
  DeodharValid 1 (word.take j) ((List.range j).map st) ∧ ∀ k < j, st k = .stay → p k ≠ 0

private theorem take_succ_eq {j : ℕ} (hj : j < word.length) :
    word.take (j + 1) = word.take j ++ [word[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

private theorem range_succ_map (st : ℕ → DeodharStep) (j : ℕ) :
    (List.range (j + 1)).map st = (List.range j).map st ++ [st j] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private theorem length_take_of_lt {j : ℕ} (hj : j < word.length) : (word.take j).length = j := by
  rw [List.length_take]; omega

/-- `G_{j+1} = G_j g_{j+1}`. -/
theorem chartPrefix_succ (st : ℕ → DeodharStep) (p : ℕ → D) {j : ℕ} (hj : j < word.length) :
    chartPrefix word st p (j + 1) = chartPrefix word st p j * stepMatrix word[j] (st j) (p j) := by
  rw [chartPrefix, chartPrefix, take_succ_eq hj, range_succ_map,
    positionProd_append_single _ _ (by rw [List.length_map, List.length_range,
      length_take_of_lt hj]), length_take_of_lt hj]

/-- The choices through step `j + 1` are permitted exactly when those through step `j` are and
the step at `j` is allowed at the partial product, with a nonzero parameter at an omission. -/
theorem chartPrefixValid_succ (st : ℕ → DeodharStep) (p : ℕ → D) {j : ℕ}
    (hj : j < word.length) :
    ChartPrefixValid word st p (j + 1) ↔ ChartPrefixValid word st p j ∧
      StepAllowed (deodharPerm (word.take j) ((List.range j).map st)) word[j] (st j) ∧
      (st j = .stay → p j ≠ 0) := by
  rw [ChartPrefixValid, ChartPrefixValid, take_succ_eq hj, range_succ_map,
    deodharValid_append_single _ _ _ (by rw [List.length_map, List.length_range,
      length_take_of_lt hj]), one_mul]
  constructor
  · rintro ⟨⟨hv, ha⟩, hnz⟩
    exact ⟨⟨hv, fun k hk => hnz k (by omega)⟩, ha, hnz j (by omega)⟩
  · rintro ⟨⟨hv, hnz⟩, ha, hj'⟩
    refine ⟨⟨hv, ha⟩, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hnz k hk
    · exact hj'

/-- `G_j = L_j P_ρ` with `L_j` lower unitriangular, where `ρ` is the partial product of the
choices through step `j`. -/
theorem chartPrefix_lower (st : ℕ → DeodharStep) (p : ℕ → D) {j : ℕ}
    (hv : DeodharValid 1 (word.take j) ((List.range j).map st)) :
    ∃ L, IsLowerUni L ∧ chartPrefix word st p j =
      L * permBlock (deodharPerm (word.take j) ((List.range j).map st)) := by
  have h := permBlock_mul_deodharProd (Q := D) 1 (word.take j) ((List.range j).map st)
    (compressParams ((List.range j).map st) p)
  rw [permBlock_one, Matrix.one_mul, one_mul] at h
  exact ⟨_, isLowerUni_deodharLower hv _, (positionProd_eq _ _ _).trans h⟩

/-- Permitted choices through step `j` are permitted through every earlier step. -/
theorem ChartPrefixValid.mono {st : ℕ → DeodharStep} {p : ℕ → D} {j k : ℕ}
    (h : ChartPrefixValid word st p j) (hk : k ≤ j) : ChartPrefixValid word st p k := by
  refine ⟨?_, fun i hi => h.2 i (by omega)⟩
  have h1 := deodharValid_take h.1 k
  rwa [List.take_take, ← List.map_take, List.take_range, min_eq_left hk] at h1

/-- `G_j` only depends on the steps and on the parameters of the steps other than increasing
selections, at the positions `k < j`. -/
theorem chartPrefix_congr {st st' : ℕ → DeodharStep} {p p' : ℕ → D} {j : ℕ}
    (hst : ∀ k < j, st k = st' k) (hp : ∀ k < j, st k ≠ .up → p k = p' k) :
    chartPrefix word st p j = chartPrefix word st' p' j := by
  have hl : (List.range j).map st = (List.range j).map st' :=
    List.map_congr_left fun k hk => hst k (List.mem_range.mp hk)
  rw [chartPrefix, chartPrefix, ← hl]
  refine positionProd_congr _ fun k hk hup => ?_
  have hk' : k < j := by simpa using hk
  exact hp k hk' (by simpa using hup)

private theorem sameFlag_refl' (X : Matrix (Fin n) (Fin n) D) : SameFlag X X :=
  (matrixFlagSetoid n D).iseqv.refl X

private theorem sameFlag_symm' {X Y : Matrix (Fin n) (Fin n) D} (h : SameFlag X Y) :
    SameFlag Y X :=
  (matrixFlagSetoid n D).iseqv.symm h

private theorem sameFlag_trans' {X Y Z : Matrix (Fin n) (Fin n) D} (h : SameFlag X Y)
    (h' : SameFlag Y Z) : SameFlag X Z :=
  (matrixFlagSetoid n D).iseqv.trans h h'

/-- Each factor `g` gives, after `H`, the replacement `H x_i(r) P_{s_i} E•` of Lemma 4.37(i)
with `r = stepCoord g`: `P_s = x(0) P_s`, `y(q) E• = x(q⁻¹) P_s E•`, and `x(c) P_s`. -/
theorem sameFlag_shear_perm_stepMatrix (H : Matrix (Fin n) (Fin n) D) (i : Fin (n - 1))
    (x : DeodharStep) (t : D) (ht : x = .stay → t ≠ 0) :
    SameFlag (H * shear (letterLeft i) (letterRight i) (stepCoord x t) * permBlock (adjSwap i))
      (H * stepMatrix i x t) := by
  have hlr := letterLeft_ne_letterRight i
  cases x with
  | up => exact ⟨1, inUpperBorel_one, by simp [stepCoord, stepMatrix, shear_zero]⟩
  | down => exact ⟨1, inUpperBorel_one, by simp [stepCoord, stepMatrix, Matrix.mul_assoc]⟩
  | stay =>
    have hu : IsUnit t := (ht rfl).isUnit
    have hinv : (↑hu.unit⁻¹ : D) = t⁻¹ := by rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    have hB := inUpperBorel_swap_shears i hu
    rw [hinv] at hB
    refine ⟨_, hB, ?_⟩
    simp only [stepCoord, stepMatrix, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permBlock _) (permBlock _), permBlock_adjSwap_mul_self,
      Matrix.one_mul, ← Matrix.mul_assoc (shear _ _ _), shear_mul_shear hlr, add_neg_cancel,
      shear_zero, Matrix.one_mul]

private theorem step_unique {ρ : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {x x' : DeodharStep}
    {t t' : D} (ha : StepAllowed ρ i x) (ha' : StepAllowed ρ i x') (ht : x = .stay → t ≠ 0)
    (ht' : x' = .stay → t' ≠ 0) (h : stepCoord x t = stepCoord x' t') :
    x = x' ∧ (x ≠ .up → t = t') := by
  cases x <;> cases x' <;> simp only [StepAllowed, stepCoord] at ha ha' h
  · exact ⟨rfl, fun h => (h rfl).elim⟩
  · exact absurd h.symm (inv_ne_zero (ht' rfl))
  · exact absurd ha' (lt_asymm ha)
  · exact absurd h (inv_ne_zero (ht rfl))
  · exact ⟨rfl, fun _ => inv_inj.mp h⟩
  · exact absurd ha' (lt_asymm ha)
  · exact absurd ha' (lt_asymm ha)
  · exact absurd ha' (lt_asymm ha)
  · exact ⟨rfl, fun _ => h⟩

private theorem differsOnlyIn_right {X Y Y' : Matrix (Fin n) (Fin n) D} {k : ℕ}
    (h : DiffersOnlyIn X Y k) (hY : ∀ m, flagSubspace Y' m = flagSubspace Y m) :
    DiffersOnlyIn X Y' k :=
  ⟨fun m hm => (hY m).trans (h.1 m hm), fun hk => h.2 ((hY k).symm.trans hk)⟩

private theorem exists_step (ρ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (t : D) :
    ∃ (x : DeodharStep) (u : D), stepCoord x u = t ∧ StepAllowed ρ i x ∧
      (x = .stay → u ≠ 0) := by
  have hne : ρ (letterLeft i) ≠ ρ (letterRight i) :=
    fun h => letterLeft_ne_letterRight i (ρ.injective h)
  by_cases hasc : ρ (letterLeft i) < ρ (letterRight i)
  · by_cases ht : t = 0
    · exact ⟨.up, 0, ht.symm, hasc, fun h => DeodharStep.noConfusion h⟩
    · exact ⟨.stay, t⁻¹, inv_inv t, hasc, fun _ => inv_ne_zero ht⟩
  · exact ⟨.down, t, rfl, lt_of_le_of_ne (not_lt.mp hasc) hne.symm,
      fun h => DeodharStep.noConfusion h⟩

/-- **The induction of Lemma 4.38.** Along a reduced word, for every `j ≤ ℓ`: every permitted
choice through step `j` gives a flag of `B⁺P_{τ_(j)}E•`; every flag of `B⁺P_{τ_(j)}E•` arises
from a permitted choice; and the flag determines the steps and the parameters of all steps
other than increasing selections. -/
theorem chart_prefix_induction (hred : (cs).IsReduced word) (j : ℕ) (hj : j ≤ word.length) :
    (∀ (st : ℕ → DeodharStep) (p : ℕ → D), ChartPrefixValid word st p j →
      InUpperOrbit (wordPerm (word.take j)) (chartPrefix word st p j)) ∧
    (∀ X : Matrix (Fin n) (Fin n) D, InUpperOrbit (wordPerm (word.take j)) X →
      ∃ (st : ℕ → DeodharStep) (p : ℕ → D), ChartPrefixValid word st p j ∧
        SameFlag (chartPrefix word st p j) X) ∧
    (∀ (st st' : ℕ → DeodharStep) (p p' : ℕ → D), ChartPrefixValid word st p j →
      ChartPrefixValid word st' p' j →
      SameFlag (chartPrefix word st p j) (chartPrefix word st' p' j) →
      ∀ k < j, st k = st' k ∧ (st k ≠ .up → p k = p' k)) := by
  induction j with
  | zero =>
    refine ⟨fun st p _ => ⟨1, 1, inUpperBorel_one, inUpperBorel_one, ?_⟩,
      fun X hX => ?_, fun _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
    · simp [chartPrefix, positionProd, wordPerm, permBlock_one]
    · obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hX
      refine ⟨fun _ => .up, fun _ => 0, ⟨by simp [DeodharValid], fun k hk => absurd hk
        (Nat.not_lt_zero k)⟩, b₁ * b₂, hb₁.mul hb₂, ?_⟩
      simp [chartPrefix, positionProd, wordPerm, permBlock_one]
  | succ j ih =>
    have hjl : j < word.length := hj
    obtain ⟨hOrb, hEx, hUn⟩ := ih hjl.le
    set jf : Fin word.length := ⟨j, hjl⟩
    set i := word[j]
    have hlr := letterLeft_ne_letterRight i
    have hOrb' : ∀ (st : ℕ → DeodharStep) (p : ℕ → D), ChartPrefixValid word st p (j + 1) →
        InUpperOrbit (wordPerm (word.take (j + 1))) (chartPrefix word st p (j + 1)) := by
      intro st p hV
      obtain ⟨hVj, -, hnz⟩ := (chartPrefixValid_succ st p hjl).mp hV
      have hH := hOrb st p hVj
      rw [chartPrefix_succ st p hjl]
      exact ((predecessor_replacements hred jf hH).2.2 _).of_sameFlag
        (sameFlag_shear_perm_stepMatrix _ i (st j) (p j) hnz)
    refine ⟨hOrb', fun X hX => ?_, fun st st' p p' hV hV' hS => ?_⟩
    · obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hX
      have hpred := (predecessor_unique hred jf hb₁).1
      obtain ⟨st, p, hV, hS⟩ := hEx _ hpred.1
      have hH := hOrb st p hV
      have hd : DiffersOnlyIn (chartPrefix word st p j)
          (b₁ * permBlock (wordPerm (word.take (j + 1)))) (letterRight i).val := by
        have h := hpred.2.2.symm
        exact ⟨fun m hm => (h.1 m hm).trans (hS.flagSubspace_eq m),
          fun hk => h.2 (hk.trans (hS.flagSubspace_eq _).symm)⟩
      obtain ⟨t, ht⟩ := ((predecessor_replacements hred jf hH).1 _
        (InUpperOrbit.isUnit hpred.2.1)).mp hd
      set ρ := deodharPerm (word.take j) ((List.range j).map st)
      obtain ⟨x, u, hxu, hall, hnz⟩ := exists_step ρ i t
      set st₁ := Function.update st j x
      set p₁ := Function.update p j u
      have hst₁ : ∀ k < j, st₁ k = st k := fun k hk => Function.update_of_ne hk.ne _ _
      have hp₁ : ∀ k < j, p₁ k = p k := fun k hk => Function.update_of_ne hk.ne _ _
      have hx₁ : st₁ j = x := Function.update_self _ _ _
      have hu₁ : p₁ j = u := Function.update_self _ _ _
      have hl : (List.range j).map st₁ = (List.range j).map st :=
        List.map_congr_left fun k hk => hst₁ k (List.mem_range.mp hk)
      have hG : chartPrefix word st₁ p₁ j = chartPrefix word st p j :=
        chartPrefix_congr hst₁ fun k hk _ => hp₁ k hk
      have hV₁ : ChartPrefixValid word st₁ p₁ (j + 1) := by
        refine (chartPrefixValid_succ st₁ p₁ hjl).mpr ⟨⟨?_, fun k hk hs => ?_⟩, ?_, ?_⟩
        · rw [hl]; exact hV.1
        · rw [hp₁ k hk]; exact hV.2 k hk (by rw [← hst₁ k hk]; exact hs)
        · rw [hl, hx₁]; exact hall
        · rw [hx₁, hu₁]; exact hnz
      refine ⟨st₁, p₁, hV₁, ?_⟩
      rw [chartPrefix_succ st₁ p₁ hjl, hG, hx₁, hu₁]
      have h1 := sameFlag_symm' (sameFlag_shear_perm_stepMatrix (chartPrefix word st p j) i x u
        hnz)
      rw [hxu] at h1
      exact sameFlag_trans' (sameFlag_trans' h1 ht) ⟨b₂, hb₂, rfl⟩
    · obtain ⟨hVj, ha, hnz⟩ := (chartPrefixValid_succ st p hjl).mp hV
      obtain ⟨hVj', ha', hnz'⟩ := (chartPrefixValid_succ st' p' hjl).mp hV'
      set H := chartPrefix word st p j
      set H' := chartPrefix word st' p' j
      have hH := hOrb st p hVj
      have hH' := hOrb st' p' hVj'
      have hZ := sameFlag_shear_perm_stepMatrix H i (st j) (p j) hnz
      have hZ' := sameFlag_shear_perm_stepMatrix H' i (st' j) (p' j) hnz'
      rw [← chartPrefix_succ st p hjl] at hZ
      rw [← chartPrefix_succ st' p' hjl] at hZ'
      obtain ⟨b₁, b₂, hb₁, hb₂, hZe⟩ := hOrb' st p hV
      have hAZ : SameFlag (b₁ * permBlock (wordPerm (word.take (j + 1))))
          (chartPrefix word st p (j + 1)) := ⟨b₂, hb₂, hZe⟩
      have hpredOf (K : Matrix (Fin n) (Fin n) D) (hK : InUpperOrbit (wordPerm (word.take j)) K)
          (r : D) (hKZ : SameFlag (K * shear (letterLeft i) (letterRight i) r *
            permBlock (adjSwap i)) (chartPrefix word st p (j + 1))) :
          SameFlag (b₁ * permBlock (wordPerm (word.take j))) K := by
        refine (predecessor_unique hred jf hb₁).2 K ⟨hK, ⟨b₁, 1, hb₁, inUpperBorel_one,
          by rw [Matrix.mul_one]⟩, ?_⟩
        have d1 := differsOnlyIn_shear_perm i hK.isUnit r (sameFlag_refl' _)
        refine (differsOnlyIn_right d1 fun m => ?_).symm
        rw [← hKZ.flagSubspace_eq m, hAZ.flagSubspace_eq m]
      have hP := hpredOf H hH _ hZ
      have hP' := hpredOf H' hH' _ (sameFlag_trans' hZ' (sameFlag_symm' hS))
      have hHH' := sameFlag_trans' (sameFlag_symm' hP) hP'
      have hun := hUn st st' p p' hVj hVj' hHH'
      have hHeq : H = H' := chartPrefix_congr (fun k hk => (hun k hk).1)
        fun k hk hup => (hun k hk).2 hup
      have hl : (List.range j).map st = (List.range j).map st' :=
        List.map_congr_left fun k hk => (hun k (List.mem_range.mp hk)).1
      have hZ'H : SameFlag (chartPrefix word st' p' (j + 1))
          (H * shear (letterLeft i) (letterRight i) (stepCoord (st' j) (p' j)) *
            permBlock (adjSwap i)) := by
        rw [hHeq]; exact sameFlag_symm' hZ'
      have hr := eq_of_sameFlag_shear_perm i hH.isUnit
        (sameFlag_trans' hZ (sameFlag_trans' hS hZ'H))
      rw [← hl] at ha'
      obtain ⟨hx, hpx⟩ := step_unique ha ha' hnz hnz' hr
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hun k hk
      · exact ⟨hx, hpx⟩

end Counting
