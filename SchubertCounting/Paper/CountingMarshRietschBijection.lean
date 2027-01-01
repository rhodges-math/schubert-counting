module

public import SchubertCounting.Paper.CountingMarshRietschInduction

/-! # Lemma 4.38(i): the bijection onto the open Richardson variety

The proof follows the induction of Lemma 4.38 through predecessors (Lemma 4.37,
`chart_prefix_induction`): at `j = ℓ`, every flag of `B⁺P_τE•` arises from a unique
distinguished subexpression with arbitrary product and its parameters. Restricting with the
normal form `G_ℓ = L_ℓ P_{γ_(ℓ)}` of (4.40), the flag lies in `R°_{γ,τ}` exactly when the
subexpression has product `γ`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

private theorem subexpression_ext {e e' : Subexpression word} (h : e.choices = e'.choices) :
    e = e' := by
  obtain ⟨ch, hl⟩ := e
  obtain ⟨ch', hl'⟩ := e'
  simp only at h
  subst h
  rfl

/-- The steps of a subexpression as a function of the position (`up` beyond the word). -/
def subexprStepAt (e : Subexpression word) (k : ℕ) : DeodharStep :=
  (subexprSteps e).getD k .up

/-- Read along the word, the steps of a subexpression are its steps. -/
theorem map_range_subexprStepAt (e : Subexpression word) :
    (List.range word.length).map (subexprStepAt e) = subexprSteps e := by
  apply List.ext_getElem
  · simp [length_subexprSteps]
  · intro k h₁ h₂
    simp [subexprStepAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- The step of a subexpression at a position of the word. -/
theorem subexprStepAt_eq (e : Subexpression word) {k : ℕ} (hk : k < word.length) :
    subexprStepAt e k = (subexprSteps e)[k]'(by rw [length_subexprSteps]; exact hk) := by
  rw [subexprStepAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_subexprSteps]; exact hk), Option.getD_some]

private theorem chartPrefix_subexpr (e : Subexpression word) (p : ℕ → D) :
    chartPrefix word (subexprStepAt e) p word.length = positionProd word (subexprSteps e) p := by
  rw [chartPrefix, List.take_length, map_range_subexprStepAt]

private theorem marshRietschPrefix_full (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) :
    marshRietschPrefix e q c word.length =
      positionProd word (subexprSteps e) (marshRietschParams e q c) := by
  rw [marshRietschPrefix_eq_positionProd, List.take_length,
    List.take_of_length_le (le_of_eq (length_subexprSteps e))]

/-- A distinguished subexpression with parameters `q_j ∈ Dˣ`, `c_j ∈ D` is a permitted choice
through the last step. -/
theorem chartPrefixValid_subexpr (e : Subexpression word) (hd : IsDistinguished cs e)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
    ChartPrefixValid word (subexprStepAt e) (marshRietschParams e q c) word.length := by
  refine ⟨?_, fun k hk hs => ?_⟩
  · rw [List.take_length, map_range_subexprStepAt]
    exact (isDistinguished_iff_deodharValid e).mp hd
  · have hk' : k < (subexprSteps e).length := by rw [length_subexprSteps]; exact hk
    have hs' : (subexprSteps e)[k] = .stay := by
      rw [← subexprStepAt_eq e hk]; exact hs
    have hom : (⟨k, hk⟩ : Fin word.length) ∈ subexprOmissions e := by
      have h := getElem_subexprSteps e ⟨k, hk⟩
      change (subexprSteps e)[k] = _ at h
      rw [hs'] at h
      by_contra hno
      simp only [hno, ↓reduceIte] at h
      split_ifs at h
    rw [(marshRietsch_at_omission e q c hom).2]
    exact Units.ne_zero _

/-- `G_j` is the product of the chart steps of the subexpression through step `j`. -/
theorem marshRietschPrefix_eq_chartPrefix (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) {j : ℕ} (hj : j ≤ word.length) :
    marshRietschPrefix e q c j =
      chartPrefix word (subexprStepAt e) (marshRietschParams e q c) j := by
  rw [marshRietschPrefix_eq_positionProd, chartPrefix, ← map_range_subexprStepAt,
    ← List.map_take, List.take_range, min_eq_left hj]

/-- Along a reduced word, `G_j E•` lies in `B⁺P_{τ_(j)}E•` (the induction of Lemma 4.38). -/
theorem inUpperOrbit_marshRietschPrefix (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {j : ℕ} (hj : j ≤ word.length) :
    InUpperOrbit (wordPerm (word.take j)) (marshRietschPrefix e q c j) := by
  rw [marshRietschPrefix_eq_chartPrefix e q c hj]
  exact (chart_prefix_induction hred j hj).1 _ _ ((chartPrefixValid_subexpr e hd q c).mono hj)

/-- A flag represented by a Marsh–Rietsch product determines the distinguished subexpression
and all its parameters. -/
theorem marshRietsch_injective (hred : (cs).IsReduced word) {e e' : Subexpression word}
    (hd : IsDistinguished cs e) (hd' : IsDistinguished cs e')
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    (q' : subexprOmissions e' → Dˣ) (c' : subexprDescents e' → D)
    (h : SameFlag (marshRietschPrefix e q c word.length)
      (marshRietschPrefix e' q' c' word.length)) :
    ∃ he : e = e', he ▸ q = q' ∧ he ▸ c = c' := by
  rw [marshRietschPrefix_full, marshRietschPrefix_full, ← chartPrefix_subexpr,
    ← chartPrefix_subexpr] at h
  have hun := (chart_prefix_induction hred word.length le_rfl).2.2 _ _ _ _
    (chartPrefixValid_subexpr e hd q c) (chartPrefixValid_subexpr e' hd' q' c') h
  have hst : subexprSteps e = subexprSteps e' := by
    rw [← map_range_subexprStepAt, ← map_range_subexprStepAt]
    exact List.map_congr_left fun k hk => (hun k (List.mem_range.mp hk)).1
  have hch : e.choices = e'.choices := by
    rw [← map_stepSelects_stepsFrom 1 word e.choices e.length_choices,
      ← map_stepSelects_stepsFrom 1 word e'.choices e'.length_choices]
    exact congrArg (List.map stepSelects) hst
  have hee := subexpression_ext hch
  subst hee
  refine ⟨rfl, funext fun j => ?_, funext fun j => ?_⟩
  · obtain ⟨hs, hv⟩ := marshRietsch_at_omission e q c j.2
    obtain ⟨-, hv'⟩ := marshRietsch_at_omission e q' c' j.2
    have := (hun j.1.val j.1.isLt).2 (by rw [subexprStepAt_eq e j.1.isLt, hs]; simp)
    exact Units.ext (by simpa [hv, hv'] using this)
  · obtain ⟨hs, hv⟩ := marshRietsch_at_descent e hd q c j.2
    obtain ⟨-, hv'⟩ := marshRietsch_at_descent e hd q' c' j.2
    have := (hun j.1.val j.1.isLt).2 (by rw [subexprStepAt_eq e j.1.isLt, hs]; simp)
    simpa [hv, hv'] using this

/-- Every flag of `R°_{γ,τ}` is a Marsh–Rietsch product for a distinguished subexpression for
`γ`, by the induction of Lemma 4.38 through predecessors (Lemma 4.37). -/
theorem exists_marshRietsch_of_reduced (hred : (cs).IsReduced word)
    {γ : Equiv.Perm (Fin n)} {X : Matrix (Fin n) (Fin n) D}
    (hX : InRichardson (wordPerm word) γ X) :
    ∃ (e : Subexpression word) (_ : IsDistinguished cs e) (_ : e.prefixProd cs word.length = γ)
      (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D),
      SameFlag (marshRietschPrefix e q c word.length) X := by
  have hX1 := hX.1
  rw [← List.take_length (l := word)] at hX1
  obtain ⟨st, p, ⟨hv, hnz⟩, hS⟩ := (chart_prefix_induction hred word.length le_rfl).2.1 X hX1
  obtain ⟨L, b₃, hL, hb₃, hX2⟩ := hX.2
  set steps := (List.range word.length).map st
  have hl : steps.length = word.length := by simp [steps]
  rw [List.take_length] at hv
  obtain ⟨M, hM, hMe⟩ := chartPrefix_lower st p (word := word) (j := word.length)
    (by rw [List.take_length]; exact hv)
  rw [List.take_length] at hMe
  obtain ⟨B, hB, hBe⟩ := hS
  have hperm : deodharPerm word steps = γ :=
    perm_eq_of_lowerUni hM hL hB hb₃ (by rw [← hMe, ← hBe, hX2])
  let e : Subexpression word := ⟨steps.map stepSelects, by simp [hl]⟩
  have hsteps : subexprSteps e = steps := stepsFrom_map_stepSelects hv hl
  have hd : IsDistinguished cs e := by
    have h := hv
    rw [← hsteps] at h
    exact (isDistinguished_iff_deodharValid e).mpr h
  have hγ : e.prefixProd cs word.length = γ := by
    rw [← deodharPerm_take_stepsFrom 1 e word.length, List.take_length,
      List.take_of_length_le (le_of_eq (length_subexprSteps e)), hsteps, hperm]
  have hstep (k : ℕ) (hk : k < word.length) :
      (subexprSteps e)[k]'(by rw [length_subexprSteps]; exact hk) = st k := by
    simp only [hsteps, steps, List.getElem_map, List.getElem_range]
  have hom (j : Fin word.length) (hj : j ∈ subexprOmissions e) : p j.val ≠ 0 := by
    have hs' := (marshRietsch_at_omission (D := D) e (fun _ => 1) (fun _ => 0) hj).1
    exact hnz j.val j.isLt (by rw [← hstep _ j.isLt]; exact hs')
  let qq : subexprOmissions e → Dˣ := fun j => Units.mk0 (p j.1.val) (hom j.1 j.2)
  let cc : subexprDescents e → D := fun j => p j.1.val
  refine ⟨e, hd, hγ, qq, cc, B, hB, ?_⟩
  rw [hBe, marshRietschPrefix_full, chartPrefix, List.take_length]
  congr 1
  change positionProd word steps p = _
  rw [← hsteps]
  refine positionProd_congr word fun k hk hup => ?_
  have hk' : k < word.length := by rwa [length_subexprSteps] at hk
  have hst := getElem_subexprSteps e ⟨k, hk'⟩
  change (subexprSteps e)[k] = _ at hst
  by_cases h₁ : (⟨k, hk'⟩ : Fin word.length) ∈ subexprOmissions e
  · rw [(marshRietsch_at_omission e qq cc h₁).2]
    rfl
  · by_cases h₂ : (⟨k, hk'⟩ : Fin word.length) ∈ negativeSteps cs e
    · rw [(marshRietsch_at_descent e hd qq cc (mem_subexprDescents_of_negative e h₂)).2]
    · simp only [h₁, h₂, ↓reduceIte] at hst
      exact (hup hst).elim

/-- Every flag of `R°_{γ,τ}` is a Marsh–Rietsch product for a distinguished subexpression for
`γ`, along any word for `τ`, read from the Deodhar product of the flag. -/
theorem exists_marshRietsch_of_inRichardson {γ : Equiv.Perm (Fin n)}
    {X : Matrix (Fin n) (Fin n) D} (hX : InRichardson (wordPerm word) γ X) :
    ∃ (e : Subexpression word) (_ : IsDistinguished cs e) (_ : e.prefixProd cs word.length = γ)
      (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D),
      SameFlag (marshRietschPrefix e q c word.length) X := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, hX1⟩, ⟨L, b₃, hL, hb₃, hX2⟩⟩ := hX
  obtain ⟨steps, q, b, hl, hv, hs, -, hb, he⟩ := exists_deodharProd_stays word 1 hb₁
  have hFe : X = deodharProd word steps q * (b * b₂) := by
    rw [hX1, he, Matrix.mul_assoc]
  have hlow := permBlock_mul_deodharProd (Q := D) 1 word steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hlow
  have hperm : deodharPerm word steps = γ :=
    perm_eq_of_lowerUni (isLowerUni_deodharLower hv q) hL (hb.mul hb₂) hb₃
      (by rw [← hlow, ← hFe, hX2])
  let e : Subexpression word := ⟨steps.map stepSelects, by simp [hl]⟩
  have hsteps : subexprSteps e = steps := stepsFrom_map_stepSelects hv hl
  have hd : IsDistinguished cs e := by
    have h := hv
    rw [← hsteps] at h
    exact (isDistinguished_iff_deodharValid e).mpr h
  have hγ : e.prefixProd cs word.length = γ := by
    rw [← deodharPerm_take_stepsFrom 1 e word.length, List.take_length,
      List.take_of_length_le (le_of_eq (length_subexprSteps e)), hsteps, hperm]
  let P := expandParams steps q
  have hom (j : Fin word.length) (hj : j ∈ subexprOmissions e) : P j.val ≠ 0 := by
    have hs' := (marshRietsch_at_omission (D := D) e (fun _ => 1) (fun _ => 0) hj).1
    have hk : j.val < steps.length := by rw [hl]; exact j.isLt
    exact expandParams_ne_zero hs j.val hk ((List.getElem_of_eq hsteps.symm hk).trans hs')
  let qq : subexprOmissions e → Dˣ := fun j => Units.mk0 (P j.1.val) (hom j.1 j.2)
  let cc : subexprDescents e → D := fun j => P j.1.val
  refine ⟨e, hd, hγ, qq, cc, b * b₂, hb.mul hb₂, ?_⟩
  rw [hFe, deodharProd_eq, marshRietschPrefix_eq_positionProd, List.take_length,
    List.take_of_length_le (le_of_eq (length_subexprSteps e)), hsteps]
  congr 1
  refine positionProd_congr word fun k hk hup => ?_
  have hk' : k < word.length := by rwa [hl] at hk
  have hst := (List.getElem_of_eq hsteps.symm hk).trans (getElem_subexprSteps e ⟨k, hk'⟩)
  by_cases h₁ : (⟨k, hk'⟩ : Fin word.length) ∈ subexprOmissions e
  · rw [(marshRietsch_at_omission e qq cc h₁).2]
    rfl
  · by_cases h₂ : (⟨k, hk'⟩ : Fin word.length) ∈ negativeSteps cs e
    · rw [(marshRietsch_at_descent e hd qq cc (mem_subexprDescents_of_negative e h₂)).2]
    · simp only [h₁, h₂, ↓reduceIte] at hst
      exact (hup hst).elim

/-- **Lemma 4.38(i).** For a reduced word `τ = s_{i_1} ⋯ s_{i_ℓ}`, the map sending a
distinguished subexpression for `γ`, with parameters `q_j ∈ Dˣ` at the omissions and `c_j ∈ D`
at the descents, to the flag `G_ℓ E•` is a bijection onto `R°_{γ,τ}`. The proof is the
induction through predecessors (Lemma 4.37), `chart_prefix_induction`. -/
theorem marshRietsch_chart_bijOn (hred : (cs).IsReduced word) (γ : Equiv.Perm (Fin n)) :
    Set.BijOn (fun x : MarshRietschData D word γ =>
        (Quotient.mk _ (marshRietschPrefix x.1.1 x.2.1 x.2.2 word.length) : MatrixFlag n D))
      Set.univ (richardsonFlagSet (wordPerm word) γ) := by
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · have h := inRichardson_marshRietschPrefix hred x.1.1 x.1.2.1 x.2.1 x.2.2
    rw [x.1.2.2] at h
    exact ⟨_, h, rfl⟩
  · rintro ⟨⟨e, hd, hγ⟩, q, c⟩ - ⟨⟨e', hd', hγ'⟩, q', c'⟩ - hx
    obtain ⟨he, hq, hc⟩ := marshRietsch_injective hred hd hd' q c q' c' (Quotient.exact hx)
    subst he
    subst hq
    subst hc
    rfl
  · rintro F ⟨X, hX, rfl⟩
    obtain ⟨e, hd, hγ, q, c, h⟩ := exists_marshRietsch_of_reduced hred hX
    exact ⟨⟨⟨e, hd, hγ⟩, q, c⟩, trivial, Quotient.sound h⟩

end Counting
