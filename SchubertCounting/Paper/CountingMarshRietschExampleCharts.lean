module

public import SchubertCounting.Paper.CountingMarshRietschRegular
public import SchubertCounting.Paper.CountingMarshRietschExamples

/-! # The two Deodhar components of Example 2.23 as `(Dˣ)^3` and `Dˣ × D`

By Construction 2.22 in the form of `marshRietsch_deodharComponent` and
`marshRietsch_recover`, the parametrizations `(q_1, q_2, q_3) ↦ y_1(q_1) y_2(q_2) y_1(q_3) E•` and
`(q_2, c_3) ↦ P_{s_1} y_2(q_2) x_1(c_3) P_{s_1} E•` are bijections onto the two Deodhar components
of `R°_{1,w_0}` in `S_3`, given by polynomial formulas, whose inverses read the parameters from
any representative `A P_{w_0}` with `A ∈ B⁺` by the rational expressions `recoverParam`. Letters
and positions are counted from `0`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {D : Type*} [DivisionRing D]

/-- The parameters `(q_1, q_2, q_3)` of `1 1 1` as parameters of Construction 2.22. -/
private def omitAllParams (x : Fin 3 → Dˣ) :
    (subexprOmissions exSubexprOmitAll → Dˣ) × (subexprDescents exSubexprOmitAll → D) :=
  (fun j => x j.1, fun j => absurd j.2 (by
    obtain ⟨k, hk⟩ := j
    rw [ex_intermediate_positions.2.1] at hk
    exact hk.elim))

/-- The parameters `(q_2, c_3)` of `s_1 1 s_1` as parameters of Construction 2.22. -/
private def outerParams (x : Dˣ × D) :
    (subexprOmissions exSubexprOuter → Dˣ) × (subexprDescents exSubexprOuter → D) :=
  (fun _ => x.1, fun _ => x.2)

private theorem omitAllParams_bijective : Function.Bijective (omitAllParams (D := D)) := by
  have hom : ∀ k : Fin 3, (k : Fin exWordS3.length) ∈ subexprOmissions exSubexprOmitAll :=
    fun k => by rw [ex_intermediate_positions.1]; trivial
  refine ⟨fun x x' h => funext fun k => ?_, fun p => ⟨fun k => p.1 ⟨k, hom k⟩, ?_⟩⟩
  · exact congrFun (congrArg Prod.fst h) ⟨k, hom k⟩
  · refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
    obtain ⟨k, hk⟩ := j
    rw [ex_intermediate_positions.2.1] at hk
    exact hk.elim

private theorem outerParams_bijective : Function.Bijective (outerParams (D := D)) := by
  have h1 : (⟨1, by decide⟩ : Fin exWordS3.length) ∈ subexprOmissions exSubexprOuter := by
    rw [ex_intermediate_positions.2.2.1]; rfl
  have h2 : (⟨2, by decide⟩ : Fin exWordS3.length) ∈ subexprDescents exSubexprOuter := by
    rw [ex_intermediate_positions.2.2.2]; rfl
  refine ⟨fun x x' h => Prod.ext ?_ ?_, fun p => ⟨(p.1 ⟨_, h1⟩, p.2 ⟨_, h2⟩), ?_⟩⟩
  · exact congrFun (congrArg Prod.fst h) ⟨_, h1⟩
  · exact congrFun (congrArg Prod.snd h) ⟨_, h2⟩
  · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · obtain ⟨k, hk⟩ := j
      have h := hk
      rw [ex_intermediate_positions.2.2.1, Set.mem_singleton_iff] at h
      subst h
      rfl
    · obtain ⟨k, hk⟩ := j
      have h := hk
      rw [ex_intermediate_positions.2.2.2, Set.mem_singleton_iff] at h
      subst h
      rfl

/-- **Example 2.23.** The Deodhar components of `1 1 1` and `s_1 1 s_1` in `R°_{1,w_0}` are
identified with `(Dˣ)^3` and `Dˣ × D`: the maps
`(q_1, q_2, q_3) ↦ y_1(q_1) y_2(q_2) y_1(q_3) E•` and
`(q_2, c_3) ↦ P_{s_1} y_2(q_2) x_1(c_3) P_{s_1} E•` are bijections onto the components, and for
every representative `A P_{w_0}` of the flag with `A ∈ B⁺` the parameters are the rational
expressions `recoverParam` in the entries of `A` (Construction 2.22). -/
theorem ex_deodhar_components_regular :
    Set.BijOn (fun x : Fin 3 → Dˣ => (Quotient.mk _
        (shear (letterRight (n := 3) 0) (letterLeft 0) (x 0 : D) *
          shear (letterRight (n := 3) 1) (letterLeft 1) (x 1 : D) *
          shear (letterRight (n := 3) 0) (letterLeft 0) (x 2 : D)) : MatrixFlag 3 D))
      Set.univ (deodharComponentFlags exSubexprOmitAll) ∧
    Set.BijOn (fun x : Dˣ × D => (Quotient.mk _
        (permBlock (adjSwap (n := 3) 0) * shear (letterRight (n := 3) 1) (letterLeft 1) (x.1 : D) *
          shear (letterLeft (n := 3) 0) (letterRight 0) x.2 * permBlock (adjSwap (n := 3) 0)) :
          MatrixFlag 3 D))
      Set.univ (deodharComponentFlags exSubexprOuter) ∧
    (∀ (x : Fin 3 → Dˣ) (A : Matrix (Fin 3) (Fin 3) D), InUpperBorel A →
      SameFlag (shear (letterRight (n := 3) 0) (letterLeft 0) (x 0 : D) *
          shear (letterRight (n := 3) 1) (letterLeft 1) (x 1 : D) *
          shear (letterRight (n := 3) 0) (letterLeft 0) (x 2 : D))
        (A * permBlock exLongestS3) →
      ∀ k : Fin 3, recoverParam exSubexprOmitAll A k = x k) ∧
    ∀ (x : Dˣ × D) (A : Matrix (Fin 3) (Fin 3) D), InUpperBorel A →
      SameFlag (permBlock (adjSwap (n := 3) 0) *
          shear (letterRight (n := 3) 1) (letterLeft 1) (x.1 : D) *
          shear (letterLeft (n := 3) 0) (letterRight 0) x.2 * permBlock (adjSwap (n := 3) 0))
        (A * permBlock exLongestS3) →
      recoverParam exSubexprOuter A ⟨1, by decide⟩ = x.1 ∧
        recoverParam exSubexprOuter A ⟨2, by decide⟩ = x.2 := by
  obtain ⟨-, hred, hperm⟩ := exWordS3_reduced
  obtain ⟨-, hd₁, hd₂, -, -⟩ := ex_intermediate_subexpressions
  have hG₁ (x : Fin 3 → Dˣ) := (ex_intermediate_parameters (omitAllParams x).1
    (omitAllParams x).2 (outerParams (1, 0)).1 (outerParams (1, 0)).2).1
  have hG₂ (x : Dˣ × D) := (ex_intermediate_parameters (omitAllParams (fun _ => 1)).1
    (omitAllParams (fun _ => 1)).2 (outerParams x).1 (outerParams x).2).2.1
  refine ⟨?_, ?_, fun x A hA h k => ?_, fun x A hA h => ?_⟩
  · refine ((marshRietsch_deodharComponent hred _ hd₁).1.comp
      (Set.bijOn_univ.mpr omitAllParams_bijective)).congr fun x _ => ?_
    exact congrArg (Quotient.mk _) (hG₁ x)
  · refine ((marshRietsch_deodharComponent hred _ hd₂).1.comp
      (Set.bijOn_univ.mpr outerParams_bijective)).congr fun x _ => ?_
    exact congrArg (Quotient.mk _) (hG₂ x)
  · have hAG : SameFlag (marshRietschPrefix exSubexprOmitAll (omitAllParams x).1
        (omitAllParams x).2 exWordS3.length) (A * permBlock (wordPerm exWordS3)) := by
      rw [hperm]
      exact (hG₁ x).symm ▸ h
    have hk : (k : Fin exWordS3.length) ∈ subexprOmissions exSubexprOmitAll := by
      rw [ex_intermediate_positions.1]; trivial
    exact ((marshRietsch_recover hred _ hd₁ _ _ hA hAG).2.1 k hk).2
  · have hAG : SameFlag (marshRietschPrefix exSubexprOuter (outerParams x).1
        (outerParams x).2 exWordS3.length) (A * permBlock (wordPerm exWordS3)) := by
      rw [hperm]
      exact (hG₂ x).symm ▸ h
    have h1 : (⟨1, by decide⟩ : Fin exWordS3.length) ∈ subexprOmissions exSubexprOuter := by
      rw [ex_intermediate_positions.2.2.1]; rfl
    have h2 : (⟨2, by decide⟩ : Fin exWordS3.length) ∈ subexprDescents exSubexprOuter := by
      rw [ex_intermediate_positions.2.2.2]; rfl
    have hr := marshRietsch_recover hred _ hd₂ _ _ hA hAG
    exact ⟨(hr.2.1 _ h1).2, hr.2.2 _ h2⟩

end Counting
