module

public import SchubertCounting.Paper.CountingMarshRietschChartSteps

/-! # Intermediate flags and Deodhar components (Construction 2.22)

For a reduced word `τ = s_{i_1} ⋯ s_{i_ℓ}` and a flag `F• = A P_τ E•` with `A ∈ B⁺`, the
intermediate flags are `F•^(j) = A P_{τ_(j)} E•`. They do not depend on `A`, and for
`F• = G_ℓ E•` they are `G_j E•` (`isIntermediateFlag_marshRietsch_iff`). The Deodhar component
of a subexpression consists of the flags of `R°_{γ,τ}` with `F•^(j) ∈ B⁻P_{γ_(j)}E•` for all
`j`. For a distinguished subexpression, the Marsh–Rietsch map is a bijection from
`(Dˣ)^{J°} × D^{J⁻}` onto its Deodhar component (`marshRietsch_deodharComponent`), over every
division ring and in particular over every field. The factors use the ordinary permutation
matrices `P_{s_i}`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- Representing the same flag is symmetric. -/
theorem SameFlag.symm {X Y : Matrix (Fin n) (Fin n) D} (h : SameFlag X Y) : SameFlag Y X :=
  (matrixFlagSetoid n D).iseqv.symm h

/-- Representing the same flag is transitive. -/
theorem SameFlag.trans {X Y Z : Matrix (Fin n) (Fin n) D} (h : SameFlag X Y)
    (h' : SameFlag Y Z) : SameFlag X Z :=
  (matrixFlagSetoid n D).iseqv.trans h h'

/-- **Intermediate flags.** `Y E•` is the `j`th intermediate flag `A P_{τ_(j)} E•` of the flag
`X E• = A P_τ E•` along the word, for some `A ∈ B⁺`. -/
def IsIntermediateFlag (word : List (Fin (n - 1))) (X Y : Matrix (Fin n) (Fin n) D) (j : ℕ) :
    Prop :=
  ∃ A, InUpperBorel A ∧ SameFlag (A * permBlock (wordPerm word)) X ∧
    SameFlag (A * permBlock (wordPerm (word.take j))) Y

/-- **The Deodhar component** of a subexpression `γ` of the word, with `γ = γ_(ℓ)`: the flags
of `R°_{γ,τ}` whose intermediate flags satisfy `F•^(j) ∈ B⁻P_{γ_(j)}E•` for `0 ≤ j ≤ ℓ`. -/
def deodharComponentFlags (e : Subexpression word) : Set (MatrixFlag n D) :=
  {F | ∃ X, Quotient.mk _ X = F ∧ InRichardson (wordPerm word) (e.prefixProd cs word.length) X ∧
    ∀ j, j ≤ word.length → ∀ Y, IsIntermediateFlag word X Y j →
      InLowerOrbit (e.prefixProd cs j) Y}

/-- **Construction 2.22, intermediate flags** [MR04, Lemma 7.3]. The intermediate flags of
`G_ℓ E•` are exactly the flags `G_j E•`, for any choice of `A`. -/
theorem isIntermediateFlag_marshRietsch_iff (hred : (cs).IsReduced word)
    (e : Subexpression word) (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : ℕ) (Y : Matrix (Fin n) (Fin n) D) :
    IsIntermediateFlag word (marshRietschPrefix e q c word.length) Y j ↔
      SameFlag (marshRietschPrefix e q c j) Y := by
  have key (A : Matrix (Fin n) (Fin n) D) (hA : InUpperBorel A)
      (h : SameFlag (A * permBlock (wordPerm word)) (marshRietschPrefix e q c word.length)) :
      SameFlag (marshRietschPrefix e q c j) (A * permBlock (wordPerm (word.take j))) := by
    obtain ⟨B, -, hB, hpre, -⟩ := exists_marshRietsch_chart hred e hd q c hA h.symm
    exact ⟨B j, hB j, hpre j⟩
  constructor
  · rintro ⟨A, hA, h, hY⟩
    exact (key A hA h).trans hY
  · intro hY
    obtain ⟨b₁, b₂, hb₁, hb₂, hG⟩ := (inRichardson_marshRietschPrefix hred e hd q c).1
    have h : SameFlag (b₁ * permBlock (wordPerm word)) (marshRietschPrefix e q c word.length) :=
      ⟨b₂, hb₂, hG⟩
    exact ⟨b₁, hb₁, h, (key b₁ hb₁ h).symm.trans hY⟩

/-- Intermediate flags only depend on the flag. -/
theorem IsIntermediateFlag.of_sameFlag {X X' Y : Matrix (Fin n) (Fin n) D} {j : ℕ}
    (h : IsIntermediateFlag word X Y j) (hX : SameFlag X X') : IsIntermediateFlag word X' Y j := by
  obtain ⟨A, hA, h1, h2⟩ := h
  exact ⟨A, hA, h1.trans hX, h2⟩

/-- Distinct permutations have disjoint lower orbits. -/
theorem lowerOrbit_perm_eq {ρ z : Equiv.Perm (Fin n)} {Y : Matrix (Fin n) (Fin n) D}
    (hρ : InLowerOrbit ρ Y) (hz : InLowerOrbit z Y) : ρ = z := by
  obtain ⟨L, b, hL, hb, h⟩ := hρ
  obtain ⟨L', b', hL', hb', h'⟩ := hz
  exact perm_eq_of_lowerUni hL hL' hb hb' (h.symm.trans h')

/-- The partial products of a subexpression determine it. -/
theorem subexpression_eq_of_prefixProd {e e' : Subexpression word}
    (h : ∀ j, j ≤ word.length → e.prefixProd cs j = e'.prefixProd cs j) : e = e' := by
  apply Subexpression.choiceAt_injective
  funext k
  have h1 := h k.val k.isLt.le
  have h2 := h (k.val + 1) k.isLt
  have hiff : e.choiceAt k = false ↔ e'.choiceAt k = false := by
    change k ∈ subexprOmissions e ↔ k ∈ subexprOmissions e'
    rw [mem_subexprOmissions_iff, mem_subexprOmissions_iff, h1, h2]
  cases hc : e.choiceAt k <;> cases hc' : e'.choiceAt k <;> simp_all

/-- **Construction 2.22** [MR04, Definition 5.1, Proposition 5.2 and Lemma 7.3]. For a
distinguished subexpression `γ` of a reduced word `τ`, the map
`((q_j)_{j ∈ J°}, (c_j)_{j ∈ J⁻}) ↦ g_1 ⋯ g_ℓ E•` is a bijection from `(Dˣ)^{J°} × D^{J⁻}`
onto the Deodhar component of `γ`, and the intermediate flags of `g_1 ⋯ g_ℓ E•` are
`g_1 ⋯ g_j E•`. The factors use ordinary permutation matrices. -/
theorem marshRietsch_deodharComponent (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) :
    Set.BijOn (fun x : (subexprOmissions e → Dˣ) × (subexprDescents e → D) =>
        (Quotient.mk _ (marshRietschPrefix e x.1 x.2 word.length) : MatrixFlag n D))
      Set.univ (deodharComponentFlags e) ∧
    ∀ (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (j : ℕ)
      (Y : Matrix (Fin n) (Fin n) D),
      IsIntermediateFlag word (marshRietschPrefix e q c word.length) Y j ↔
        SameFlag (marshRietschPrefix e q c j) Y := by
  refine ⟨⟨fun x _ => ?_, ?_, ?_⟩, isIntermediateFlag_marshRietsch_iff hred e hd⟩
  · refine ⟨_, rfl, inRichardson_marshRietschPrefix hred e hd x.1 x.2, fun j _ Y hY => ?_⟩
    obtain ⟨B, hB, rfl⟩ := (isIntermediateFlag_marshRietsch_iff hred e hd x.1 x.2 j Y).mp hY
    obtain ⟨L, hL, hG⟩ := marshRietschPrefix_lower e hd x.1 x.2 j
    exact ⟨L, B, hL, hB, by rw [hG]⟩
  · rintro ⟨q, c⟩ - ⟨q', c'⟩ - hx
    obtain ⟨he, hq, hc⟩ := marshRietsch_injective hred hd hd q c q' c' (Quotient.exact hx)
    cases he
    exact Prod.ext hq hc
  · rintro F ⟨X, rfl, hX, hint⟩
    obtain ⟨e', hd', hγ', q, c, h⟩ := exists_marshRietsch_of_reduced hred hX
    have hee : e' = e := by
      refine subexpression_eq_of_prefixProd fun j hj => ?_
      have hY : IsIntermediateFlag word X (marshRietschPrefix e' q c j) j :=
        ((isIntermediateFlag_marshRietsch_iff hred e' hd' q c j _).mpr
          ⟨1, inUpperBorel_one, (Matrix.mul_one _).symm⟩).of_sameFlag h
      obtain ⟨L, hL, hG⟩ := marshRietschPrefix_lower e' hd' q c j
      exact lowerOrbit_perm_eq ⟨L, 1, hL, inUpperBorel_one, by rw [hG, Matrix.mul_one]⟩
        (hint j hj _ hY)
    subst hee
    exact ⟨(q, c), trivial, Quotient.sound h⟩

end Counting
