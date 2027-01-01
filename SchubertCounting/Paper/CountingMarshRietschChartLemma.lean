module

public import SchubertCounting.Paper.CountingMarshRietschBijection
public import SchubertCounting.Paper.CountingMarshRietschDeodhar

/-! # Lemma 4.38: the Marsh–Rietsch chart and its column exchanges

Positions `j` along the word are counted from `0`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- **Lemma 4.38.** Let `τ = s_{i_1} ⋯ s_{i_ℓ}` be a reduced word over a division ring `D`, and
let `G_j = g_1 ⋯ g_j` be the prefix products of the factors of Construction 4.36 for a
distinguished subexpression for `γ`, with `q_j ∈ Dˣ` at omissions and `c_j ∈ D` at descents.
(i) The map sending a distinguished subexpression for `γ` and its parameters to `G_ℓ E•` is a
bijection onto `R°_{γ,τ}` (empty unless `γ ≤ τ`).
(ii) If `G_ℓ E• = A P_τ E•` with `A` invertible upper triangular, then there are invertible
upper triangular `B_j` with `B_0 = A` and `B_{j-1} P_{s_{i_j}} = g_j B_j` (4.39), obtained by the
column exchange of Lemma 4.23, whose omission case (`ρ(i_j) < ρ(i_j + 1)` and
`(B_{j-1})_{i_j,i_j+1} ≠ 0`, with `ρ = γ_(j-1)`) applies precisely at the omitted positions, with
`t₋ = q_j`; at a descent `t₊ = c_j`, and otherwise `t₊ = 0`.
(iii) For each `0 ≤ j ≤ ℓ`, `A P_{τ_(j)} = G_j B_j = L_j P_{γ_(j)} B_j` with `L_j` lower
unitriangular (4.40); in particular the `j`th intermediate flag is `G_j E•`. -/
theorem marshRietsch_chart (hred : (cs).IsReduced word) (γ : Equiv.Perm (Fin n)) :
    Set.BijOn (fun x : MarshRietschData D word γ =>
        (Quotient.mk _ (marshRietschPrefix x.1.1 x.2.1 x.2.2 word.length) : MatrixFlag n D))
      Set.univ (richardsonFlagSet (wordPerm word) γ) ∧
    ∀ x : MarshRietschData D word γ, ∀ {A : Matrix (Fin n) (Fin n) D}, InUpperBorel A →
      SameFlag (marshRietschPrefix x.1.1 x.2.1 x.2.2 word.length)
        (A * permBlock (wordPerm word)) →
      ∃ B : ℕ → Matrix (Fin n) (Fin n) D, B 0 = A ∧ (∀ j, InUpperBorel (B j)) ∧
        (∀ j : Fin word.length,
          B j.val * permBlock (adjSwap word[j.val]) =
              marshRietschFactor x.1.1 x.2.1 x.2.2 j * B (j.val + 1) ∧
            (j ∈ subexprOmissions x.1.1 ↔
              (x.1.1.prefixProd cs j.val) (letterLeft word[j.val]) <
                (x.1.1.prefixProd cs j.val) (letterRight word[j.val]) ∧
              B j.val (letterLeft word[j.val]) (letterRight word[j.val]) ≠ 0) ∧
            (∀ hj : j ∈ subexprOmissions x.1.1, (x.2.1 ⟨j, hj⟩ : D) =
              B j.val (letterRight word[j.val]) (letterRight word[j.val]) *
                (B j.val (letterLeft word[j.val]) (letterRight word[j.val]))⁻¹) ∧
            (∀ hj : j ∈ subexprDescents x.1.1, x.2.2 ⟨j, hj⟩ =
              B j.val (letterLeft word[j.val]) (letterRight word[j.val]) *
                (B j.val (letterRight word[j.val]) (letterRight word[j.val]))⁻¹) ∧
            (j ∉ subexprOmissions x.1.1 → j ∉ subexprDescents x.1.1 →
              B j.val (letterLeft word[j.val]) (letterRight word[j.val]) = 0)) ∧
        ∀ j, j ≤ word.length →
          A * permBlock (wordPerm (word.take j)) =
              marshRietschPrefix x.1.1 x.2.1 x.2.2 j * B j ∧
            (∃ L, IsLowerUni L ∧
              marshRietschPrefix x.1.1 x.2.1 x.2.2 j = L * permBlock (x.1.1.prefixProd cs j)) ∧
            ∀ Y, IsIntermediateFlag word (marshRietschPrefix x.1.1 x.2.1 x.2.2 word.length) Y j ↔
              SameFlag (marshRietschPrefix x.1.1 x.2.1 x.2.2 j) Y := by
  refine ⟨marshRietsch_chart_bijOn hred γ, fun x A hA hAG => ?_⟩
  obtain ⟨B, h0, hB, hstep, hpre⟩ :=
    marshRietsch_chart_compatibility hred x.1.1 x.1.2.1 x.2.1 x.2.2 hA hAG
  exact ⟨B, h0, hB, hstep, fun j hj => ⟨(hpre j hj).1, (hpre j hj).2, fun Y =>
    isIntermediateFlag_marshRietsch_iff hred x.1.1 x.1.2.1 x.2.1 x.2.2 j Y⟩⟩

end Counting
