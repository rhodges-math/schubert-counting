module

public import SchubertCounting.SkewFields.MagnusSearch
public import SchubertCounting.SkewFields.FullFree

/-! # The computable comparison `≺` at integer costs

`SkewFields.magnusPos x` decides `1 < [x]` in the Magnus order (`SkewFields.magnusPos_iff`): it
finds the first degree `1 ≤ m ≤ |x|` with a nonzero coefficient, spells the first monomial of
that degree with nonzero coefficient, and reads the sign of its coefficient.

`SkewFields.costLt a u v` compares `[u]` and `[v]` at the costs `a`: first the primary values,
summed letter by letter (`SkewFields.costSum`); in case of a tie the reduced word of
the quotient `[u]⁻¹[v]` against the identity in the Magnus order. It agrees with the order of
`SkewFields.CostGroup ι a` (`SkewFields.costLt_iff`). Comparing products first, then length,
then dictionary order gives the decision procedure `SkewFields.wordPrecDecide a` for `≺`
(`SkewFields.wordPrec a`). It is a scoped instance in `SkewFields.MagnusComparison`; since
decision procedures of one relation are equal, every result on
the algorithms on linear representations stated with the classical instance holds for this one.
-/

@[expose] public section

namespace SkewFields

open NCSeries NCMonomial Finset

variable {ι : Type*} [LinearOrder ι]

/-- The expansion of the identity is `1`. -/
theorem magnusSeries_one : magnusSeries (1 : FreeGroup ι) = 1 := by
  simp [magnusSeries]

/-- Comparison of Magnus expansions through the quotient. -/
theorem magnus_lt_iff (g h : FreeGroup ι) :
    toLexSeries (magnusSeries g) < toLexSeries (magnusSeries h) ↔
      toLexSeries 1 < toLexSeries (magnusSeries (g⁻¹ * h)) := by
  constructor
  · intro hl
    have := toLexSeries_mul_left_lt (magnusSeries_coeff_nil g⁻¹) hl
    rwa [← magnusSeries_mul, ← magnusSeries_mul, inv_mul_cancel, magnusSeries_one] at this
  · intro hl
    have := toLexSeries_mul_left_lt (magnusSeries_coeff_nil g) hl
    rwa [mul_one, ← magnusSeries_mul, mul_inv_cancel_left] at this

variable [Fintype ι]

/-- The degrees `1, …, |x|` in which `[x]` has a nonzero coefficient. -/
def posDegs (x : List (ι × Bool)) : Finset ℕ :=
  (Finset.Icc 1 x.length).filter fun m => degTest x (firstRow x) m = true

/-- The Magnus comparison of `[x]` with the identity: the sign of the coefficient at the first
monomial of positive degree with nonzero coefficient. -/
def magnusPos (x : List (ι × Bool)) : Bool :=
  if h : (posDegs x).Nonempty then
    decide (0 < wordCol x (magnusDescend x (firstRow x) ((posDegs x).min' h)) 0)
  else false

/-- **The Magnus comparison with the identity is correct.** -/
theorem magnusPos_iff (x : List (ι × Bool)) :
    magnusPos x = true ↔ toLexSeries 1 < toLexSeries (magnusSeries (FreeGroup.mk x)) := by
  set S := magnusSeries (FreeGroup.mk x) with hS
  have hc : ∀ ν : List ι, ν ≠ [] → (S - 1).coeff ν = firstRow x ⬝ᵥ wordCol x ν := by
    intro ν hν
    rw [coeff_sub, coeff_one, ite_eq_right hν, sub_zero, firstRow_dot, hS,
      magnus_coeff_eq_wordCol]
  have hc0 : (S - 1).coeff [] = 0 := by
    rw [coeff_sub, coeff_one, ite_eq_left rfl, hS, magnusSeries_coeff_nil, sub_self]
  unfold magnusPos
  split_ifs with hne
  · set m := (posDegs x).min' hne with hm_def
    have hm := Finset.min'_mem _ hne
    rw [← hm_def] at hm
    simp only [posDegs, mem_filter, mem_Icc] at hm
    obtain ⟨h1, h2, h3⟩ := magnusDescend_spec m hm.2
    set ν₀ := magnusDescend x (firstRow x) m with hν₀_def
    have hν₀ : ν₀ ≠ [] := fun h => by rw [h] at h1; simp at h1; omega
    have hlow : ∀ ν : NCMonomial ι, ν < ofList ν₀ → (S - 1).coeff ν.toList = 0 := by
      intro ν hν
      rw [lt_iff_shortlex, List.shortlex_def, toList_ofList] at hν
      by_cases hν0 : ν.toList = []
      · rw [hν0, hc0]
      rw [hc _ hν0]
      rcases hν with hl | ⟨hl, hlex⟩
      · rw [h1] at hl
        have hnot : ν.toList.length ∉ posDegs x := fun hmem =>
          absurd (Finset.min'_le _ _ hmem) (not_le.2 (hm_def ▸ hl))
        simp only [posDegs, mem_filter, mem_Icc, not_and] at hnot
        have hpos : 1 ≤ ν.toList.length := List.length_pos_iff.2 hν0
        by_contra hz
        exact hnot ⟨hpos, by omega⟩ (degTest_iff.2 ⟨_, rfl, hz⟩)
      · exact h3 _ (hl.trans h1) hlex
    have hval : (S - 1).coeff ν₀ = wordCol x ν₀ 0 := by rw [hc _ hν₀, firstRow_dot]
    rw [decide_eq_true_iff, toLexSeries_lt_iff]
    constructor
    · intro hp
      exact ⟨ofList ν₀, hlow, by rw [toList_ofList, hval]; exact hp⟩
    · rintro ⟨μ, hμl, hμp⟩
      rcases lt_trichotomy μ (ofList ν₀) with hlt | heq | hgt
      · exact absurd (hlow μ hlt) hμp.ne'
      · rw [heq, toList_ofList, hval] at hμp
        exact hμp
      · exact absurd (hμl _ hgt) (by rw [toList_ofList, hc _ hν₀]; exact h2)
  · have h1 : FreeGroup.mk x = 1 := by
      by_contra hx
      obtain ⟨μ, hμ0, hμL, hμc⟩ := exists_magnus_coeff_ne_zero x hx
      refine hne ⟨μ.length, ?_⟩
      simp only [posDegs, mem_filter, mem_Icc]
      refine ⟨⟨List.length_pos_iff.2 hμ0, hμL⟩, degTest_iff.2 ⟨μ, rfl, ?_⟩⟩
      rwa [firstRow_dot, ← magnus_coeff_eq_wordCol]
    simp only [false_iff]
    rw [hS, h1, magnusSeries_one]
    exact lt_irrefl _

omit [Fintype ι] in
/-- The primary value of a word, letter by letter. -/
def costSum (a : ι → ℤ) (w : List (ι × Bool)) : ℤ :=
  (w.map fun ℓ => if ℓ.2 then a ℓ.1 else -a ℓ.1).sum

omit [LinearOrder ι] [Fintype ι] in
/-- The letter-by-letter sum is the primary value. -/
theorem rho_mk_eq_costSum (a : ι → ℤ) (w : List (ι × Bool)) :
    rho a (FreeGroup.mk w) = costSum a w := by
  induction w with
  | nil => simp [costSum, ← FreeGroup.one_eq_mk, rho]
  | cons ℓ w ih =>
    rw [show ℓ :: w = [ℓ] ++ w from rfl, ← FreeGroup.mul_mk, rho_mul, ih]
    obtain ⟨i, _ | _⟩ := ℓ
    · have e : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      simp [e, costSum, rho, primaryValue]
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, rho_of]
      simp [costSum]

/-- The comparison of `[u]` and `[v]` at costs `a`: primary values, then the quotient against
the identity in the Magnus order. -/
def costLt (a : ι → ℤ) (u v : List (ι × Bool)) : Bool :=
  decide (costSum a u < costSum a v) ||
    (decide (costSum a u = costSum a v) &&
      magnusPos (FreeGroup.reduce (FreeGroup.invRev u ++ v)))

variable [WellFoundedLT ι]

/-- **The comparison agrees with the order of `CostGroup ι a`.** -/
theorem costLt_iff (a : ι → ℤ) (u v : List (ι × Bool)) :
    costLt a u v = true ↔
      CostGroup.ofFreeGroup a (FreeGroup.mk u) < CostGroup.ofFreeGroup a (FreeGroup.mk v) := by
  have hq : FreeGroup.mk (FreeGroup.reduce (FreeGroup.invRev u ++ v)) =
      (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
    rw [FreeGroup.reduce.self, FreeGroup.inv_mk, FreeGroup.mul_mk]
  rw [CostGroup.lt_iff]
  change _ ↔ rho a (FreeGroup.mk u) < rho a (FreeGroup.mk v) ∨
    rho a (FreeGroup.mk u) = rho a (FreeGroup.mk v) ∧
      toLexSeries (magnusSeries (FreeGroup.mk u)) < toLexSeries (magnusSeries (FreeGroup.mk v))
  rw [magnus_lt_iff, ← hq, ← magnusPos_iff, rho_mk_eq_costSum, rho_mk_eq_costSum]
  simp only [costLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- The order `≺` at costs `a`, decided by the Magnus comparison. -/
@[instance_reducible]
def wordPrecDecide (a : ι → ℤ) : DecidableRel (wordPrec a) := fun u v =>
  decidable_of_iff (costLt a u v = true ∨ FreeGroup.mk u = FreeGroup.mk v ∧
      (v.length < u.length ∨ u.length = v.length ∧ List.Lex letterLt u v)) (by
    change _ ↔ wordLt (freeLetter a) letterLt u v
    rw [wordLt, wordProd_freeLetter, wordProd_freeLetter, costLt_iff,
      (CostGroup.ofFreeGroup a).injective.eq_iff])

namespace MagnusComparison

/-- With `SkewFields.MagnusComparison` open, `≺` is decided by the Magnus comparison. -/
scoped instance (priority := high) instDecidableWordPrec (a : ι → ℤ) :
    DecidableRel (wordPrec a) :=
  wordPrecDecide a

end MagnusComparison

end SkewFields
