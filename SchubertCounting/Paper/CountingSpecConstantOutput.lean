module

public import SchubertCounting.Paper.CountingSpecPiecewise
public import SchubertCounting.Paper.CountingChartOutputRigidity
public import SchubertCounting.Paper.CountingLabelCostSpan

/-! # Constant output of one solution under a family of valuations

Lemma 5.9. `ω^δ = φ_δ ∘ ω` (`realPriority δ b ∘ ω`) and `Val_{ω^δ}(L) = φ_δ ∘ Val_ω(L)`. One
solution `g = L_F S L_G⁻¹` of (2.10) over a division ring `D` is fixed, and the valuation `ν_τ`
on `D` varies with `τ` in an interval `I`.

* `constant_output`: **Lemma 5.9** and (5.10).
-/

@[expose] public section

namespace Counting.Spec

open Set Matrix BruhatIntervals.TypeA Incidence

variable {n : ℕ} {D : Type*} [DivisionRing D]
variable {u v w : Equiv.Perm (Fin n)}

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w

private theorem val0_of_eq {K : Type*} [DivisionRing K] (ν : AddValuation K (WithTop ℝ)) {x : K}
    {r : ℝ} (h : ν x = ↑r) : val0 ν x = r := by
  rw [val0, h]
  rfl

private theorem ne_zero_of_eq {K : Type*} [DivisionRing K] (ν : AddValuation K (WithTop ℝ))
    {x : K} {r : ℝ} (h : ν x = ↑r) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

/-- **Lemma 5.9.** Let `L` be a label and let `δ` be such that the `ω_p^δ` are linearly
independent over `ℚ` and strictly Monge. Let `g = L_F S L_G⁻¹` be a solution of (2.10) over a
division ring `D` with Deodhar parameters `q = (x, y)` and every lower triangular entry nonzero.
For `τ` in an interval `I` let `ν_τ` be a valuation on `D` with `ν_τ(q) = Val_{ω^δ}(L)` and
`ν_τ(g_a) = ω_a^δ` at the anchors, such that `𝐝(τ) = (ν_τ(g_p))_p` is continuous and
piecewise affine with finitely many pieces. If `𝐝(τ₀) = ω^δ` for some `τ₀ ∈ I`, then
`𝐝(τ) = ω^δ` for all `τ ∈ I` ((5.10)). -/
theorem constant_output
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (L : Label n (numParams a a′ z)) (hL : L.IsLabel z) {b : ℕ} (ω : LowerPos n → Fin b → ℚ)
    {δ : ℝ} (hind : LinearIndependent ℚ (realPriority δ b ∘ ω))
    (hm : IsStrictMongeValue (realPriority δ b ∘ ω))
    (X : Fin (paramCount a z) → D) (Y : Fin (paramCount a′ z) → D) (S : AllowedPos z → D)
    (g : Matrix (Fin n) (Fin n) D)
    (hg : g = shearX a z (extendParams X) * supportedMatrix S * shearXInv a′ z (extendParams Y))
    (hg0 : ∀ e : LowerPos n, g e.row e.col ≠ 0)
    {I : Set ℝ} (hI : I.OrdConnected) (ν : ℝ → AddValuation D (WithTop ℝ))
    (hX : ∀ τ ∈ I, ∀ i, ν τ (X i) =
      ↑(realPriority δ b (L.values ω (Fin.castAdd (paramCount a′ z) i))))
    (hY : ∀ τ ∈ I, ∀ j, ν τ (Y j) =
      ↑(realPriority δ b (L.values ω (Fin.natAdd (paramCount a z) j))))
    (hA : ∀ τ ∈ I, ∀ j, ν τ (g (anchorRows z L j).row (anchorRows z L j).col) =
      ↑(realPriority δ b (ω (anchorRows z L j))))
    (hpw : PiecewiseAffineFamilyOn I fun τ (e : LowerPos n) => val0 (ν τ) (g e.row e.col))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ I)
    (h₀ : (fun e : LowerPos n => val0 (ν τ₀) (g e.row e.col)) = realPriority δ b ∘ ω) :
    ∀ τ ∈ I, (fun e : LowerPos n => val0 (ν τ) (g e.row e.col)) = realPriority δ b ∘ ω := by
  intro y hy
  let f := realPriority δ b
  obtain ⟨m, p, hcov, hfit⟩ := hpw.exists_closed_cover hI hτ₀ hy
  have hCI : uIcc τ₀ y ⊆ I := hI.uIcc_subset hτ₀ hy
  let W : Fin (numParams a a′ z) → ℝ := f ∘ L.values ω
  let C := Sum.elim W ((f ∘ ω) ∘ anchorRows z L)
  let e : ChartAnchorVar u v w → Fin (numParams a a′ z) ⊕ AllowedPos z :=
    Sum.elim (fun i => Sum.inl (Fin.castAdd (paramCount a′ z) i))
      (Sum.elim (fun j => Sum.inl (Fin.natAdd (paramCount a z) j)) Sum.inr)
  have he : Function.Surjective e := by
    rintro (i | j)
    · refine Fin.addCases (fun i => ⟨Sum.inl i, rfl⟩) (fun j => ⟨Sum.inr (Sum.inl j), rfl⟩) i
    · exact ⟨Sum.inr (Sum.inr j), rfl⟩
  have hrange : range (C ∘ e) = range C := he.range_comp C
  have hrow (e' : LowerPos n) : (f ∘ ω) e' - (f ∘ ω) (L.anchor e') =
      ∑ i, (L.row e' i : ℚ) • W i := by
    by_cases he' : L.anchor e' = e'
    · simp [he', hL.row_anchor e' he']
    · change f (ω e') - f (ω (L.anchor e')) = ∑ i, (L.row e' i : ℚ) • f (L.values ω i)
      rw [← map_sub, ← Label.rowVal_values hL ω he', rowVal, map_sum]
      exact Finset.sum_congr rfl fun i _ => f.map_smul _ _
  have hcard := (label_costSpan hL (f ∘ ω) W hind hrow).2.2
  have hres := chart_real_piecewise_outputs_const hbal ha ha' ordConnected_uIcc p hcov ν
    (fun _ => X) (fun _ => Y) (fun _ => S)
    (fun _ j => g (anchorRows z L j).row (anchorRows z L j).col) (anchorRows z L) (fun _ => g)
    (fun _ _ => hg) (fun _ _ _ => rfl)
    (fun _ _ i => ne_zero_of_eq (ν τ₀) (hX τ₀ hτ₀ i))
    (fun _ _ j => ne_zero_of_eq (ν τ₀) (hY τ₀ hτ₀ j)) (fun _ _ => hg0) (C ∘ e)
    (fun h hh => ?_) (by rw [hrange]; exact hcard) hfit left_mem_uIcc h₀ hm hind
  · exact hres right_mem_uIcc
  · have hhI := hCI hh
    funext x
    rcases x with i | j | j
    · exact val0_of_eq _ (hX h hhI i)
    · exact val0_of_eq _ (hY h hhI j)
    · exact val0_of_eq _ (hA h hhI j)

end Counting.Spec
