module

public import SchubertCounting.Paper.CountingCyclicDiagonalChart
public import SchubertCounting.Paper.CountingFormulaUnique

/-! # The exponent rows under a diagonal change -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux HahnSeries

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "ℓ" => numParams a a' z
local notation "K" => IterPuiseux b

private noncomputable def liftPuiseux (b : ℕ) : IterPuiseux b →+* IterPuiseux (b + 1) :=
  (equivSucc b).symm.toRingHom.comp (algebraMap (IterPuiseux b) (puiseux (IterPuiseux b)))

private theorem valVec_liftPuiseux {x : IterPuiseux b} (hx : x ≠ 0) :
    valVec (b + 1) (liftPuiseux b x) = Fin.cons 0 (valVec b x) := by
  have h : toHahn b (liftPuiseux b x) = HahnSeries.single 0 x :=
    algebraMap_puiseux_eq (IterPuiseux b) x
  rw [valVec_succ, h, order_single hx, leadingCoeff_of_single]

private def valueTail (b : ℕ) : (Fin (b + 1) → ℚ) →ₗ[ℚ] (Fin b → ℚ) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem labelValues_comp_linear {c : ℕ} {L : Label n ℓ} (hL : L.IsLabel z)
    (f : (Fin b → ℚ) →ₗ[ℚ] (Fin c → ℚ)) (ω : LowerPos n → Fin b → ℚ) (i : Fin ℓ) :
    f (L.values ω i) = L.values (f ∘ ω) i := by
  simp only [Label.values, hL.card_nonAnchor, ↓reduceDIte, map_sum, map_smul, Label.anchorDiff,
    map_sub, Function.comp_apply]

private theorem cons_diagonal_shift (x y : ℚ) (W : Fin b → ℚ) :
    (Fin.cons x 0 : Fin (b + 1) → ℚ) + Fin.cons 0 W - Fin.cons y 0 = Fin.cons (x - y) W := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

/-- The exponent row gives the diagonal character of the difference from the
anchor. An auxiliary Puiseux coordinate records the character, while the
original coordinates identify the old label. -/
theorem labelRow_diagonal_character
    {L : Label n ℓ} {ω : LowerPos n → Fin b → ℚ} {g : Matrix (Fin n) (Fin n) K} {q : Fin ℓ → K}
    (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + ℓ = numLower n)
    (hg : IsValuedTarget ω g) (hq : ChartSolution a a' z g q)
    (hW : ∀ i, valVec b (q i) = L.values ω i) (δ : Fin n → ℚ)
    {e : LowerPos n} (he : L.anchor e ≠ e) :
    (∑ i, (L.row e i : ℚ) * (δ (parameterRoot a a' z i).1 - δ (parameterRoot a a' z i).2)) =
      (δ e.row - δ e.col) - (δ (L.anchor e).row - δ (L.anchor e).col) := by
  let g₀ := g.map (liftPuiseux b)
  let q₀ := liftPuiseux b ∘ q
  let d : Fin n → IterPuiseux (b + 1) := fun i => monomial (b + 1) (Fin.cons (δ i) 0)
  let Ω (p : LowerPos n) : Fin (b + 1) → ℚ := Fin.cons (δ p.row - δ p.col) (ω p)
  let Q := diagonalChartParams a a' z d q₀
  let G := diagonal d * g₀ * diagonal fun i => (d i)⁻¹
  have hd (j : Fin n) : d j ≠ 0 := monomial_ne_zero (b + 1) _
  have hg₀ : IsValuedTarget (fun p => Fin.cons 0 (ω p)) g₀ := by
    refine ⟨fun i j hj => by simp only [g₀, Matrix.map_apply, hg.1 i j hj, map_zero], fun p => ?_⟩
    change liftPuiseux b (g p.row p.col) ≠ 0 ∧
      valVec (b + 1) (liftPuiseux b (g p.row p.col)) = Fin.cons 0 (ω p)
    exact ⟨(map_ne_zero _).mpr (hg.2 p).1, by rw [valVec_liftPuiseux (hg.2 p).1, (hg.2 p).2]⟩
  have hg₁ : IsValuedTarget Ω G := by
    have h := hg₀.diagonal_conjugate d hd
    have hΩ : (fun p : LowerPos n => valVec (b + 1) (d p.row) + Fin.cons 0 (ω p) -
        valVec (b + 1) (d p.col)) = Ω := by
      funext p
      simp only [d, valVec_monomial, Ω, cons_diagonal_shift]
    rwa [hΩ] at h
  have hq₀ : ChartSolution a a' z g₀ q₀ := hq.map (liftPuiseux b)
  have hq₁ : ChartSolution a a' z G Q := hq₀.diagonal_conjugate ha ha' d hd
  have hQ (i : Fin ℓ) : valVec (b + 1) (Q i) =
      Fin.cons (δ (parameterRoot a a' z i).1 - δ (parameterRoot a a' z i).2) (valVec b (q i)) := by
    change valVec (b + 1) (diagonalChartParams a a' z d q₀ i) = _
    rw [valVec_diagonalChartParams d hd q₀ hq₀.1]
    simp only [d, q₀, Function.comp_apply, valVec_monomial, valVec_liftPuiseux (hq.1 i),
      cons_diagonal_shift]
  have hTailΩ : valueTail b ∘ Ω = ω := rfl
  have hTailQ : valueTail b ∘ (fun i => valVec (b + 1) (Q i)) = fun i => valVec b (q i) := by
    funext i
    change valueTail b (valVec (b + 1) (Q i)) = _
    rw [hQ]
    rfl
  have hIndQ : LinearIndependent ℚ (fun i => valVec b (q i)) := by
    rw [funext hW]
    exact L.linearIndependent_values hL hω
  have hIndΩ : LinearIndependent ℚ Ω := LinearIndependent.of_comp (valueTail b) (hTailΩ.symm ▸ hω)
  have hIndQ₁ : LinearIndependent ℚ (fun i => valVec (b + 1) (Q i)) :=
    LinearIndependent.of_comp (valueTail b) (hTailQ.symm ▸ hIndQ)
  obtain ⟨L₁, ⟨hM₁, hV⟩, -⟩ := existsUnique_labelAt ha ha' hg₁ hIndΩ hdim hq₁ hIndQ₁
  have hL₁ := ((mem_consistentLabels a a' z Ω).mp hM₁).1
  let S := ValuedSolution.ofChart ha ha' hg hq hIndQ
  have hCard := S.card_anchor_cosetLabel hω hdim
  have hLift : L₁.values ω = S.W := by
    funext i
    change L₁.values ω i = valVec b (q i)
    rw [← hTailΩ, ← labelValues_comp_linear hL₁ (valueTail b), ← hV i, hQ]
    rfl
  have hSame : L₁ = L := (ValuedSolution.eq_solutionLabel hCard hω hdim hL₁ hLift).trans
    (ValuedSolution.eq_solutionLabel hCard hω hdim hL (funext hW).symm).symm
  subst L₁
  have hRow := congrFun (L.rowVal_values hL Ω he) 0
  have hHead (i : Fin ℓ) :
      L.values Ω i 0 = δ (parameterRoot a a' z i).1 - δ (parameterRoot a a' z i).2 := by
    rw [← hV i, hQ, Fin.cons_zero]
  simpa only [rowVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hHead, Ω, Pi.sub_apply,
    Fin.cons_zero] using hRow

end Counting
