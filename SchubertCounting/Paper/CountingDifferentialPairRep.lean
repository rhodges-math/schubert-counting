module

public import SchubertCounting.Paper.CountingDifferentialPiForm

/-!
# Covectors on the pair (the differential identity)

A covector `ψ` supported on `x, y` pulls back to `g` and vanishes on the lower variations
`gA β gB⁻¹`, `β` upper, which keep both flags fixed (`LinTangent.xy_parts`). Extending it by
zero on all these maps and then linearly to all matrices gives a representative `η` with
`gB⁻¹ η gA` strictly upper (`IsDiff.exists_rep_pair`). For it the chart pullbacks are the
components of `ψ`: `dΦ_F*(b gB⁻¹ η) = ψ_x` and `dΦ_G*(gB⁻¹ η g) = -ψ_y`
(`IsDiff.chartPull_pair`), by the pair directions of `IsDiff.pair_dirs`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The pairing with a list supported on the `x`- and `y`-positions. -/
theorem lpair_xPos {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hψ : SupportedOn IsXPos ψ) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    lpair ψ ξ = ∑ k : Fin (paramCount a z), (outX ψ k * outX ξ k).trace +
      ∑ k : Fin (paramCount a' z), (outY ψ k * outY ξ k).trace := by
  rw [lpair, sum_xPos _ fun i hi => by rw [hψ i hi, Matrix.zero_mul, Matrix.trace_zero]]
  simp [outX, outY]

/-- Blocks are determined by their trace pairings. -/
theorem eq_of_trace_mul {A B : Matrix (Fin h) (Fin h) R}
    (hAB : ∀ M : Matrix (Fin h) (Fin h) R, (A * M).trace = (B * M).trace) : A = B :=
  sub_eq_zero.mp (eq_zero_of_trace_mul fun M => by
    rw [Matrix.sub_mul, Matrix.trace_sub, hAB, sub_self])

/-- An upper matrix is its own upper part. -/
theorem IsUpper.projGe_eq {β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hβ : IsUpper β) : projGe β = β := by
  ext i j : 1
  rw [projGe_apply]
  split_ifs with hij
  · rfl
  · exact (hβ i j (not_le.mp hij)).symm

/-- The block trace against a chart differential in finitely many directions. -/
theorem btr_mul_chartDiff_fin (a z : Equiv.Perm (Fin n)) (q : ℕ → Matrix (Fin h) (Fin h) R)
    (κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (ξ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) :
    btr (κ * chartDiff (insertionWord a) (scanChoices a z) q (extendZero ξ)) =
      ∑ k : Fin (paramCount a z),
        (chartPull (insertionWord a) (scanChoices a z) q κ k * ξ k).trace := by
  rw [btr_mul_chartDiff, omitCount_chart, seqPair_eq_sum, Finset.sum_range]
  simp [extendZero]

/-- The trace pairing against a list with one nonzero entry. -/
theorem sum_trace_mul_single {m : ℕ} (c : Fin m → Matrix (Fin h) (Fin h) R) (k : Fin m)
    (M : Matrix (Fin h) (Fin h) R) :
    ∑ k' : Fin m, (c k' * (Pi.single k M : Fin m → Matrix (Fin h) (Fin h) R) k').trace =
      (c k * M).trace := by
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  simp

namespace IsDiff

variable {p : ChartPoint R n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- **The chart pullbacks on the pair**: for a representative `η` of a covector `ψ` supported on
`x, y`, `dΦ_F*(b gB⁻¹ η) = ψ_x` and `dΦ_G*(gB⁻¹ η g) = -ψ_y` (`z ≤ a`, `z ≤ a'`). -/
theorem chartPull_pair (hD : IsDiff p D) (hpair : PairTangentIso p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hψ : SupportedOn IsXPos ψ)
    {η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hη : RepresentsAdj D η ψ)
    {gBi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hgB : p.gB * gBi = 1) :
    (∀ k < paramCount a z,
      chartPull (insertionWord a) (scanChoices a z) p.x (p.b * gBi * η) k = outX ψ k) ∧
    (∀ k < paramCount a' z,
      chartPull (insertionWord a') (scanChoices a' z) p.y (gBi * η * p.T) k = -outY ψ k) := by
  set cA := chartPull (insertionWord a) (scanChoices a z) p.x (p.b * gBi * η)
  set cB := chartPull (insertionWord a') (scanChoices a' z) p.y (gBi * η * p.T)
  have key : ∀ (ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
      (ξy : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R),
      ∑ k : Fin (paramCount a z), (cA k * ξx k).trace -
        ∑ k : Fin (paramCount a' z), (cB k * ξy k).trace =
      ∑ k : Fin (paramCount a z), (outX ψ k * ξx k).trace +
        ∑ k : Fin (paramCount a' z), (outY ψ k * ξy k).trace := by
    intro ξx ξy
    obtain ⟨δT, hl, eT, hx, hy⟩ := hD.pair_dirs hpair hzA hzB ξx ξy
    have e := hη δT hl
    have e0 : η * δT = η * (δT * p.gB) * gBi := by simp only [Matrix.mul_assoc, hgB, Matrix.mul_one]
    rw [e0, eT, btr_mul_comm, Matrix.mul_sub, Matrix.mul_sub, btr_sub,
      show gBi * (η * (chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b)) =
        (gBi * η * chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx)) * p.b by
        simp only [Matrix.mul_assoc],
      btr_mul_comm _ p.b, show gBi * (η * (p.T * chartDiff (insertionWord a') (scanChoices a' z)
        p.y (extendZero ξy))) = gBi * η * p.T * chartDiff (insertionWord a') (scanChoices a' z)
        p.y (extendZero ξy) by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, btr_mul_chartDiff_fin, btr_mul_chartDiff_fin,
      lpair_xPos hψ, hx, hy] at e
    rw [e]
    simp [extendZero]
  refine ⟨fun k hk => eq_of_trace_mul fun M => ?_, fun k hk => eq_of_trace_mul fun M => ?_⟩
  · have e := key (Pi.single ⟨k, hk⟩ M) 0
    simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero,
      sub_zero, add_zero, sum_trace_mul_single] at e
    exact e
  · have e := key 0 (Pi.single ⟨k, hk⟩ M)
    simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero,
      zero_sub, zero_add, sum_trace_mul_single] at e
    rw [Matrix.neg_mul, Matrix.trace_neg, ← e, neg_neg]

end IsDiff

namespace IsDiff

section Field

variable {K : Type*} [Field K] {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- **The special representative on the pair**: a covector supported on `x, y` has a
representative `η` annihilating `gA β gB⁻¹` for all upper `β`, i.e. with `gB⁻¹ η gA`
strictly upper. -/
theorem exists_rep_pair (hD : IsDiff p D) (hpair : PairTangentIso p)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K} (hψ : SupportedOn IsXPos ψ)
    {gBi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hgBi : gBi * p.gB = 1) :
    ∃ η, RepresentsAdj D η ψ ∧ IsStrictUpperTri (gBi * η * p.gA) := by
  have pGa : ∀ X Y : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      projGe (X + Y) = projGe X + projGe Y := fun X Y => by
    ext i j : 1; simp only [projGe_apply, Matrix.add_apply]; split_ifs <;> simp
  have pGs : ∀ (t : K) (X : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)),
      projGe (t • X) = t • projGe X := fun t X => by
    ext i j : 1; simp only [projGe_apply, Matrix.smul_apply]; split_ifs <;> simp
  let A : (Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) ×
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) :=
    { toFun := fun m => projLe m.1 + p.gA * projGe m.2 * gBi
      map_add' := fun m m' => by
        simp only [Prod.fst_add, Prod.snd_add, projLe_add, pGa, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun t m => by
        simp only [Prod.smul_fst, Prod.smul_snd, projLe_smul, pGs, Matrix.mul_smul,
          Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have hker : ∀ m, A m = 0 → ((hD.pull ψ).comp (LinearMap.fst K _ _)) m = 0 := by
    intro m hm
    change projLe m.1 + p.gA * projGe m.2 * gBi = 0 at hm
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, pull_apply]
    have hl := isLowerTri_projLe m.1
    have hup : IsUpper (-projGe m.2) := fun r c hcr => by
      simp [not_le.mpr hcr]
    have eT : projLe m.1 * p.gB = chartDiff (insertionWord a) (scanChoices a z) p.x
        (extendZero (0 : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K)) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y
          (extendZero (0 : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K)) +
        p.gA * -projGe m.2 := by
      rw [eq_neg_of_add_eq_zero_left hm, extendZero_zero, extendZero_zero, chartDiff_zero,
        chartDiff_zero, Matrix.neg_mul, Matrix.mul_assoc, hgBi, Matrix.mul_one]
      simp
    obtain ⟨hx, hy⟩ := (hD.tangent _ hl).xy_parts hpair 0 0 _ hup eT
    rw [lpair_xPos hψ, hx, hy, extendZero_zero, extendZero_zero]
    simp
  obtain ⟨η, hη⟩ := exists_btr_eq_comp A _ hker
  refine ⟨η, fun δT hl => ?_, fun i j hji => eq_zero_of_trace_mul fun M => ?_⟩
  · have e := hη (δT, 0)
    change btr (η * (projLe δT + p.gA * projGe 0 * gBi)) = hD.pull ψ δT at e
    have h0 : projGe (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 0 := by
      ext i j : 1; simp
    rw [h0, Matrix.mul_zero, Matrix.zero_mul, add_zero, hl.projLe_eq, pull_apply,
      hl.projLe_eq] at e
    exact e
  · have hup : IsUpper (single j i M) := fun r c hcr => by
      rw [single_apply]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact absurd hji (not_le.mpr hcr)
      · rfl
    have e := hη (0, single j i M)
    change btr (η * (projLe 0 + p.gA * projGe (single j i M) * gBi)) =
      hD.pull ψ 0 at e
    rw [map_zero, hup.projGe_eq] at e
    have hl0 : projLe (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 0 := by
      ext i j : 1; simp
    rw [hl0, zero_add, ← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      btr_mul_single] at e
    exact e

end Field

end IsDiff

end Counting
