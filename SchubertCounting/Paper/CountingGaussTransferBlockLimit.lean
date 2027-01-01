module

public import SchubertCounting.Paper.CountingGaussTransferMatrixLimit

/-!
# Endpoint transfer of least block values

An anchor solve at a fixed endpoint has the same finite block minima as
the interpolated solve for large auxiliary cost. Along the entire path,
constancy of the target and a uniform inverse bound recover the endpoint.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix Filter

variable {K E r c j : Type*} [Field K] [Field E] [Fintype r] [Fintype c] [DecidableEq c] [Fintype j]

/-- The least entry value of a block. -/
noncomputable def blockMin (ν : AddValuation E (WithTop ℝ)) (x : j → E) : WithTop ℝ :=
  Finset.univ.inf fun i => ν (x i)

omit [Fintype r] [Fintype c] [DecidableEq c] in
/-- The least value of a difference is at least the smaller least value. -/
theorem blockMin_sub_ge (ν : AddValuation E (WithTop ℝ)) (x y : j → E) :
    min (blockMin ν x) (blockMin ν y) ≤ blockMin ν (x - y) := by
  change min (blockMin ν x) (blockMin ν y) ≤ Finset.univ.inf fun i => ν ((x - y) i)
  rw [Finset.le_inf_iff]
  intro i hi
  exact (le_min ((min_le_left _ _).trans (Finset.inf_le (f := fun i => ν (x i)) hi))
    ((min_le_right _ _).trans (Finset.inf_le (f := fun i => ν (y i)) hi))).trans (ν.map_sub _ _)

omit [Fintype r] [Fintype c] [DecidableEq c] in
/-- Two blocks whose difference has least value at least `B` have the same least value when one of
them is below `B`. -/
theorem blockMin_eq_of_sub_high (ν : AddValuation E (WithTop ℝ)) (x y : j → E)
    (B : WithTop ℝ) (he : B ≤ blockMin ν (x - y))
    (hfin : blockMin ν x < B ∨ blockMin ν y < B) :
    blockMin ν x = blockMin ν y := by
  have h₁ := blockMin_sub_ge ν (x - y) x
  have h₂ := blockMin_sub_ge ν y (-(x - y))
  rw [show x - y - x = -y by abel, show blockMin ν (-y) = blockMin ν y by
    simp only [blockMin, Pi.neg_apply, AddValuation.map_neg]] at h₁
  rw [show y - -(x - y) = x by abel, show blockMin ν (-(x - y)) = blockMin ν (x - y) by
    simp only [blockMin, Pi.neg_apply, AddValuation.map_neg]] at h₂
  have hxy : min B (blockMin ν x) ≤ blockMin ν y := (min_le_min_right _ he).trans h₁
  have hyx : min (blockMin ν y) B ≤ blockMin ν x := (min_le_min_left _ he).trans h₂
  rcases hfin with hx | hy
  · have hy' : blockMin ν y < B := by
      by_contra! h
      exact hx.not_ge ((min_eq_right h ▸ hyx))
    exact le_antisymm (min_eq_right hx.le ▸ hxy) (min_eq_left hy'.le ▸ hyx)
  · have hx' : blockMin ν x < B := by
      by_contra! h
      exact hy.not_ge ((min_eq_left h ▸ hxy))
    exact le_antisymm (min_eq_right hx'.le ▸ hxy) (min_eq_left hy.le ▸ hyx)

local notation "RIdx" => (r × j)

/-- The target blocks produced by an invertible anchor square. -/
def solveBlockGraph (A : Matrix RIdx c E) (U : (Matrix c c E)ˣ) (t : c → E) : RIdx → E :=
  (A * (↑U⁻¹ : Matrix c c E)) *ᵥ t

/-- The specified values occur in the anchored block graph. -/
def BlockGraphTest (ν : AddValuation E (WithTop ℝ)) (A : Matrix RIdx c E)
    (obs : c → RIdx) (t : c → E) (ω : r → ℝ) : Prop :=
  ∃ U : (Matrix c c E)ˣ, (U : Matrix c c E) = A.submatrix obs id ∧
    ∀ p, blockMin ν (fun j => solveBlockGraph A U t (p, j)) = ↑(ω p)

omit [Fintype r] [Fintype c] [DecidableEq c] in
private theorem eventually_solveBlock_min (f : K →+* E) (ν₀ : AddValuation K (WithTop ℝ))
    (ν : ℝ → AddValuation E (WithTop ℝ)) (hf : ∀ h x, ν h (f x) = ν₀ x)
    (x : RIdx → E) (y : RIdx → K) (p : r)
    (he : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i, (B : WithTop ℝ) ≤ ν h (x i - f (y i)))
    (B : ℝ) :
    ∀ᶠ h : ℝ in atTop,
      blockMin (ν h) (fun j => x (p, j)) < (B : WithTop ℝ) ∨
        blockMin ν₀ (fun j => y (p, j)) < (B : WithTop ℝ) →
      blockMin (ν h) (fun j => x (p, j)) = blockMin ν₀ (fun j => y (p, j)) := by
  filter_upwards [he B] with h hB
  have hEq : blockMin (ν h) (fun j => f (y (p, j))) = blockMin ν₀ (fun j => y (p, j)) := by
    simp only [blockMin, hf]
  rw [← hEq]
  apply blockMin_eq_of_sub_high
  rw [blockMin, Finset.le_inf_iff]
  exact fun j _ => hB (p, j)

/-- Propagation of the block values and uniform inverse bounds transport
the graph test between auxiliary cost zero and the fixed endpoint. -/
theorem blockGraph_fixed_limit_iff (f : K →+* E) (ν₀ : AddValuation K (WithTop ℝ))
    (ν : ℝ → AddValuation E (WithTop ℝ)) (hf : ∀ h x, ν h (f x) = ν₀ x)
    (A : Matrix RIdx c E) (A₀ : Matrix RIdx c K) (obs : c → RIdx) (t : c → K) (ω : r → ℝ)
    (hA : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j, (B : WithTop ℝ) ≤ ν h ((A - A₀.map f) i j))
    (hconst : ∀ (U : (Matrix c c E)ˣ), (U : Matrix c c E) = A.submatrix obs id →
      ∀ h₀ : ℝ, 0 ≤ h₀ →
      (∀ p, blockMin (ν h₀) (fun j => solveBlockGraph A U (f ∘ t) (p, j)) = ↑(ω p)) →
      ∀ h : ℝ, 0 ≤ h →
      ∀ p, blockMin (ν h) (fun j => solveBlockGraph A U (f ∘ t) (p, j)) = ↑(ω p))
    (hbound : ∀ (U : (Matrix c c E)ˣ), (U : Matrix c c E) = A.submatrix obs id →
      (∀ h : ℝ, 0 ≤ h →
        ∀ p, blockMin (ν h) (fun j => solveBlockGraph A U (f ∘ t) (p, j)) = ↑(ω p)) →
      ∃ b : ℝ, ∀ h : ℝ, 0 ≤ h → ∀ i j, (b : WithTop ℝ) ≤ ν h ((↑U⁻¹ : Matrix c c E) i j)) :
    BlockGraphTest (ν 0) A obs (f ∘ t) ω ↔ BlockGraphTest ν₀ A₀ obs t ω := by
  constructor
  · rintro ⟨U, hU, hzero⟩
    have fixed := hconst U hU 0 le_rfl hzero
    obtain ⟨b, hb⟩ := hbound U hU fixed
    have hJ : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j,
        (B : WithTop ℝ) ≤ ν h (((U : Matrix c c E) - (A₀.submatrix obs id).map f) i j) := by
      intro B
      rw [hU]
      exact (hA B).mono fun _ he i j => he (obs i) j
    obtain ⟨W, hW⟩ := fixed_limit_unit_of_inverse_bound f ν₀ ν hf U _ hJ b hb
    have hbT : ∀ᶠ h : ℝ in atTop, ∀ i j, (b : WithTop ℝ) ≤ ν h ((↑U⁻¹ : Matrix c c E) i j) :=
      (eventually_ge_atTop (0 : ℝ)).mono hb
    have hE := eventually_fixed_solve_error f ν₀ ν hf A A₀ hA obs t U W hU hW b hbT
    refine ⟨W, hW, fun p => ?_⟩
    obtain ⟨h, he, hge⟩ := ((eventually_solveBlock_min f ν₀ ν hf _ _ p hE (ω p + 1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have hh := fixed h hge p
    exact (he (Or.inl (hh ▸ (WithTop.coe_lt_coe.mpr (lt_add_one (ω p)))))).symm.trans hh
  · rintro ⟨W, hW, hω⟩
    have hJ : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j,
        (B : WithTop ℝ) ≤ ν h ((A.submatrix obs id - (↑W : Matrix c c K).map f) i j) := by
      intro B
      rw [hW]
      exact (hA B).mono fun _ he i j => he (obs i) j
    obtain ⟨U, hU, b, hb⟩ := unit_of_fixed_limit f ν₀ ν hf (A.submatrix obs id) W hJ
    have hE := eventually_fixed_solve_error f ν₀ ν hf A A₀ hA obs t U W hU hW b hb
    have hTail : ∀ᶠ h : ℝ in atTop, ∀ p,
        blockMin (ν h) (fun j => solveBlockGraph A U (f ∘ t) (p, j)) = ↑(ω p) := by
      apply eventually_all.mpr
      intro p
      filter_upwards [eventually_solveBlock_min f ν₀ ν hf _ _ p hE (ω p + 1)] with h he
      exact (he (Or.inr ((hω p) ▸ (WithTop.coe_lt_coe.mpr (lt_add_one (ω p)))))).trans (hω p)
    obtain ⟨h, hh, hge⟩ := (hTail.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨U, hU, hconst U hU h hge hh 0 le_rfl⟩

end Counting.GaussSeries
