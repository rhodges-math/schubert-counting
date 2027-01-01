module

public import SchubertCounting.Paper.CountingDigitsLatticeSum

/-!
# Optimal pairs: sums, intersections, `π`-multiples and Nakayama

The steps of the minimality argument for optimal pairs of lattices:

* `HasVol.piImg`, `IsFeasPair.piImg`: `(π^j V, π^j R)` is feasible with the same objective;
* `opt_latSum_inter`: the coordinatewise sum and intersection of two feasible pairs are
  feasible, their objectives add to the sum of the two original objectives, and so both the sum
  and the intersection of two optimal pairs are optimal;
* `subset_of_subset_latSum`: if `V_*` contains lifts of a basis of `V/πV`, these lifts generate
  `V` (Nakayama: `V₂ ⊆ V`, `V ⊆ V₂ + πV` give `V ⊆ V₂`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type} [DivisionRing D] {s : ℕ}

/-- `latOf (π^j G) = π^j latOf G`. -/
theorem latOf_piDiag_mul (G : Matrix (Fin s) (Fin s) (Laur D)) (j : ℤ) :
    latOf ((diagonal fun _ => (piPow j : Laur D)) * G) = piImg j (latOf G) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨G *ᵥ v, ⟨v, hv, rfl⟩, by simp only [Matrix.mulVec_mulVec]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, by simp only [Matrix.mulVec_mulVec]⟩

/-- `vol (π^j V) = vol V + s j`. -/
theorem HasVol.piImg {V : Set (Fin s → Laur D)} {v : ℤ} (h : HasVol V v) (j : ℤ) :
    HasVol (piImg j V) (v + s * j) := by
  obtain ⟨G, -, rfl, hG⟩ := h
  have := hG.scale j
  rw [Fintype.card_fin] at this
  exact ⟨_, this.isUnit, latOf_piDiag_mul G j, this⟩

/-- `π^j` commutes with matrices. -/
theorem piDiag_mulVec_comm (j : ℤ) (A : Matrix (Fin s) (Fin s) (Laur D)) (x : Fin s → Laur D) :
    A *ᵥ ((diagonal fun _ => (piPow j : Laur D)) *ᵥ x) =
      (diagonal fun _ => (piPow j : Laur D)) *ᵥ (A *ᵥ x) := by
  have h := piPow_mul_mulVec j A x
  have e : ∀ y : Fin s → Laur D, (diagonal fun _ => (piPow j : Laur D)) *ᵥ y =
      fun i => piPow j * y i := fun y => by funext i; rw [mulVec_diagonal]
  rw [e, e, h]

/-- `(π^j V, π^j R)` is feasible with `(V, R)`. -/
theorem IsFeasPair.piImg {ι : Type*} {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    {V R : Set (Fin s → Laur D)} (h : IsFeasPair A V R) (j : ℤ) :
    IsFeasPair A (piImg j V) (piImg j R) := by
  obtain ⟨⟨GV, hGV, rfl⟩, ⟨GR, hGR, rfl⟩, hf⟩ := h
  have hd : IsUnit (diagonal fun _ : Fin s => (piPow j : Laur D)) := by
    have := (isIntUnit_one.isOrdDet.scale (n := Fin s) (D := D) j).isUnit
    rwa [Matrix.mul_one] at this
  refine ⟨⟨_, hd.mul hGV, latOf_piDiag_mul GV j⟩, ⟨_, hd.mul hGR, latOf_piDiag_mul GR j⟩, ?_⟩
  rintro f _ ⟨x, hx, rfl⟩
  exact ⟨A f *ᵥ x, hf f x hx, (piDiag_mulVec_comm j (A f) x).symm⟩

/-- **Sums and intersections of optimal pairs are optimal.** If every feasible pair has objective
at most `m` and two feasible pairs attain `m`, so do their sum and their intersection. -/
theorem opt_latSum_inter {ι : Type*}
    {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    {m : ℤ} (hm : ∀ (V R : Set (Fin s → Laur D)) (vV vR : ℤ), IsFeasPair A V R → HasVol V vV →
      HasVol R vR → vR - vV ≤ m)
    {V₁ R₁ V₂ R₂ : Set (Fin s → Laur D)} {vV₁ vR₁ vV₂ vR₂ : ℤ} (h₁ : IsFeasPair A V₁ R₁)
    (h₂ : IsFeasPair A V₂ R₂) (hV₁ : HasVol V₁ vV₁) (hR₁ : HasVol R₁ vR₁) (hV₂ : HasVol V₂ vV₂)
    (hR₂ : HasVol R₂ vR₂) (e₁ : vR₁ - vV₁ = m) (e₂ : vR₂ - vV₂ = m) :
    (IsFeasPair A (latSum V₁ V₂) (latSum R₁ R₂) ∧ ∃ vS wS, HasVol (latSum V₁ V₂) vS ∧
      HasVol (latSum R₁ R₂) wS ∧ wS - vS = m) ∧
    (IsFeasPair A (V₁ ∩ V₂) (R₁ ∩ R₂) ∧ ∃ vI wI, HasVol (V₁ ∩ V₂) vI ∧
      HasVol (R₁ ∩ R₂) wI ∧ wI - vI = m) := by
  obtain ⟨vS, vI, hvS, hvI, ev⟩ := hasVol_latSum_inter hV₁ hV₂
  obtain ⟨wS, wI, hwS, hwI, ew⟩ := hasVol_latSum_inter hR₁ hR₂
  have fS : IsFeasPair A (latSum V₁ V₂) (latSum R₁ R₂) := by
    refine ⟨hvS.isLattice, hwS.isLattice, ?_⟩
    rintro f _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, h₁.2.2 f x hx, _, h₂.2.2 f y hy, Matrix.mulVec_add _ _ _⟩
  have fI : IsFeasPair A (V₁ ∩ V₂) (R₁ ∩ R₂) :=
    ⟨hvI.isLattice, hwI.isLattice, fun f x hx => ⟨h₁.2.2 f x hx.1, h₂.2.2 f x hx.2⟩⟩
  have b1 := hm _ _ _ _ fS hvS hwS
  have b2 := hm _ _ _ _ fI hvI hwI
  exact ⟨⟨fS, vS, wS, hvS, hwS, by linarith⟩, ⟨fI, vI, wI, hvI, hwI, by linarith⟩⟩

/-- `π^j V ⊆ V` for `j ≥ 0` and right `𝒪`-closed `V`. -/
theorem piImg_subset {V : Set (Fin s → Laur D)} (hV : IsRClosed V) {j : ℤ} (hj : 0 ≤ j) :
    piImg j V ⊆ V := by
  rintro _ ⟨x, hx, rfl⟩
  show (diagonal fun _ => (piPow j : Laur D)) *ᵥ x ∈ V
  rw [← rMul_piPow]
  exact hV.2.2 x hx _ (isIntL_piPow hj)

/-- If `π^{m-j}𝒪^s ⊆ V` then `π^m𝒪^s ⊆ π^j V`. -/
theorem piLat_subset_piImg {V : Set (Fin s → Laur D)} {m j : ℤ} (h : piLat s (m - j) ⊆ V) :
    piLat s m ⊆ piImg j V := fun x hx => by
  refine ⟨(diagonal fun _ => (piPow (-j) : Laur D)) *ᵥ x, h ?_, ?_⟩
  · have := piDiag_mem_piLat (j := -j) hx
    rwa [show -j + m = m - j by ring] at this
  · show (diagonal fun _ => (piPow j : Laur D)) *ᵥ ((diagonal fun _ => piPow (-j)) *ᵥ x) = x
    rw [piDiag_mulVec_mulVec, add_neg_cancel, piPow_zero, diagonal_one, Matrix.one_mulVec]

/-- **Nakayama.** If `V₂` is right `𝒪`-closed and contains some `π^m𝒪^s`, `V ⊆ π^{-l}𝒪^s` and
`V ⊆ V₂ + πV`, then `V ⊆ V₂`. -/
theorem subset_of_subset_latSum {V V₂ : Set (Fin s → Laur D)} {l : ℕ} {m : ℤ}
    (hV₂ : IsRClosed V₂) (hm : piLat s m ⊆ V₂) (hV : V ⊆ piLat s (-l))
    (h : V ⊆ latSum V₂ (piImg 1 V)) : V ⊆ V₂ := by
  have key : ∀ n : ℕ, ∀ x ∈ V, ∃ y ∈ V₂, ∃ z ∈ V,
      x = y + (diagonal fun _ => (piPow n : Laur D)) *ᵥ z := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨0, hV₂.1, x, hx, ?_⟩
      rw [Nat.cast_zero, piPow_zero, diagonal_one, Matrix.one_mulVec, zero_add]
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := ih x hx
      obtain ⟨y', hy', _, ⟨z', hz', rfl⟩, rfl⟩ := h hz
      refine ⟨y + (diagonal fun _ => (piPow n : Laur D)) *ᵥ y', hV₂.2.1 _ hy _ ?_, z', hz', ?_⟩
      · rw [← rMul_piPow]
        exact hV₂.2.2 y' hy' _ (isIntL_piPow (by positivity))
      · rw [Matrix.mulVec_add, piDiag_mulVec_mulVec, add_assoc]
        push_cast
        rw [add_comm (n : ℤ) 1]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := key (m + l).toNat x hx
  refine hV₂.2.1 _ hy _ (hm ?_)
  exact piLat_mono (by omega) (piDiag_mem_piLat (j := ((m + l).toNat : ℕ)) (hV hz))

end Counting
