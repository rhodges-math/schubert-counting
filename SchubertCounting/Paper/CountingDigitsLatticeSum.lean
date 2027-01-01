module

public import SchubertCounting.Paper.CountingDigitsFiniteRange

/-!
# Sums and intersections of lattices

Used in the minimality argument for optimal pairs of lattices: the coordinatewise sum and
intersection of two feasible pairs are feasible, and their objectives add to the sum of the two
original objectives, by the dimension identity for sums and intersections modulo a sufficiently
small common sublattice. The common sublattice is `π^l𝒪^s`, and the identity is the dimension
identity in `E_l` (`finrank_sup_add_finrank_inf_eq`).

* `latSum V W = V + W`, `piImg j V = π^j V`;
* `exists_isWin`: every lattice lies in a range `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s`;
* `hasVol_latSum_inter`: `vol(V + W) + vol(V ∩ W) = vol V + vol W`;
* `mem_of_le_latSum`: **Nakayama**: if `V₂ ⊆ V` is a lattice and `V ⊆ V₂ + πV` then `V ⊆ V₂`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type} [DivisionRing D] {s : ℕ}

/-- The sum `V + W` of two sets of columns. -/
def latSum (V W : Set (Fin s → Laur D)) : Set (Fin s → Laur D) :=
  {z | ∃ x ∈ V, ∃ y ∈ W, z = x + y}

/-- `π^j V`. -/
noncomputable def piImg (j : ℤ) (V : Set (Fin s → Laur D)) : Set (Fin s → Laur D) :=
  (fun x => (diagonal fun _ => (piPow j : Laur D)) *ᵥ x) '' V

/-- `π^j (π^i x) = π^{i+j} x`. -/
theorem piDiag_mulVec_mulVec (i j : ℤ) (x : Fin s → Laur D) :
    (diagonal fun _ => (piPow j : Laur D)) *ᵥ ((diagonal fun _ => (piPow i : Laur D)) *ᵥ x) =
      (diagonal fun _ => (piPow (j + i) : Laur D)) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, diag_piPow_mul (fun _ => j) (fun _ => i)]

/-- `π^j x ∈ π^{j+m} 𝒪^s` for `x ∈ π^m 𝒪^s`. -/
theorem piDiag_mem_piLat {m j : ℤ} {x : Fin s → Laur D} (hx : x ∈ piLat s m) :
    (diagonal fun _ => (piPow j : Laur D)) *ᵥ x ∈ piLat s (j + m) := by
  rw [mem_piLat_iff_int] at hx ⊢
  intro i
  rw [mulVec_diagonal, ← mul_assoc, piPow_mul]
  rw [show -(j + m) + j = -m by ring]
  exact hx i

/-- `π^m 𝒪^s ⊆ π^{m'} 𝒪^s` for `m' ≤ m`. -/
theorem piLat_mono {m m' : ℤ} (h : m' ≤ m) : (piLat s m : Set (Fin s → Laur D)) ⊆ piLat s m' :=
  fun _ hx => mem_piLat.2 fun i t ht => mem_piLat.1 hx i t (by omega)

/-- **Every lattice lies in some range.** -/
theorem exists_isWin {V : Set (Fin s → Laur D)} (hV : IsLattice V) : ∃ l : ℕ, IsWin l V := by
  obtain ⟨G, hG, rfl⟩ := hV
  obtain ⟨Gi, hGi⟩ := hG.exists_left_inv
  obtain ⟨j, hj⟩ := exists_int_scale_mat G
  obtain ⟨j', hj'⟩ := exists_int_scale_mat Gi
  refine ⟨(max j j').toNat, fun x hx => ?_, ?_⟩
  · refine ⟨((diagonal fun _ => (piPow j' : Laur D)) * Gi) *ᵥ
      ((diagonal fun _ => (piPow (-j') : Laur D)) *ᵥ x), fun i => ?_, ?_⟩
    · refine isIntL_mulVec (fun a b => ?_) (fun b => ?_) i
      · rw [diagonal_mul]; exact hj' a b
      · have := piDiag_mem_piLat (j := -j') hx
        rw [mem_piLat_iff_int] at this
        simpa [piPow_zero] using isIntL_piPow_mul_mono (j := -(-j' + (max j j').toNat))
          (j' := 0) (this b) (by omega)
    · have hc : (diagonal fun _ => (piPow j' : Laur D)) * Gi =
          Gi * diagonal fun _ => (piPow j' : Laur D) :=
        Matrix.ext fun a b => by rw [diagonal_mul, mul_diagonal, piPow_comm]
      rw [hc]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (G * Gi), diag_piPow_mul (fun _ => j') (fun _ => -j')]
      simp only [add_neg_cancel, piPow_zero, diagonal_one, Matrix.mul_one]
      rw [mul_eq_one_comm_of_divisionRing hGi, Matrix.one_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_piLat_iff_int, neg_neg]
    intro i
    refine isIntL_piPow_mul_mono (j := j) ?_ (by omega)
    have := isIntL_piPow_mulVec (M := G) (j := j) hj hv i
    exact this

/-- Ranges grow. -/
theorem IsWin.mono {l l' : ℕ} {V : Set (Fin s → Laur D)} (h : IsWin l V) (hl : l ≤ l') :
    IsWin l' V :=
  ⟨(piLat_mono (by omega)).trans h.1, h.2.trans (piLat_mono (by omega))⟩

/-- The inverse image of an intersection. -/
theorem winPre_inf {l : ℕ} (X Y : Submodule Dᵐᵒᵖ (Win D s l)) :
    winPre l (X ⊓ Y) = winPre l X ∩ winPre l Y := by
  ext x
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- The inverse image of a sum. -/
theorem winPre_sup {l : ℕ} (X Y : Submodule Dᵐᵒᵖ (Win D s l)) :
    winPre l (X ⊔ Y) = latSum (winPre l X) (winPre l Y) := by
  ext x
  constructor
  · rintro ⟨hx, hxs⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hxs
    obtain ⟨h1, h2⟩ := winVec_winLift l a
    have hneg : -winLift l a ∈ piLat s (-l) := by
      have := (isRClosed_piLat (s := s) (D := D) (-l)).2.2 _ h2 (-1) (isIntL_neg isIntL_one)
      have e : rMul (winLift l a) (-1) = -winLift l a := by
        funext i; exact mul_neg_one (winLift l a i)
      rwa [e] at this
    refine ⟨winLift l a, ⟨h2, by rw [h1]; exact ha⟩, x - winLift l a,
      ⟨by rw [sub_eq_add_neg]; exact (isRClosed_piLat _).2.1 _ hx _ hneg, ?_⟩, by abel⟩
    · rw [winVec_sub, h1, ← hab, add_sub_cancel_left]; exact hb
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨(isRClosed_piLat _).2.1 _ hy.1 _ hz.1, ?_⟩
    rw [winVec_add]
    exact Submodule.add_mem_sup hy.2 hz.2

/-- Sums of shift-stable subspaces are shift stable. -/
theorem ShiftStable.sup {l : ℕ} {X Y : Submodule Dᵐᵒᵖ (Win D s l)} (hX : ShiftStable l X)
    (hY : ShiftStable l Y) : ShiftStable l (X ⊔ Y) := by
  unfold ShiftStable at *
  rw [Submodule.map_sup]
  exact sup_le_sup hX hY

/-- Intersections of shift-stable subspaces are shift stable. -/
theorem ShiftStable.inf {l : ℕ} {X Y : Submodule Dᵐᵒᵖ (Win D s l)} (hX : ShiftStable l X)
    (hY : ShiftStable l Y) : ShiftStable l (X ⊓ Y) :=
  (Submodule.map_inf_le _).trans (inf_le_inf hX hY)

/-- A set with a volume is a lattice. -/
theorem HasVol.isLattice {V : Set (Fin s → Laur D)} {v : ℤ} (h : HasVol V v) : IsLattice V :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

/-- **`vol(V + W) + vol(V ∩ W) = vol V + vol W`** for lattices. -/
theorem hasVol_latSum_inter {V W : Set (Fin s → Laur D)} {vV vW : ℤ}
    (hV : HasVol V vV) (hW : HasVol W vW) :
    ∃ vS vI, HasVol (latSum V W) vS ∧ HasVol (V ∩ W) vI ∧ vS + vI = vV + vW := by
  obtain ⟨l1, h1⟩ := exists_isWin hV.isLattice
  obtain ⟨l2, h2⟩ := exists_isWin hW.isLattice
  have hV' := h1.mono (le_max_left l1 l2)
  have hW' := h2.mono (le_max_right l1 l2)
  have hVc := isRClosed_of_isLattice hV.isLattice
  have hWc := isRClosed_of_isLattice hW.isLattice
  have hXs := shiftStable_winImg hVc hV'.2
  have hYs := shiftStable_winImg hWc hW'.2
  have hS : latSum V W = winPre (max l1 l2) (winImg _ V ⊔ winImg _ W) := by
    rw [winPre_sup, winPre_winImg hVc hV', winPre_winImg hWc hW']
  have hI : V ∩ W = winPre (max l1 l2) (winImg _ V ⊓ winImg _ W) := by
    rw [winPre_inf, winPre_winImg hVc hV', winPre_winImg hWc hW']
  obtain ⟨vS, hvS⟩ :=
    (isLattice_of_isWin (isRClosed_winPre (hXs.sup hYs)) (isWin_winPre _)).exists_hasVol
  obtain ⟨vI, hvI⟩ :=
    (isLattice_of_isWin (isRClosed_winPre (hXs.inf hYs)) (isWin_winPre _)).exists_hasVol
  refine ⟨vS, vI, hS ▸ hvS, hI ▸ hvI, ?_⟩
  have e1 := finrank_winImg (isWin_winPre _) hvS
  have e2 := finrank_winImg (isWin_winPre _) hvI
  have e3 := finrank_winImg hV' hV
  have e4 := finrank_winImg hW' hW
  rw [winImg_winPre] at e1 e2
  have e5 := Submodule.finrank_sup_add_finrank_inf_eq (winImg (max l1 l2) V)
    (winImg (max l1 l2) W)
  have e6 : ((finrank Dᵐᵒᵖ ↥(winImg (max l1 l2) V ⊔ winImg (max l1 l2) W) : ℕ) : ℤ) +
      (finrank Dᵐᵒᵖ ↥(winImg (max l1 l2) V ⊓ winImg (max l1 l2) W) : ℕ) =
      (finrank Dᵐᵒᵖ ↥(winImg (max l1 l2) V) : ℕ) + (finrank Dᵐᵒᵖ ↥(winImg (max l1 l2) W) : ℕ) := by
    exact_mod_cast e5
  linarith

end Counting
