module

public import SchubertCounting.Paper.CountingFPOrderLevels
public import SchubertCounting.Paper.CountingFPNormRankSys

/-!
# The code of a leveled linear system

The states are indexed by their canonical state and level in row-major order. The system's
outputs are the coefficients at consecutive primary values.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields Matrix FPLinearAlgebra LinearProgramming Complexity CanonFP

/-- The leveled system with its states and output indexed by finite initial segments. -/
def layerSysFin {K : Type*} [Field K] {g : ℕ} (a : Fin g → ℤ)
    (X : CanonData (Fin g × Bool) K) (m : ℤ) (L : ℕ) :
    LinSystem K (Fin g) (Fin (X.dim * (L + 1))) (Fin (L + 1)) (Fin 1) :=
  FPNormRank.reixSys (layerSys a X.words X.rep.start X.rep.term X.rep.trans m L)
    finProdFinEquiv.symm (Equiv.refl _) finOneEquiv

/-- The fixed signed width accommodates all the comparisons of a leveled system. -/
structure LayerFits {K : Type*} [Field K] {g : ℕ} (W : ℕ) (a : Fin g → ℤ)
    (X : CanonData (Fin g × Bool) K) (m : ℤ) (L : ℕ) : Prop where
  /-- The comparison used in a start coefficient. -/
  start : ∀ i : Fin X.dim, ∀ s : Fin (L + 1), Fits W (wordPot a X.words i + (s.val : ℤ))
  /-- The comparison used in a terminal coefficient. -/
  term : ∀ i : Fin X.dim, ∀ s d : Fin (L + 1),
    Fits W ((d.val : ℤ) - ((s.val : ℤ) + (wordPot a X.words i - m)))
  /-- The comparison used in a transition coefficient. -/
  trans : ∀ l i j, ∀ s t : Fin (L + 1),
    Fits W (loss a (wordPot a X.words) i l j - ((t.val : ℤ) - s.val))

variable (F : FieldCode) (z : List Bool)

/-- An entry of the bordered leveled system, read from the canonical code. -/
def layerEntryS (W g D L : ℕ) (A X M : List Bool) (l r c : ℕ) : List Bool :=
  let b := L + 1
  let n := uval X * b
  if r < n then
    if c < n then
      if l = 0 then if r = c then F.one z else F.zero z
      else layerTransS F z W g D A X (l - 1) (r / b) (c / b) (r % b) (c % b)
    else if l = 0 then layerTermS F z W g D A X M (r / b) (r % b) (c - n)
    else F.zero z
  else if c < n ∧ l = 0 then layerStartS F z W g D A X (c / b) (c % b) else F.zero z

/-- The bordered code of the leveled system. -/
def layerSystemS (W g D L : ℕ) (A X M : List Bool) : List Bool :=
  let n := uval X * (L + 1)
  let q := n + (L + 1)
  let B := (n + 1) * q
  (List.range ((2 * g + 1) * B)).flatMap fun k =>
    layerEntryS F z W g D L A X M (k / B) (k % B / q) (k % B % q)

variable {F z} {W g D L : ℕ} (a : Fin g → ℤ) (X : CanonData (Fin g × Bool) (F.K z))
  (hX : X.dim ≤ D) (hw : ∀ i, (X.words i).length ≤ D) (m : ℤ)
  (hfit : LayerFits W a X m L)

include hX hw hfit in
private theorem layerEntryS_eq_sum {l : ℕ} (hl : l < 2 * g + 1)
    (u : Fin (X.dim * (L + 1)) ⊕ Fin 1) (v : Fin (X.dim * (L + 1)) ⊕ Fin (L + 1)) :
    layerEntryS F z W g D L (vecStr W (padVec a) g) (canonCode F z g D X) (word W m)
      l (finSumFinEquiv u) (finSumFinEquiv v) =
      F.enc z (bordAt F z (layerSysFin a X m L) l (finSumFinEquiv u) (finSumFinEquiv v)) := by
  have hQ : (layerSysFin a X m L).Q₀ = 1 := by
    simp [layerSysFin, FPNormRank.reixSys, layerSys, submatrix_one_equiv]
  unfold layerEntryS
  rw [uval_canonCode X hX, bordAt, dite_eq_left ⟨(finSumFinEquiv u).2, (finSumFinEquiv v).2⟩,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases u with u | u <;> rcases v with v | v
  · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, u.isLt, v.isLt, ite_true]
    by_cases h0 : l = 0
    · by_cases he : (u : ℕ) = v
      <;> simp [h0, LinSystem.bord₀, hQ, Matrix.one_apply, Fin.ext_iff, he, F.zero_eq, F.one_eq]
    · have hℓ : l - 1 < 2 * g := by omega
      simp only [h0, ite_false, dite_eq_left hℓ, LinSystem.bordℓ, Matrix.fromBlocks_apply₁₁]
      let p : Fin X.dim × Fin (L + 1) := finProdFinEquiv.symm u
      let q : Fin X.dim × Fin (L + 1) := finProdFinEquiv.symm v
      have he := layerTransS_eq a X hX hw m (letOf (l - 1) hℓ) p.1 q.1 p.2 q.2
        (hfit.trans (letOf (l - 1) hℓ) p.1 q.1 p.2 q.2)
      rw [letIdx_letOf hℓ] at he
      exact he
  · have hv : ¬ X.dim * (L + 1) + v.val < X.dim * (L + 1) := by omega
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd, u.isLt, hv, ite_true, ite_false, Nat.add_sub_cancel_left]
    by_cases h0 : l = 0
    · simp only [h0, ite_true, LinSystem.bord₀, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
      let p : Fin X.dim × Fin (L + 1) := finProdFinEquiv.symm u
      exact layerTermS_eq a X hX hw m p.1 p.2 v (hfit.term p.1 p.2 v)
    · have hℓ : l - 1 < 2 * g := by omega
      simp [h0, hℓ, LinSystem.bordℓ, F.zero_eq]
  · have hu : ¬ X.dim * (L + 1) + u.val < X.dim * (L + 1) := by omega
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd, hu, v.isLt, true_and, ite_false]
    by_cases h0 : l = 0
    · simp only [h0, ite_true, LinSystem.bord₀, Matrix.fromBlocks_apply₂₁]
      let q : Fin X.dim × Fin (L + 1) := finProdFinEquiv.symm v
      exact layerStartS_eq a X hX hw m q.1 q.2 (hfit.start q.1 q.2)
    · have hℓ : l - 1 < 2 * g := by omega
      simp [h0, hℓ, LinSystem.bordℓ, F.zero_eq]
  · have hv : ¬ X.dim * (L + 1) + v.val < X.dim * (L + 1) := by omega
    by_cases h0 : l = 0
    · simp [h0, finSumFinEquiv_apply_right, hv, LinSystem.bord₀, F.zero_eq]
    · have hℓ : l - 1 < 2 * g := by omega
      simp [h0, hℓ, finSumFinEquiv_apply_right, hv, LinSystem.bordℓ, F.zero_eq]

include hX hw hfit in
/-- The bordered code assembled from a canonical form is the code of its leveled system. -/
theorem layerSystemS_eq :
    layerSystemS F z W g D L (vecStr W (padVec a) g) (canonCode F z g D X) (word W m) =
      sysCode F z (layerSysFin a X m L) := by
  unfold layerSystemS sysCode
  rw [uval_canonCode X hX]
  refine List.flatMap_congr fun k hk => ?_
  let P := X.dim * (L + 1) + 1
  let Q := X.dim * (L + 1) + (L + 1)
  have h := List.mem_range.1 hk
  have hl : k / (P * Q) < 2 * g + 1 := div_lt_of_lt_mul' h
  have hrem : k % (P * Q) < P * Q := mod_lt_of_lt_mul' h
  have hr : k % (P * Q) / Q < P := div_lt_of_lt_mul' hrem
  have hc : k % (P * Q) % Q < Q := mod_lt_of_lt_mul' hrem
  have hEq := layerEntryS_eq_sum a X hX hw m hfit hl
    (finSumFinEquiv.symm ⟨_, hr⟩) (finSumFinEquiv.symm ⟨_, hc⟩)
  simpa only [Equiv.apply_symm_apply] using hEq

end SkewFP

end Counting
