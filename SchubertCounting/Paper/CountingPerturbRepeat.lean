module

public import SchubertCounting.Paper.CountingIndependenceRepeatDiff
public import SchubertCounting.Paper.CountingDifferentialMixed

/-!
# The tangent isomorphisms at a repeated scalar solution

Both tangent isomorphisms persist at a repeated scalar solution, as needed for matrix
perturbations of size `h > 1`. At the repetition `p_h = p.repeatBlk h` of a scalar
solution `p` in blocks of size `h`, every coefficient of the linearized equations is a repeated
scalar, so taking `(k, l)` entries of all blocks turns each equation at `p_h` into the same
equation at `p` (`matEntry_mul_scalar`, `matEntry_scalar_mul`, `matEntry_chartDiff`). Hence:
* the tangent isomorphism `(v₁, v₂) ↦ v₁ - g_* v₂` at `p` gives the one at `p_h`;
* its upper analogue persists;
* the chart of `F` covers the tangent space at `p_h` as at `p`.
Existence assembles the entrywise solutions (`blkOfEntries`, `matOfEntries`); uniqueness
compares entries.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- Entries of a parameter list commute with extension by zero. -/
theorem blkEntry_extendZero {d : ℕ} (k l : Fin h) (ξ : Fin d → Matrix (Fin h) (Fin h) R) :
    (fun j => blkEntry k l (extendZero ξ j)) = extendZero fun i => blkEntry k l (ξ i) := by
  funext j
  simp only [extendZero]
  split_ifs <;> simp

/-- A chart differential at repeated parameters, entrywise. -/
theorem matEntry_chartDiff_ext {d : ℕ} (k l : Fin h) (w : List (Fin (n - 1))) (ch : List Bool)
    (q : ℕ → Matrix (Fin 1) (Fin 1) R) (ξ : Fin d → Matrix (Fin h) (Fin h) R) :
    matEntry k l (chartDiff w ch (fun j => blkScalar h (q j)) (extendZero ξ)) =
      chartDiff w ch q (extendZero fun i => blkEntry k l (ξ i)) := by
  rw [matEntry_chartDiff, blkEntry_extendZero]

/-- The block assembled from the entries of the solutions. -/
theorem blkEntry_assemble {d : ℕ} (F : Fin h → Fin h → Fin d → Matrix (Fin 1) (Fin 1) R)
    (k l : Fin h) : (fun i => blkEntry k l (blkOfEntries fun k' l' => F k' l' i)) = F k l :=
  funext fun _ => blkEntry_blkOfEntries _ k l

/-- Two lists of blocks agreeing entrywise are equal. -/
theorem list_ext_entry {d : ℕ} {ξ η : Fin d → Matrix (Fin h) (Fin h) R}
    (H : ∀ k l, (fun i => blkEntry k l (ξ i)) = fun i => blkEntry k l (η i)) : ξ = η :=
  funext fun i => blkEntry_ext fun k l => congrFun (H k l) i

section

variable (p : ChartPoint R n 1 a a' z) (h)

/-- The pair equation of the tangent map `(v₁, v₂) ↦ v₁ - g_* v₂` at the repeated point,
entrywise. -/
theorem matEntry_pairEq (k l : Fin h) (ξ₁ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (ξ₂ : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    matEntry k l (chartDiff (insertionWord a) (scanChoices a z) (p.repeatBlk h).x
          (extendZero ξ₁) * (p.repeatBlk h).b -
        (p.repeatBlk h).T * chartDiff (insertionWord a') (scanChoices a' z) (p.repeatBlk h).y
          (extendZero ξ₂) -
        (N * ((p.repeatBlk h).gA * (p.repeatBlk h).b) +
          (p.repeatBlk h).gA * (p.repeatBlk h).b * β)) =
      chartDiff (insertionWord a) (scanChoices a z) p.x
          (extendZero fun i => blkEntry k l (ξ₁ i)) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y
          (extendZero fun i => blkEntry k l (ξ₂ i)) -
        (matEntry k l N * (p.gA * p.b) + p.gA * p.b * matEntry k l β) := by
  rw [repeatBlk_gA, repeatBlk_b, repeatBlk_T, ← Matrix.map_mul]
  simp only [map_sub, map_add, matEntry_mul_scalar, matEntry_scalar_mul]
  rw [show (p.repeatBlk h).x = fun j => blkScalar h (p.x j) from rfl,
    show (p.repeatBlk h).y = fun j => blkScalar h (p.y j) from rfl,
    matEntry_chartDiff_ext, matEntry_chartDiff_ext]

/-- The equation of the upper analogue of the pair tangent map at the repeated point,
entrywise. -/
theorem matEntry_upperEq (k l : Fin h) (ξ₁ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (ξ₂ : Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R)
    (N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    matEntry k l (chartDiff (insertionWord a) (scanChoices a z) (p.repeatBlk h).x
          (extendZero ξ₁) -
        (p.repeatBlk h).U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a'))
          (p.repeatBlk h).ζ (extendZero ξ₂) * (p.repeatBlk h).c -
        (N * (p.repeatBlk h).gA + (p.repeatBlk h).gA * β)) =
      chartDiff (insertionWord a) (scanChoices a z) p.x
          (extendZero fun i => blkEntry k l (ξ₁ i)) -
        p.U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
          (extendZero fun i => blkEntry k l (ξ₂ i)) * p.c -
        (matEntry k l N * p.gA + p.gA * matEntry k l β) := by
  rw [repeatBlk_gA, repeatBlk_U, repeatBlk_c]
  simp only [map_sub, map_add, matEntry_mul_scalar, matEntry_scalar_mul]
  rw [show (p.repeatBlk h).x = fun j => blkScalar h (p.x j) from rfl,
    show (p.repeatBlk h).ζ = fun j => blkScalar h (p.ζ j) from rfl,
    matEntry_chartDiff_ext, matEntry_chartDiff_ext]

end

end Counting
