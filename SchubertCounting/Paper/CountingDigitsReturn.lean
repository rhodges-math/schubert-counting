module

public import SchubertCounting.Paper.CountingDigitsTrialLemma
public import SchubertCounting.Paper.CountingDigitsStrictUnique

/-!
# The common shift and the doubling

* **The common shift** (`piScale`): `π^j M` entrywise, with `(π^j M) x = π^j (M x)`
  (`piScale_mulVec`);
* the doubling (`doublingExp`): the least `k` such that the computed pair at `l = 2^k` lies in
  the interior of the window.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type} [DivisionRing D] {s : ℕ}

/-- `π^j M`, entrywise. -/
noncomputable def piScale {m n : Type*} (j : ℤ) (M : Matrix m n (Laur D)) : Matrix m n (Laur D) :=
  Matrix.of fun i k => piPow j * M i k

/-- `(π^j M) x = π^j (M x)`. -/
theorem piScale_mulVec (j : ℤ) (M : Matrix (Fin s) (Fin s) (Laur D)) (x : Fin s → Laur D) :
    piScale j M *ᵥ x = (diagonal fun _ => (piPow j : Laur D)) *ᵥ (M *ᵥ x) := by
  funext i
  rw [mulVec_diagonal]
  simp only [piScale, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- **The doubling**: the least `k` such that the interior test succeeds at `l = 2^k`. -/
def doublingExp (test : ℕ → Prop) [DecidablePred test] (h : ∃ k, test (2 ^ k)) : ℕ :=
  Nat.find h

end Counting
