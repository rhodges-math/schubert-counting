module

public import SchubertCounting.Paper.CountingFoldedLeading

/-! # Evaluations of folded polynomial products -/

@[expose] public section

namespace Counting

open Matrix

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {t d m : ℕ}

local notation "ι" => algebraMap k E

/-- The folded polynomial matrix evaluated at a central scalar. -/
def foldedWindow (γ x : k) (p : Fin t → Fin d → E) : Matrix (Fin t) (Fin t) E :=
  Matrix.of fun i j => foldedEval (x * γ ^ j.val) (p i)

/-- Evaluate every coordinate of a polynomial column at a central scalar. -/
def foldedColumn (x : k) (q : Fin t × Fin m → E) : Fin t → E :=
  fun j => foldedEval x (fun r => q (j, r))

private theorem foldedProduct_column (γ x : k) (p : Fin t → Fin d → E)
    (i j : Fin t) (s : Fin m) :
    (∑ r : Fin (m + d - 1), ι (x ^ r.val) * foldedProduct γ p m (i, r) (j, s)) =
      foldedEval (x * γ ^ j.val) (p i) * ι (x ^ s.val) := by
  classical
  let off (a : Fin d) : Fin (m + d - 1) := ⟨s.val + a.val, by
    have hs := s.isLt
    have ha := a.isLt
    omega⟩
  have hoff : Function.Injective off := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h
    change s.val + a.val = s.val + b.val at hv
    exact Nat.add_left_cancel hv)
  let term (r : Fin (m + d - 1)) := ι (x ^ r.val) * foldedProduct γ p m (i, r) (j, s)
  calc
    ∑ r, term r = ∑ r ∈ (Finset.univ.image off), term r := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hbad : ¬ (s.val ≤ r.val ∧ r.val - s.val < d) := by
        intro h
        apply hr
        refine Finset.mem_image.mpr ⟨⟨r.val - s.val, h.2⟩, Finset.mem_univ _, Fin.ext ?_⟩
        exact Nat.add_sub_of_le h.1
      simp [term, foldedProduct, hbad]
    _ = ∑ a, term (off a) :=
      Finset.sum_image (fun _ _ _ _ h => hoff h)
    _ = _ := by
      rw [foldedEval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : s.val ≤ (off a).val ∧ (off a).val - s.val < d := by
        change s.val ≤ s.val + a.val ∧ s.val + a.val - s.val < d
        simp [a.isLt]
      have hv : (off a).val - s.val = a.val := Nat.add_sub_cancel_left s.val a.val
      have ha : (⟨(off a).val - s.val, hd.2⟩ : Fin d) = a := Fin.ext hv
      simp only [term, foldedProduct, Matrix.of_apply]
      rw [dite_eq_left hd, ha, hv]
      have he : ((γ ^ j.val) ^ a.val) = ((γ ^ a.val) ^ j.val) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      change ι (x ^ (s.val + a.val)) * (p i a * ι ((γ ^ a.val) ^ j.val)) = _
      rw [pow_add, map_mul, mul_pow, map_mul, he]
      calc
        _ = ι (x ^ s.val) * ((ι (x ^ a.val) * ι ((γ ^ a.val) ^ j.val)) * p i a) := by
          rw [← (Algebra.commutes ((γ ^ a.val) ^ j.val) (p i a))]
          simp only [mul_assoc]
        _ = _ := Algebra.commutes (x ^ s.val) _

/-- Evaluating the product agrees with multiplying the evaluations. -/
theorem foldedProduct_eval (γ x : k) (p : Fin t → Fin d → E) (q : Fin t × Fin m → E) :
    foldedColumn x (foldedProduct γ p m *ᵥ q) =
      foldedWindow γ x p *ᵥ foldedColumn x q := by
  funext i
  change (∑ r, ι (x ^ r.val) *
    (∑ js, foldedProduct γ p m (i, r) js * q js)) =
      ∑ j, foldedEval (x * γ ^ j.val) (p i) * (∑ s, ι (x ^ s.val) * q (j, s))
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, foldedProduct_column]

end Counting
