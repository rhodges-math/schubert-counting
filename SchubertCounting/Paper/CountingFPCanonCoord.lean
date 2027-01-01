module

public import SchubertCounting.Paper.CountingFPCanonSpan
public import SchubertCounting.Paper.CountingFPCanonSolve

/-!
# Coordinates in the canonical basis

In the full canonical representation of a series the start row and the rows of the
transition matrices are coordinates of derivatives in the basis of derivatives at the canonical
words. They are computed as the solution of the linear system whose columns are the vectors of the
canonical words and whose right side is the vector of the word (`Counting.CanonFP.coordW`); since
vectors have the linear relations of derivatives, the solution gives the coordinates
(`Counting.CanonFP.coordW_spec`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming SkewFP Matrix Submodule

variable {K : Type} [Field K] [DecidableEq K]

/-- If `A x = y` is solvable, the solution read off the echelon form solves it. -/
theorem solves_solveVec_of_exists {A : ℕ → ℕ → K} {y : ℕ → K} {m n : ℕ}
    (h : ∃ x, Solves A m n x y) : Solves A m n (solveVec (gjRun m (n + 1) (augMat A y n)) n
      (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1))) y := by
  obtain ⟨r, pc, he⟩ := echInv_gjRun (augMat A y n) m (n + 1)
  rw [rowStart_eq he]
  refine solves_solveVec he ?_
  by_contra hne
  obtain ⟨x, hx⟩ := h
  exact not_solves he (lt_of_le_of_ne firstIdx_le hne) x hx

variable {g R : ℕ} (P : LinRep K (Fin g × Bool) (Fin R)) {n : ℕ} (p : Fin n → List (Fin g × Bool))

/-- The words `p` indexed by numbers, extended by the empty word. -/
def pN (t : ℕ) : List (Fin g × Bool) := if h : t < n then p ⟨t, h⟩ else []

/-- The matrix whose column `t` is the vector of `p t`. -/
def basisMat (a t : ℕ) : K := if t < n then padVec (vecW P (pN p t)) a else 0

/-- **The coordinates of the word `w`**: the solution of the system with the vectors of the
words `p` as columns and the vector of `w` as right side. -/
def coordW (w : List (Fin g × Bool)) : ℕ → K :=
  solveVec (gjRun R (n + 1) (augMat (basisMat P p) (padVec (vecW P w)) n)) n
    (rowStart (gjRun R (n + 1) (augMat (basisMat P p) (padVec (vecW P w)) n)) R (n + 1))

/-- **Coordinates of derivatives**: if the derivatives at the words `p` span all derivatives,
the derivative at `w` is the combination of the derivatives at `p` with coefficients
`coordW`. -/
theorem coordW_spec
    (hspan : ∀ w, (fun s => P.eval (w ++ s)) ∈ span K (Set.range fun i s => P.eval (p i ++ s)))
    (w s : List (Fin g × Bool)) :
    P.eval (w ++ s) = ∑ i : Fin n, coordW P p w i * P.eval (p i ++ s) := by
  set u : ℕ → Fin R → K := fun t => vecW P (pN p t)
  have himg : u '' {t | t < n ∧ t < n} = vecW P '' Set.range p := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, and_self, Set.mem_range, u]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨p ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, by simp [pN, ht]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, by simp [pN]⟩
  have hex : ∃ x, Solves (basisMat P p) R n x (padVec (vecW P w)) := by
    have := (exists_solves_iff_mem_span (fun t => t < n) u (vecW P w)).2 (by
      rw [himg, vecW_mem_span_iff, ← Set.range_comp]
      exact hspan w)
    exact this
  have hsol : Solves (basisMat P p) R n (coordW P p w) (padVec (vecW P w)) :=
    solves_solveVec_of_exists hex
  set c := coordW P p w
  have hsum : ∑ i : Fin n, c i • vecW P (p i) = vecW P w := by
    funext a
    have := hsol a a.2
    have e : padVec (vecW P w) a = vecW P w a := by simp [padVec, a.2]
    rw [Finset.sum_apply, ← e, ← this, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [basisMat, pN, padVec, i.2, mul_comm]
  have hker : ∑ i : Fin n, c i • (P.start ᵥ* P.mat (p i)) - P.start ᵥ* P.mat w ∈
      LinearMap.ker (derivMap P.trans P.term) := by
    rw [← ker_kMap P, LinearMap.mem_ker, map_sub, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.2 hsum
  rw [LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero] at hker
  have := congrFun hker s
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [show P.eval (w ++ s) = _ from congrFun (deriv_eq_derivMap P w) s, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show P.eval (p i ++ s) = _ from congrFun (deriv_eq_derivMap P (p i)) s]

end CanonFP

end Counting
