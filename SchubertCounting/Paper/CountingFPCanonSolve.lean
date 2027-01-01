module

public import SchubertCounting.Paper.CountingFPCanonWord
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS

/-!
# Span tests by Gauss–Jordan elimination

The full canonical form asks whether a vector lies in the span of given vectors. On
codes this is the solvability bit of `FPLinearAlgebra.FieldCode.solveS` (`Counting.CanonFP.solvB`):
it is set exactly when the system is solvable (`Counting.CanonFP.solvB_enc`), and a system
whose columns are the vectors is solvable exactly when the right side is in their span
(`Counting.CanonFP.exists_solves_iff_mem_span`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open FPLinearAlgebra LinearProgramming Complexity SkewFP Submodule

variable (F : FieldCode)

/-- The solvability bit of `A x = y` on codes. -/
def solvB (z : List Bool) (m n : ℕ) (sA sY : List Bool) : Bool :=
  (F.solveS z m n sA sY).headD false

variable {F}

/-- **The solvability bit** is set exactly when the system is solvable. -/
theorem solvB_enc {z : List Bool} (A : ℕ → ℕ → F.K z) (y : ℕ → F.K z) (m n : ℕ) :
    solvB F z m n (F.matEnc z A m n) (F.vecEnc z y m) = true ↔ ∃ x, Solves A m n x y := by
  rw [solvB, FieldCode.solveS_enc]
  obtain ⟨r, pc, h⟩ := echInv_gjRun (augMat A y n) m (n + 1)
  rw [rowStart_eq h]
  simp only [List.singleton_append, List.headD_cons, decide_eq_true_eq]
  constructor
  · exact fun h1 => ⟨_, solves_solveVec h h1⟩
  · rintro ⟨x, hx⟩
    by_contra hne
    exact not_solves h (lt_of_le_of_ne firstIdx_le hne) x hx

/-- The solvability bit is polynomial-time. -/
theorem solvB_FP {Z SA SY : List Bool → List Bool} {Mm N : List Bool → ℕ} (hZ : Z ∈ FP)
    (hA : SA ∈ FP) (hY : SY ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N) :
    FPPred fun q => solvB F (Z q) (Mm q) (N q) (SA q) (SY q) = true :=
  FPPred.of_flag (mem_FP_of_eq (take_mem_FP (F.solveS_FP hZ hA hY hM hN) (UnaryFn.const 1))
    fun q => by simp [solvB, FieldCode.solveS])

/-- **Solvability is span membership**: the system whose column `t` is `u t` when `p t` holds
(and zero otherwise) is solvable exactly when `y` is in the span of those `u t`. -/
theorem exists_solves_iff_mem_span {K : Type*} [Field K] {R n : ℕ} (p : ℕ → Prop)
    [DecidablePred p] (u : ℕ → Fin R → K) (y : Fin R → K) :
    (∃ x, Solves (fun a t => if p t then padVec (u t) a else 0) R n x (padVec y)) ↔
      y ∈ span K (u '' {t | t < n ∧ p t}) := by
  set v : Fin n → Fin R → K := fun t => if p t then u t else 0
  have hspan : span K (u '' {t | t < n ∧ p t}) = span K (Set.range v) := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ ⟨t, ⟨ht, hp⟩, rfl⟩
      exact subset_span ⟨⟨t, ht⟩, by simp [v, hp]⟩
    · rintro _ ⟨t, rfl⟩
      by_cases hp : p t
      · exact subset_span ⟨t, ⟨t.2, hp⟩, by simp [v, hp]⟩
      · simp only [v, hp, ↓reduceIte]
        exact zero_mem _
  have key : ∀ (x : ℕ → K) (a : Fin R), ∑ t ∈ Finset.range n,
      (if p t then padVec (u t) a else 0) * x t = (∑ t : Fin n, x t • v t) a := by
    intro x a
    rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, padVec, a.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  rw [hspan, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun t => x t, funext fun a => ?_⟩
    rw [← key]
    simpa [padVec, a.2] using hx a a.2
  · rintro ⟨c, hc⟩
    refine ⟨fun t => if h : t < n then c ⟨t, h⟩ else 0, fun a ha => ?_⟩
    have hk := key (fun t => if h : t < n then c ⟨t, h⟩ else 0) ⟨a, ha⟩
    simp only at hk ⊢
    rw [hk]
    have e : (∑ t : Fin n, (if h : (t : ℕ) < n then c ⟨t, h⟩ else 0) • v t) = ∑ t, c t • v t :=
      Finset.sum_congr rfl fun t _ => by simp [t.2]
    rw [e, hc]
    simp [padVec, ha]

end CanonFP

end Counting
