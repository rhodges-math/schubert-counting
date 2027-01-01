module

public import SchubertCounting.Ellipsoid.Dyadic

/-!
# The dyadic run

The sliding-objective ellipsoid method on dyadic states, with an abstract integer separation
oracle `orc`. At a centre `â` the oracle answers a flag (`â/2^p ∈ P`) and, when the flag is
false, an integer vector `g ≠ 0` with `g·y ≤ g·(â/2^p)` on `P` (`Ellipsoid.OrcSpec`, strong
separation as in Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, (2.1.4)). The cut direction is `−c` at centres in `P` and `g` elsewhere
(`Ellipsoid.dyDir`); the run also keeps the best centre in `P` met so far (`Ellipsoid.dyNext`).

* Every step of the run is a rounded step (`Ellipsoid.RunStep`) of the real run of `A = Â/4^p`,
  `a = â/2^p` (`Ellipsoid.dyRun_runStep`), when `4^{−p} ≤ ε` and `d 4^{−p} ≤ δ² λ_{K+1}`.
* After `k` steps the kept centre is a centre in `P` with the largest value of `c` among the
  first `k` centres, if there is one (`Ellipsoid.dyRun_best`).

## Main definitions

* `Ellipsoid.DyState`, `Ellipsoid.dyNext`, `Ellipsoid.dyInit`, `Ellipsoid.dyRun`.
* `Ellipsoid.OrcSpec`: the specification of the integer oracle.

## Main results

* `Ellipsoid.dyRun_runStep`, `Ellipsoid.dyRun_best`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- A state of the dyadic run: the matrix `Â`, the centre `â`, the best centre in `P` met so far,
and whether one was met. -/
structure DyState (d : ℕ) where
  /-- The matrix `Â` of `A = Â/4^p`. -/
  mat : Matrix (Fin d) (Fin d) ℤ
  /-- The centre `â` of `a = â/2^p`. -/
  ctr : Fin d → ℤ
  /-- The best centre in `P` met so far. -/
  best : Fin d → ℤ
  /-- Whether a centre in `P` was met. -/
  found : Bool

/-- The specification of an integer separation oracle for `P` at precision `p`: the flag says
whether `x/2^p ∈ P`, and when it is false the vector is a nonzero integer `g` with
`g·y ≤ g·(x/2^p)` for all `y ∈ P`. -/
def OrcSpec (P : Set (Fin d → ℝ)) (p : ℕ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) : Prop :=
  ∀ x, ((orc x).1 = true ↔ dyV p x ∈ P) ∧ ((orc x).1 = false → (orc x).2 ≠ 0 ∧
    ∀ y ∈ P, cvec (orc x).2 ⬝ᵥ y ≤ cvec (orc x).2 ⬝ᵥ dyV p x)

/-- The cut direction at the centre `x`: `−c` if the oracle accepts `x`, its vector otherwise. -/
def dyDir (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) (x : Fin d → ℤ) :
    Fin d → ℤ :=
  if (orc x).1 then -c else (orc x).2

/-- One step of the dyadic run for the objective `c`. -/
def dyNext (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) (s : DyState d) :
    DyState d where
  mat := dyMat s.mat (dyDir c orc s.ctr)
  ctr := dyCtr s.mat s.ctr (dyDir c orc s.ctr)
  best := if (orc s.ctr).1 = true ∧ (s.found = false ∨ c ⬝ᵥ s.best < c ⬝ᵥ s.ctr) then s.ctr
    else s.best
  found := s.found || (orc s.ctr).1

/-- The initial state: `A₀ = d 4^r I` (the ball of radius `√d 2^r`), centre `0`. -/
def dyInit (d p r : ℕ) : DyState d :=
  ⟨((d : ℤ) * 4 ^ (p + r)) • (1 : Matrix (Fin d) (Fin d) ℤ), 0, 0, false⟩

/-- The state after `k` steps. -/
def dyRun (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) (s : DyState d) (k : ℕ) :
    DyState d :=
  (dyNext c orc)^[k] s

/-- The run after `k + 1` steps is one step after the run after `k` steps. -/
theorem dyRun_succ (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) (s : DyState d)
    (k : ℕ) : dyRun c orc s (k + 1) = dyNext c orc (dyRun c orc s k) :=
  Function.iterate_succ_apply' _ _ _

/-- The initial matrix is `d 4^r` times the identity. -/
theorem dyA_init (p r : ℕ) :
    dyA p (dyInit d p r).mat = ((d : ℝ) * (2 ^ r) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h4 : ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  ext i j
  simp only [dyA, dyInit, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The zero centre. -/
theorem dyV_zero (p : ℕ) : dyV p (0 : Fin d → ℤ) = 0 := by
  ext i; simp [dyV]

/-- Integer matrices with the same dyadic matrix are equal. -/
theorem eq_of_dyA_eq {p : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ} (h : dyA p M = dyA p N) :
    M = N := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [dyA] at this
  have h4 : (4 : ℝ) ^ p ≠ 0 := by positivity
  rw [div_left_inj₀ h4] at this
  exact_mod_cast this

/-- The cut direction at an accepted centre is `−c`. -/
theorem dyDir_of_true {c : Fin d → ℤ} {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : (orc x).1 = true) : dyDir c orc x = -c := by simp [dyDir, h]

/-- The cut direction at a rejected centre is the oracle vector. -/
theorem dyDir_of_false {c : Fin d → ℤ} {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : (orc x).1 = false) : dyDir c orc x = (orc x).2 := by simp [dyDir, h]

/-- Transposition commutes with the dyadic matrix. -/
theorem dyA_transpose (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) : (dyA p M)ᵀ = dyA p Mᵀ := by
  ext i j; rfl

/-- The values of `c` at dyadic points are the integer values over `2^p`. -/
theorem cvec_dotProduct_dyV (c x : Fin d → ℤ) (p : ℕ) :
    cvec c ⬝ᵥ dyV p x = ((c ⬝ᵥ x : ℤ) : ℝ) / 2 ^ p := by
  simp only [dotProduct, cvec, dyV]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Every step of the dyadic run is a rounded step.** -/
theorem dyRun_runStep (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} {c : Fin d → ℤ} (hc : c ≠ 0)
    {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {p r K : ℕ} (horc : OrcSpec P p orc)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hround : (1 + δ) ^ 2 ≤
      parMu d - d * ε / (lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ r) ^ 2))))
    (hε : 1 / 4 ^ p ≤ ε)
    (hδ : (d : ℝ) / 4 ^ p ≤ δ ^ 2 * (lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ r) ^ 2)))) :
    ∀ k < K, RunStep P (cvec c) (parMu d) ε δ (lamRatio d ^ k * ((d : ℝ) * (2 ^ r) ^ 2))
      (dyA p (dyRun c orc (dyInit d p r) k).mat) (dyV p (dyRun c orc (dyInit d p r) k).ctr)
      (dyA p (dyRun c orc (dyInit d p r) (k + 1)).mat)
      (dyV p (dyRun c orc (dyInit d p r) (k + 1)).ctr) := by
  set lam₀ : ℝ := (d : ℝ) * (2 ^ r) ^ 2
  set run := dyRun c orc (dyInit d p r)
  have hD := two_le_cast hd
  have hr := lamRatio_pos hd
  have hr1 := lamRatio_le_one (d := d)
  have hlam₀ : 0 < lam₀ := by positivity
  have hμ : 1 ≤ parMu d := by unfold parMu; linarith [parX_pos hd]
  have h0 : dyA p (run 0).mat = lam₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := dyA_init p r
  have hA₀s : (dyA p (run 0).mat)ᵀ = dyA p (run 0).mat := by
    rw [h0, transpose_smul, transpose_one]
  have hA₀ : ∀ u, lam₀ * (u ⬝ᵥ u) ≤ form (dyA p (run 0).mat) u := fun u => by
    rw [h0, form, bil_smul_mat, bil_one]
  suffices h : ∀ k ≤ K, ∀ i < k, RunStep P (cvec c) (parMu d) ε δ (lamRatio d ^ i * lam₀)
      (dyA p (run i).mat) (dyV p (run i).ctr) (dyA p (run (i + 1)).mat)
      (dyV p (run (i + 1)).ctr) from fun k hk => h K le_rfl k hk
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih' i hi
    have hpowK : lamRatio d ^ K ≤ lamRatio d ^ i := pow_le_pow_of_le_one hr.le hr1 (by omega)
    have hround' : (1 + δ) ^ 2 ≤ parMu d - d * ε / (lamRatio d * (lamRatio d ^ i * lam₀)) := by
      refine hround.trans (sub_le_sub_left ?_ _)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowK hlam₀.le) hr.le
    obtain ⟨hs, hl, -⟩ := run_inv hd hlam₀ hμ hε0 hδ0 hround' (fun j => dyA p (run j).mat)
      (fun j => dyV p (run j).ctr) hA₀s hA₀ ih' i le_rfl
    have hM : (run i).matᵀ = (run i).mat := by
      apply eq_of_dyA_eq (p := p); rw [← dyA_transpose]; exact hs
    have hg0 : dyDir c orc (run i).ctr ≠ 0 := by
      cases hf : (orc (run i).ctr).1
      · rw [dyDir_of_false hf]; exact ((horc _).2 hf).1
      · rw [dyDir_of_true hf]; exact neg_ne_zero.mpr hc
    have hS : 0 < dyDir c orc (run i).ctr ⬝ᵥ (run i).mat *ᵥ dyDir c orc (run i).ctr := by
      have hli : 0 < lamRatio d ^ i * lam₀ := by positivity
      have h1 := form_pos_of_ge hli hl (cvec_ne_zero hg0)
      rw [form_dyA] at h1
      have h4 : (0 : ℝ) < 4 ^ p := by positivity
      have := (div_pos_iff_of_pos_right h4).mp h1
      exact_mod_cast this
    have hnext : run (i + 1) = dyNext c orc (run i) := dyRun_succ _ _ _ _
    rw [hnext]
    refine dyadic_runStep hd hM hS hg0 (fun hx => ?_) (fun hx => ?_) hε ?_
    · exact dyDir_of_true (((horc _).1).mpr hx)
    · have hf : (orc (run i).ctr).1 = false := by
        by_contra h
        exact hx (((horc _).1).mp (by simpa using h))
      rw [dyDir_of_false hf]
      exact ((horc _).2 hf).2
    · refine hδ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowK hlam₀.le) hr.le

/-- **The kept centre.** After `k` steps, `found` says whether one of the first `k` centres is
in `P`, and then the kept centre is one of them with the largest value of `c`. -/
theorem dyRun_best {P : Set (Fin d → ℝ)} {c : Fin d → ℤ}
    {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {p : ℕ} (horc : OrcSpec P p orc) (s : DyState d)
    (hs : s.found = false) (k : ℕ) :
    ((dyRun c orc s k).found = true ↔ ∃ i < k, dyV p (dyRun c orc s i).ctr ∈ P) ∧
      ((dyRun c orc s k).found = true → (∃ i < k, (dyRun c orc s k).best =
        (dyRun c orc s i).ctr ∧ dyV p (dyRun c orc s i).ctr ∈ P) ∧
        ∀ i < k, dyV p (dyRun c orc s i).ctr ∈ P →
          c ⬝ᵥ (dyRun c orc s i).ctr ≤ c ⬝ᵥ (dyRun c orc s k).best) := by
  induction k with
  | zero =>
    simp only [dyRun, Function.iterate_zero, id_eq, hs, Bool.false_eq_true, false_iff,
      not_exists, not_and, IsEmpty.forall_iff, and_true]
    intro i hi; omega
  | succ k ih =>
    obtain ⟨ihf, ihb⟩ := ih
    set t := dyRun c orc s k
    have hnext : dyRun c orc s (k + 1) = dyNext c orc t := dyRun_succ _ _ _ _
    have hmem : (orc t.ctr).1 = true ↔ dyV p t.ctr ∈ P := (horc t.ctr).1
    rw [hnext]
    simp only [dyNext]
    refine ⟨?_, fun hf => ?_⟩
    · rw [Bool.or_eq_true, ihf, hmem]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨k, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr h
    rw [Bool.or_eq_true] at hf
    split_ifs with hc
    · refine ⟨⟨k, by omega, rfl, hmem.mp hc.1⟩, fun i hi hiP => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have hfound : t.found = true := ihf.mpr ⟨i, hi, hiP⟩
        rcases hc.2 with h | h
        · rw [hfound] at h; exact absurd h (by simp)
        · exact ((ihb hfound).2 i hi hiP).trans h.le
      · exact le_rfl
    · push Not at hc
      by_cases hT : t.found = true
      · obtain ⟨⟨j, hj, hbj, hjP⟩, hmax⟩ := ihb hT
        refine ⟨⟨j, by omega, hbj, hjP⟩, fun i hi hiP => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hmax i hi hiP
        · have := hc (hmem.mpr hiP)
          exact not_lt.mp (fun h => by simp [hT] at this; exact absurd h (not_lt.mpr this))
      · have hT' : t.found = false := by simpa using hT
        rcases hf with hf | hf
        · exact absurd hf hT
        · exact absurd (hc hf) (by simp [hT'])

end Ellipsoid
