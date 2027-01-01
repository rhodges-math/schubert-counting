module

public import SchubertCounting.Ellipsoid.DyadicRun
public import SchubertCounting.Ellipsoid.BudgetSteps
public import SchubertCounting.Ellipsoid.EuclidSelect

/-!
# Exact optimization by the dyadic ellipsoid method

The algorithm (`Ellipsoid.dyOpt`) for an integer objective `c` with `|cⱼ| ≤ 2^s`, over a polyhedron
`P` whose vertex bound is at most `H = 2^h`, given by an integer separation oracle at precision
`p = prec d h s`:

1. run `K = runK d h s` dyadic steps for the perturbed objective `c' = lexObj H c` from the ball
   `E(d 4^h I, 0)`, keeping the best centre `x` in `P` (`Ellipsoid.dyRun`);
2. for each coordinate, run the Euclidean algorithm on `(xⱼ, 2^p)` for `2p + 2` steps and keep
   the closest fraction with denominator at most `H` (`Ellipsoid.selRun`).

The output is a vertex of `P` maximizing `c` (`Ellipsoid.dyOpt_spec`). This is Grötschel,
Lovász and Schrijver, *Geometric Algorithms and Combinatorial Optimization*, Theorem 6.4.9, for
bounded full-dimensional polyhedra in dimension `d ≥ 2`, with the exact arithmetic of the
algorithm made explicit.

## Main definitions

* `Ellipsoid.dyOptRun`, `Ellipsoid.dyOpt`.

## Main results

* `Ellipsoid.dyOpt_spec`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- The final state of the dyadic run for the perturbed objective. -/
def dyOptRun (d h s : ℕ) (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) :
    DyState d :=
  dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) (runK d h s)

/-- The output: for each coordinate, the numerator and the denominator of the selected
convergent of the kept centre. -/
def dyOpt (d h s : ℕ) (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) :
    Fin d → ℤ × ℤ := fun j =>
  ((selRun ((dyOptRun d h s c orc).best j) (2 ^ prec d h s) ((2 ^ h : ℕ) : ℤ)
      (2 * prec d h s + 2)).bp,
    (selRun ((dyOptRun d h s c orc).best j) (2 ^ prec d h s) ((2 ^ h : ℕ) : ℤ)
      (2 * prec d h s + 2)).bq)

/-- The perturbed objective is never zero. -/
theorem lexObj_ne_zero (hd : 1 ≤ d) {H : ℕ} (hH : 1 ≤ H) (c : Fin d → ℤ) : lexObj H c ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨0, hd⟩
  simp only [lexObj, Pi.zero_apply, pow_zero] at h
  set T : ℤ := 2 * (H : ℤ) ^ 2 + 1
  have hH' : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hT : 3 ≤ T := by simp only [T]; nlinarith
  have hT3 : 3 ≤ T ^ d := hT.trans (le_self_pow₀ (by omega) (by omega))
  rcases lt_trichotomy (c ⟨0, hd⟩) 0 with hc | hc | hc
  · nlinarith
  · rw [hc] at h; simp at h
  · nlinarith

/-- **Correctness of the dyadic ellipsoid method.** For a bounded rational polyhedron
`P = {x | C x ≤ b}` with nonempty interior in dimension `d ≥ 2` whose vertex bound
`(d m U²)^d` is at most `2^h`, an integer objective with `|cⱼ| ≤ 2^s`, and an integer oracle
meeting its specification at precision `prec d h s`, the output is a vertex of `P` maximizing
`c`: its coordinates are the fractions `numⱼ/denⱼ`. -/
theorem dyOpt_spec (hd : 2 ≤ d) {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U)
    (hbdd : ∃ R : ℝ, ∀ x ∈ polyhedron C b, ∀ j, |x j| ≤ R)
    (hint : (interior (polyhedron C b)).Nonempty) {h s : ℕ} (hH : vertexBound d m U ≤ 2 ^ h)
    {c : Fin d → ℤ} (hc : ∀ j, |c j| ≤ 2 ^ s) {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)}
    (horc : OrcSpec (polyhedron C b) (prec d h s) orc) :
    ∃ v ∈ (polyhedron C b).extremePoints ℝ, (∀ x ∈ polyhedron C b, cvec c ⬝ᵥ x ≤ cvec c ⬝ᵥ v) ∧
      ∀ j, v j = ((((dyOpt d h s c orc j).1 : ℚ) / (dyOpt d h s c orc j).2 : ℚ) : ℝ) := by
  set P := polyhedron C b
  set K := runK d h s with hKdef
  set p := prec d h s with hpdef
  set c' := lexObj (2 ^ h) c with hcdef
  set lam₀ : ℝ := (d : ℝ) * (2 ^ h) ^ 2
  set run := dyRun c' orc (dyInit d p h) with hrundef
  have hD := two_le_cast hd
  have hR0 : (0 : ℝ) < 2 ^ h := by positivity
  have hR : ∀ x ∈ P, ∀ j, |x j| ≤ (2 : ℝ) ^ h := fun x hx j => by
    refine (abs_le_of_mem hC hb hbdd hx j).trans ?_
    exact_mod_cast hH
  obtain ⟨v, hv, hopt, hrun, hrec⟩ := exact_optimum hd hC hb hR0 hR hint hH c
  refine ⟨v, hv, hopt, ?_⟩
  have hlam₀ : 0 < lam₀ := by positivity
  have hμ : 1 ≤ parMu d := by unfold parMu; linarith [parX_pos hd]
  have hε0 : 0 ≤ parEps d K lam₀ := by
    have := lamRatio_pos hd; unfold parEps; positivity
  have hδ0 : 0 ≤ parDelta d := by unfold parDelta; linarith [parX_pos hd]
  have hround := par_round hd K hlam₀
  have hsteps := dyRun_runStep hd (lexObj_ne_zero (by omega) (Nat.one_le_two_pow (n := h)) c)
    horc hε0 hδ0 hround
    (budget_eps hd h s) (budget_delta hd h s)
  have hA₀ : dyA p (run 0).mat = ((d : ℝ) * (2 ^ h) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    dyA_init p h
  have ha₀ : dyV p (run 0).ctr = 0 := dyV_zero p
  obtain ⟨k, hk, hkP, hkval⟩ := hrun hμ hε0 hδ0 hround (fun i => dyA p (run i).mat)
    (fun i => dyV p (run i).ctr) hA₀ ha₀ hsteps (budget_steps hd h s c hc)
  -- the kept centre
  obtain ⟨hfound, hbest⟩ := dyRun_best horc (dyInit d p h) rfl K
  have hf : (run K).found = true := hfound.mpr ⟨k, hk, hkP⟩
  obtain ⟨⟨i, -, hbi, hiP⟩, hmax⟩ := hbest hf
  set x := (run K).best with hxdef
  have hxP : dyV p x ∈ P := by rw [hbi]; exact hiP
  have hxval : cvec c' ⬝ᵥ v - roundAcc (2 ^ h) ≤ cvec c' ⬝ᵥ dyV p x := by
    refine hkval.trans ?_
    rw [cvec_dotProduct_dyV, cvec_dotProduct_dyV]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hmax k hk hkP
  obtain ⟨q, hvq, hq⟩ := hrec (dyV p x) hxP hxval
  obtain ⟨q', hq'H, hvq'⟩ := isSmall_coord ((isSmall_of_extreme hC hb hv).mono hH)
  intro j
  have hqq : q j = q' j := by
    have : ((q j : ℚ) : ℝ) = ((q' j : ℚ) : ℝ) := by rw [← hvq j, ← hvq' j]
    exact_mod_cast this
  have hxj : dyV p x j = ((x j : ℤ) : ℝ) / (((2 : ℤ) ^ p : ℤ) : ℝ) := by
    simp only [dyV]; push_cast; rfl
  obtain ⟨hconv, huniq⟩ := hq j
  rw [hxj] at hconv huniq
  have hsel := selRun_eq (x j) (2 ^ p) (by positivity) (H := 2 ^ h) (Nat.one_le_two_pow)
    (p := p) le_rfl (q := q j) (by rw [hqq]; exact hq'H j) hconv huniq
  rw [hxdef, hrundef, hcdef, hpdef, hKdef] at hsel
  rw [hvq j, ← hsel]
  simp only [dyOpt, dyOptRun]

end Ellipsoid
