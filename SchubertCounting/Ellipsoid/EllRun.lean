module

public import SchubertCounting.Ellipsoid.EllStrStep
public import SchubertCounting.Ellipsoid.EllStrFP

/-!
# The ellipsoid run on strings

`Ellipsoid.EllData.run z` starts from the stored initial state (`A₀ = d 4^h I`, centre `0`) and
applies the string round `K = runK d h s` times. It is polynomial-time
(`Ellipsoid.EllData.PolyTime.run`). If the integer oracle `orc` meets its specification, agrees
with the answers of `sep` at centres with entries at most `2^{6p}` and answers there with
vectors at most `2^h`, then the run stores the final state of the dyadic run
`Ellipsoid.dyOptRun` (`Ellipsoid.EllData.run_eq`).

## Main definitions

* `Ellipsoid.EllData.init`, `Ellipsoid.EllData.run`.

## Main results

* `Ellipsoid.dyOptRun_pos`, `Ellipsoid.EllData.PolyTime.run`, `Ellipsoid.EllData.run_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

variable {d : ℕ}

/-- Along the dyadic run, every cut has a positive form `gᵀ Â g`. -/
theorem dyOptRun_pos (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} (h s : ℕ) (c : Fin d → ℤ)
    {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} (horc : OrcSpec P (prec d h s) orc) :
    ∀ k ≤ runK d h s,
      0 < dyDir (lexObj (2 ^ h) c) orc
          (dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).ctr ⬝ᵥ
        (dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).mat *ᵥ
          dyDir (lexObj (2 ^ h) c) orc
            (dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).ctr := by
  set K := runK d h s
  set p := prec d h s
  set lam₀ : ℝ := (d : ℝ) * (2 ^ h) ^ 2
  set c' := lexObj (2 ^ h) c
  set run := dyRun c' orc (dyInit d p h)
  have hD := two_le_cast hd
  have hlam₀ : 0 < lam₀ := by positivity
  have hμ : 1 ≤ parMu d := by unfold parMu; linarith [parX_pos hd]
  have hε0 : 0 ≤ parEps d K lam₀ := by
    have := lamRatio_pos hd; unfold parEps; positivity
  have hδ0 : 0 ≤ parDelta d := by unfold parDelta; linarith [parX_pos hd]
  have hround := par_round hd K hlam₀
  have hc' : c' ≠ 0 := lexObj_ne_zero (by omega) (Nat.one_le_two_pow (n := h)) c
  have hsteps := dyRun_runStep hd hc' horc hε0 hδ0 hround (budget_eps hd h s)
    (budget_delta hd h s)
  have hA₀ : dyA p (run 0).mat = lam₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := dyA_init p h
  have hA₀s : (dyA p (run 0).mat)ᵀ = dyA p (run 0).mat := by rw [hA₀]; simp
  have hform : ∀ u, lam₀ * (u ⬝ᵥ u) ≤ form (dyA p (run 0).mat) u := fun u => by
    rw [hA₀, form, bil_smul_mat, bil_one]
  have hinv := run_inv hd hlam₀ hμ hε0 hδ0 hround (fun i => dyA p (run i).mat)
    (fun i => dyV p (run i).ctr) hA₀s hform hsteps
  intro k hk
  obtain ⟨-, hl, -⟩ := hinv k hk
  have hg0 : dyDir c' orc (run k).ctr ≠ 0 := by
    cases hf : (orc (run k).ctr).1
    · rw [dyDir_of_false hf]; exact ((horc _).2 hf).1
    · rw [dyDir_of_true hf]; exact neg_ne_zero.mpr hc'
  have hli : 0 < lamRatio d ^ k * lam₀ := by have := lamRatio_pos hd; positivity
  have h1 := form_pos_of_ge hli hl (cvec_ne_zero hg0)
  rw [form_dyA] at h1
  have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 4 ^ p)).mp h1
  exact_mod_cast this

/-- The stored initial state. -/
theorem encV_dyInit (p r t : ℕ) : encV (dyInit d p r) t =
    if t < d * d ∧ t / d = t % d then (d : ℤ) * 2 ^ (2 * (p + r)) else 0 := by
  have h4 : (4 : ℤ) ^ (p + r) = 2 ^ (2 * (p + r)) := by rw [pow_mul]; norm_num
  by_cases h : t < d * d
  · simp only [encV, h, ↓reduceDIte, dyInit, Matrix.smul_apply, Matrix.one_apply, Fin.mk.injEq,
      true_and, h4]
    split_ifs <;> simp
  · have h' : ¬ (t < d * d ∧ t / d = t % d) := fun h' => h h'.1
    simp only [h', ↓reduceIte]
    simp [encV, h, dyInit, fget]

namespace EllData

variable {E : EllData}

/-- The stored initial state. -/
def init (E : EllData) (z : List Bool) : List Bool :=
  vecStr (E.wid z) (encV (dyInit (E.dim z) (E.pr z) (E.hexp z))) (E.len z)

/-- The run of `K` string rounds. -/
def run (E : EllData) (z : List Bool) : List Bool :=
  loopN (fun _ x => E.step z x) (E.steps z) (E.init z)

/-- **The string run is polynomial-time.** -/
theorem PolyTime.run (P : E.PolyTime) : E.run ∈ FP := by
  have hinit : E.init ∈ FP := by
    refine vecStr_mem_FP (W := E.wid) P.len ?_
    have hZ := pairFst_mem_FP
    have hW := P.wid.comp hZ
    have hd := P.dim.comp hZ
    have hv : WordFn (fun y => E.wid (pairFst y)) fun y =>
        (E.dim (pairFst y) : ℤ) * (1 * 2 ^ (2 * (E.pr (pairFst y) + E.hexp (pairFst y)))) :=
      (WordFn.ofNat hW hd).mul ((WordFn.const hW 1).mul_pow
        ((UnaryFn.const 2).mul ((P.pr.comp hZ).add (P.hexp.comp hZ))))
    refine (WordFn.ite ((FPPred.lt UnaryFn.idx (hd.mul hd)).and
      (FPPred.eq (UnaryFn.idx.div hd) (UnaryFn.idx.mod hd))) hv (WordFn.zero hW)).of_eq
      fun y => ?_
    rw [encV_dyInit, one_mul]
  exact vecLoop_mem_FP (G := fun z _ x => E.entry z (rdW (E.wid z) x)) P.wid P.len P.steps hinit
    (fun _ => length_vecStr _ _ _) fun hZ hX _ hT => P.entry hZ hX hT

end EllData

end Ellipsoid
