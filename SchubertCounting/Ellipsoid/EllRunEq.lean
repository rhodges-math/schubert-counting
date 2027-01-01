module

public import SchubertCounting.Ellipsoid.EllRun

/-!
# What the string run computes

If the integer oracle `orc` meets its specification, agrees with the answers of `sep` at centres
with entries at most `2^{6p}`, and there answers with vectors at most `2^h`, then the string run
stores the final state of the dyadic run (`Ellipsoid.EllData.run_eq`).

## Main results

* `Ellipsoid.EllData.run_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

namespace EllData

variable {E : EllData}

/-- Each entry of the perturbed objective is at most `2^l`. -/
theorem abs_lexObj_le {d : ℕ} (h s : ℕ) (c : Fin d → ℤ) (hc : ∀ j, |c j| ≤ 2 ^ s) (j : Fin d) :
    |lexObj (2 ^ h) c j| ≤ 2 ^ lexBits d h s := by
  have h1 := sum_abs_lexObj_le h s c hc
  have h2 : |(lexObj (2 ^ h) c j : ℝ)| ≤ ∑ i, |(lexObj (2 ^ h) c i : ℝ)| :=
    Finset.single_le_sum (f := fun i => |(lexObj (2 ^ h) c i : ℝ)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  have : (|lexObj (2 ^ h) c j| : ℝ) ≤ 2 ^ lexBits d h s := by linarith
  exact_mod_cast this

/-- **The string run stores the final dyadic state.** -/
theorem run_eq {z : List Bool} (hd : 2 ≤ E.dim z) {P : Set (Fin (E.dim z) → ℝ)}
    {orc : (Fin (E.dim z) → ℤ) → Bool × (Fin (E.dim z) → ℤ)} (horc : OrcSpec P (E.pr z) orc)
    (hagree : ∀ y : Fin (E.dim z) → ℤ, (∀ j, |y j| ≤ 2 ^ E.sz z) → orc y = E.orcI z y)
    (hbd : ∀ y : Fin (E.dim z) → ℤ, (∀ j, |y j| ≤ 2 ^ E.sz z) → (orc y).1 = false →
      ∀ j, |(orc y).2 j| ≤ 2 ^ E.hexp z)
    (hc : ∀ j, |E.cI z j| ≤ 2 ^ E.sexp z) :
    E.run z = vecStr (E.wid z)
      (encV (dyOptRun (E.dim z) (E.hexp z) (E.sexp z) (E.cI z) orc)) (E.len z) := by
  have hlp : lexBits (E.dim z) (E.hexp z) (E.sexp z) ≤ E.pr z := lexBits_le_prec (by omega) _ _
  have hhl : E.hexp z ≤ lexBits (E.dim z) (E.hexp z) (E.sexp z) := h_le_lexBits (by omega) _ _
  have hdp : E.dim z ≤ E.pr z := by unfold EllData.pr prec; omega
  have hdq : (E.dim z : ℤ) + 1 ≤ 2 ^ E.pr z := by
    have h1 : E.dim z < 2 ^ E.dim z := Nat.lt_two_pow_self
    have h2 : 2 ^ E.dim z ≤ 2 ^ E.pr z := Nat.pow_le_pow_right (by norm_num) hdp
    exact_mod_cast (show E.dim z + 1 ≤ 2 ^ E.pr z by omega)
  have hsz : E.sz z = 6 * E.pr z := rfl
  have hW : 2 * E.sz z + 9 * E.pr z + 6 ≤ E.wid z := by unfold EllData.wid; omega
  unfold run init
  rw [dyOptRun, dyRun, ← loopN_const]
  refine loopN_semiconj (fun s => vecStr (E.wid z) (encV s) (E.len z)) (fun _ x => E.step z x)
    (fun _ => dyNext (lexObj (2 ^ E.hexp z) (E.cI z)) orc) _ _ fun i hi => ?_
  have e : loopN (fun _ => dyNext (lexObj (2 ^ E.hexp z) (E.cI z)) orc) i
      (dyInit (E.dim z) (E.pr z) (E.hexp z)) =
      dyRun (lexObj (2 ^ E.hexp z) (E.cI z)) orc (dyInit (E.dim z) (E.pr z) (E.hexp z)) i :=
    loopN_const _ _ _
  rw [e]
  obtain ⟨hM, hx, hb⟩ := dyOptRun_size hd (E.hexp z) (E.sexp z) (E.cI z) horc i hi.le
  have hS := dyOptRun_pos hd (E.hexp z) (E.sexp z) (E.cI z) horc i hi.le
  set st := dyRun (lexObj (2 ^ E.hexp z) (E.cI z)) orc (dyInit (E.dim z) (E.pr z) (E.hexp z)) i
  have hfit : ∀ t < E.len z, Fits (E.wid z) (encV st t) := fun t _ => by
    refine fits_of_pw (m := E.sz z) ?_ (by omega)
    unfold encV
    split_ifs
    · exact hM _ _
    · unfold fget; split_ifs
      · exact hx _
      · simp
    · unfold fget; split_ifs
      · exact hb _
      · simp
    · simp only [abs_one]; exact one_le_pow₀ (by norm_num)
    · simp
  rw [step_encV z st hfit]
  congr 2
  have hw1 : wNext (E.wid z) (E.bits z) (E.lexObjZ z) (E.orcI z) st =
      wNext (E.wid z) (E.bits z) (E.lexObjZ z) orc st := by
    unfold wNext dyDir
    rw [hagree st.ctr hx]
  rw [hw1]
  have hcl := abs_lexObj_le (E.hexp z) (E.sexp z) (E.cI z) hc
  refine wNext_eq hd (q := E.pr z) (L := lexBits (E.dim z) (E.hexp z) (E.sexp z)) (by omega)
    hdq hlp hW rfl hM hx hb hcl (fun j => ?_) hS
  unfold dyDir
  split_ifs with hf
  · rw [Pi.neg_apply, abs_neg]; exact hcl j
  · exact pw_mono (hbd st.ctr hx (by simpa using hf) j) hhl

end EllData

end Ellipsoid
