module

public import SchubertCounting.Ellipsoid.EllStrSem

/-!
# The string round on stored states

On the stored vector of a state, the round computes the stored vector of the word step
(`Ellipsoid.EllData.entry_encV`); so the string round maps the stored state to the stored next
state as soon as the entries fit their words (`Ellipsoid.EllData.step_encV`).

## Main definitions

* `Ellipsoid.EllData.step`: the string round.

## Main results

* `Ellipsoid.EllData.entry_encV`, `Ellipsoid.EllData.step_encV`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

namespace EllData

variable {E : EllData}

/-- **The round on a stored state** computes the stored word step. -/
theorem entry_encV (z : List Bool) (s : DyState (E.dim z)) :
    ∀ t < E.len z, E.entry z (encV s) t =
      encV (wNext (E.wid z) (E.bits z) (E.lexObjZ z) (E.orcI z) s) t := by
  intro t ht
  by_cases h : t < E.dim z * E.dim z
  · have h1 := div_lt_of_lt_mul_self h
    have h2 := mod_lt_of_lt_mul_self h
    have hv : encV s t = s.mat ⟨t / E.dim z, h1⟩ ⟨t % E.dim z, h2⟩ := by
      simp only [encV, h, ↓reduceDIte]
    have hm1 := mg_encV z s ⟨t / E.dim z, h1⟩
    have hm2 := mg_encV z s ⟨t % E.dim z, h2⟩
    simp only [EllData.entry, h, ↓reduceIte]
    rw [hv, hm1, hm2, sq_encV]
    simp only [encV, h, ↓reduceDIte, wNext, wMat]
  · by_cases h' : t < E.dim z * E.dim z + E.dim z
    · have hi : t - E.dim z * E.dim z < E.dim z := by omega
      have hv : encV s t = s.ctr ⟨t - E.dim z * E.dim z, hi⟩ := by
        simp only [encV, h, h', ↓reduceDIte, ↓reduceIte, fget_of_lt _ hi]
      have hm := mg_encV z s ⟨t - E.dim z * E.dim z, hi⟩
      simp only [EllData.entry, h, h', ↓reduceIte]
      rw [hv, hm, sq_encV]
      simp only [encV, h, h', ↓reduceDIte, ↓reduceIte, fget_of_lt _ hi, wNext, wCtr]
    · by_cases h'' : t < E.dim z * E.dim z + 2 * E.dim z
      · have hi : t - E.dim z * E.dim z - E.dim z < E.dim z := by omega
        have hv : encV s t = s.best ⟨t - E.dim z * E.dim z - E.dim z, hi⟩ := by
          simp only [encV, h, h', h'', ↓reduceDIte, ↓reduceIte, fget_of_lt _ hi]
        have hv' : encV s (t - E.dim z) = s.ctr ⟨t - E.dim z * E.dim z - E.dim z, hi⟩ := by
          have := encV_ctr s ⟨t - E.dim z * E.dim z - E.dim z, hi⟩
          rw [← this]; congr 1; simp only; omega
        simp only [EllData.entry, h, h', h'', ↓reduceIte]
        rw [hv, hv', flag_encV]
        simp only [fnd_encV, better_encV]
        simp only [encV, h, h', h'', ↓reduceDIte, ↓reduceIte, fget_of_lt _ hi, wNext]
        split_ifs <;> simp_all
      · simp only [EllData.entry, h, h', h'', ↓reduceIte]
        rw [flag_encV]
        simp only [fnd_encV]
        simp only [encV, h, h', h'', ↓reduceDIte, ↓reduceIte, wNext, Bool.or_eq_true]

/-- The string round: rebuild the stored state entry by entry. -/
def step (E : EllData) (z x : List Bool) : List Bool :=
  vecStr (E.wid z) (E.entry z (rdW (E.wid z) x)) (E.len z)

/-- **The string round on a stored state whose entries fit** stores the next word state. -/
theorem step_encV (z : List Bool) (s : DyState (E.dim z))
    (hfit : ∀ t < E.len z, Fits (E.wid z) (encV s t)) :
    E.step z (vecStr (E.wid z) (encV s) (E.len z)) =
      vecStr (E.wid z) (encV (wNext (E.wid z) (E.bits z) (E.lexObjZ z) (E.orcI z) s))
        (E.len z) := by
  unfold step
  rw [vecStep_enc (entry_congr z) hfit]
  exact vecStr_congr (entry_encV z s)

end EllData

end Ellipsoid
