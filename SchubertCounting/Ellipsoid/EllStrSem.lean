module

public import SchubertCounting.Ellipsoid.EllStr

/-!
# What the string round computes

A state of the dyadic run is stored as the integer vector `Ellipsoid.encV` (matrix row by row,
centre, kept centre, found flag as `0`/`1`). On such a vector, the round
`Ellipsoid.EllData.entry` computes the vector of the word step `Ellipsoid.wNext` for the
perturbed objective `Ellipsoid.EllData.lexObjZ` and the oracle `Ellipsoid.EllData.orcI` read
off the answers of `sep` (`Ellipsoid.EllData.entry_encV`).

## Main definitions

* `Ellipsoid.fget`, `Ellipsoid.encV`, `Ellipsoid.EllData.orcI`, `Ellipsoid.EllData.lexObjZ`.

## Main results

* `Ellipsoid.EllData.entry_encV`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

variable {d : ℕ}

/-- Entry `i` of a vector on `Fin d`, and `0` past its end. -/
def fget (f : Fin d → ℤ) (i : ℕ) : ℤ := if h : i < d then f ⟨i, h⟩ else 0

/-- Entries of `fget` below `d`. -/
theorem fget_of_lt (f : Fin d → ℤ) {i : ℕ} (h : i < d) : fget f i = f ⟨i, h⟩ := by
  simp only [fget, h, ↓reduceDIte]

/-- The row of a position below `d²`. -/
theorem div_lt_of_lt_mul_self {t : ℕ} (h : t < d * d) : t / d < d :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)).mpr h

/-- The column of a position below `d²`. -/
theorem mod_lt_of_lt_mul_self {t : ℕ} (h : t < d * d) : t % d < d :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)

/-- The stored vector of a state: `d²` matrix entries row by row, the centre, the kept centre,
and the found flag as `1` or `0`. -/
def encV (s : DyState d) (t : ℕ) : ℤ :=
  if h : t < d * d then s.mat ⟨t / d, div_lt_of_lt_mul_self h⟩ ⟨t % d, mod_lt_of_lt_mul_self h⟩
  else if t < d * d + d then fget s.ctr (t - d * d)
  else if t < d * d + 2 * d then fget s.best (t - d * d - d)
  else if s.found then 1 else 0

/-- The stored matrix entries. -/
theorem encV_mat (s : DyState d) (i j : Fin d) : encV s (i * d + j) = s.mat i j := by
  have h := EllData.mul_add_lt i.2 j.2
  have hd : 0 < d := Fin.pos i
  have h1 : (i * d + j) / d = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : (i * d + j) % d = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  simp only [encV, h, ↓reduceDIte]
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

/-- The stored centre entries. -/
theorem encV_ctr (s : DyState d) (i : Fin d) : encV s (d * d + i) = s.ctr i := by
  have := i.2
  have h1 : ¬ (d * d + i < d * d) := by omega
  have h2 : d * d + i < d * d + d := by omega
  simp only [encV, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left, fget_of_lt _ i.2]

/-- The stored kept-centre entries. -/
theorem encV_best (s : DyState d) (i : Fin d) : encV s (d * d + d + i) = s.best i := by
  have := i.2
  have h1 : ¬ (d * d + d + i < d * d) := by omega
  have h2 : ¬ (d * d + d + i < d * d + d) := by omega
  have h3 : d * d + d + i < d * d + 2 * d := by omega
  have h4 : d * d + d + i - d * d - d = i := by omega
  simp only [encV, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, fget_of_lt _ i.2]

/-- The stored found flag. -/
theorem encV_found (s : DyState d) : encV s (d * d + 2 * d) = if s.found then 1 else 0 := by
  have h1 : ¬ (d * d + 2 * d < d * d) := by omega
  have h2 : ¬ (d * d + 2 * d < d * d + d) := by omega
  have h3 : ¬ (d * d + 2 * d < d * d + 2 * d) := by omega
  simp only [encV, h1, h2, h3, ↓reduceDIte, ↓reduceIte]

namespace EllData

variable (E : EllData)

/-- The integer objective `cⱼ` read back at width `s + 2`. -/
def cI (z : List Bool) : Fin (E.dim z) → ℤ := fun j => E.cw z j

/-- The perturbed objective of the run. -/
def lexObjZ (z : List Bool) : Fin (E.dim z) → ℤ := lexObj (2 ^ E.hexp z) (E.cI z)

/-- The answer of `sep` at the centre `y`. -/
def ansI (z : List Bool) (y : Fin (E.dim z) → ℤ) : List Bool :=
  E.sep (pair (pair z (List.replicate (E.pr z) true)) (vecStr (E.wid z) (fget y) (E.dim z)))

/-- The integer oracle read off the answers of `sep`: the flag and the vector of the answer. -/
def orcI (z : List Bool) (y : Fin (E.dim z) → ℤ) : Bool × (Fin (E.dim z) → ℤ) :=
  ((pairFst (E.ansI z y))[0]?.getD false, fun j => rdW (E.wid z) (pairSnd (E.ansI z y)) j)

variable {E}

/-- The answer at a stored state is the answer at its centre. -/
theorem ans_encV (z : List Bool) (s : DyState (E.dim z)) : E.ans z (encV s) = E.ansI z s.ctr := by
  unfold ans query ansI
  congr 2
  exact vecStr_congr fun i hi => by rw [fget_of_lt _ hi, ← encV_ctr s ⟨i, hi⟩]

/-- The flag at a stored state is the flag of the integer oracle. -/
theorem flag_encV (z : List Bool) (s : DyState (E.dim z)) :
    E.flag z (encV s) = (E.orcI z s.ctr).1 := by
  rw [flag, ans_encV]; rfl

/-- The perturbed objective of the string round. -/
theorem lex_eq (z : List Bool) (j : Fin (E.dim z)) : E.lex z j = E.lexObjZ z j := rfl

/-- The direction at a stored state is the dyadic cut direction. -/
theorem dir_encV (z : List Bool) (s : DyState (E.dim z)) (j : Fin (E.dim z)) :
    E.dir z (encV s) j = dyDir (E.lexObjZ z) (E.orcI z) s.ctr j := by
  unfold dir dyDir
  rw [flag_encV, ans_encV]
  split_ifs <;> rfl

/-- The entries of `M g` at a stored state. -/
theorem mg_encV (z : List Bool) (s : DyState (E.dim z)) (i : Fin (E.dim z)) :
    E.mg z (encV s) i = (s.mat *ᵥ dyDir (E.lexObjZ z) (E.orcI z) s.ctr) i := by
  unfold mg
  rw [Finset.sum_range]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [encV_mat, dir_encV]

/-- The form `gᵀ M g` at a stored state. -/
theorem sq_encV (z : List Bool) (s : DyState (E.dim z)) :
    E.sq z (encV s) = dyDir (E.lexObjZ z) (E.orcI z) s.ctr ⬝ᵥ
      s.mat *ᵥ dyDir (E.lexObjZ z) (E.orcI z) s.ctr := by
  unfold sq
  rw [Finset.sum_range]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_encV, mg_encV]

/-- The found flag at a stored state. -/
theorem fnd_encV (z : List Bool) (s : DyState (E.dim z)) :
    E.fnd z (encV s) ↔ s.found = true := by
  have hW : 2 ≤ E.wid z := by unfold wid; omega
  unfold fnd
  rw [encV_found]
  cases s.found
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, iff_false]
    rw [negW_iff (fits_of_pw (m := 0) (by simp) (by omega))]; simp
  · simp only [↓reduceIte, iff_true]
    rw [negW_iff (fits_of_pw (m := 0) (by simp) (by omega))]; simp

/-- The comparison of the centres at a stored state. -/
theorem better_encV (z : List Bool) (s : DyState (E.dim z)) :
    E.better z (encV s) ↔ negW (E.wid z) (E.lexObjZ z ⬝ᵥ s.best - E.lexObjZ z ⬝ᵥ s.ctr) := by
  unfold better
  rw [Finset.sum_range, Finset.sum_range]
  simp only [dotProduct, encV_best, encV_ctr, lex_eq]

end EllData

end Ellipsoid
