module

public import SchubertCounting.Paper.CountingShears

/-!
# Update squares of a product of shears

Consider a product of shears followed by `P_σ`. Apply the product to an input supported on
the first `ℓ` columns, from right to left. The permutation places the `ℓ` free input coordinates
on distinct rows. The remaining rows start at zero. Each shear changes just one row coordinate.
Keep the old coordinate and introduce a new variable for the changed coordinate, with an equation
setting it equal to the old one plus the shear parameter times the current coordinate of the
supplying row. Terms from absent inputs are omitted. End with `ℓ` equations specifying the final
coordinates in a chosen set of `ℓ` rows. An observation of a prefix solve is made an entry of
an inverse by adjoining one variable and one equation equating it to the desired final
coordinate.

This defines the update square over any ring of blocks `Q`.
* `UpdSystem n m ℓ k`: `m` steps (step `t` adds `q_t` times row `src t` to row `tgt t`), the
  rows `place j` of the inputs, the `ℓ` pivot rows and the `k` observed rows.
* `UIdx m ℓ k`: rows and columns of the square. As a column, `inl t` is the updated variable made in
  step `t`, `inr (inl j)` the `j`th input and `inr (inr o)` the `o`th observation variable; as a
  row, `inl t` is the update equation of step `t`, `inr (inl i)` the `i`th final equation and
  `inr (inr o)` the `o`th observation equation.
* `ver t r`: the variable holding row `r` after `t` steps (`none` while the row is zero).
* `entry x y`: the kind of the entry (`1`, `-1`, `-q_t` or `0`), and `square q`.
* `state q t`: the product of the first `t` shears times the first `ℓ` columns of the
  placement, so that `pivMinor q` is the prefix submatrix on the pivot rows.
* `square_mul_sol`: the square applied to the solution `sol q` (versions as functions of the
  inputs) gives the pivot equations `pivMinor q` and zero elsewhere.
-/

@[expose] public section

namespace Counting

open Matrix Finset

/-- **The data of an update square.** Step `t` (in order of application) adds `q_t` times row
`src t` to row `tgt t`; the inputs start in the distinct rows `place j`; the final equations
read the pivot rows `piv i` and the observation equations the rows `obs o`. -/
structure UpdSystem (n m ℓ k : ℕ) where
  /-- The row that step `t` updates. -/
  tgt : Fin m → Fin n
  /-- The row added in step `t`. -/
  src : Fin m → Fin n
  tgt_ne : ∀ t, tgt t ≠ src t
  /-- The row in which input `j` starts. -/
  place : Fin ℓ → Fin n
  place_inj : Function.Injective place
  /-- The row read by final equation `i`. -/
  piv : Fin ℓ → Fin n
  /-- The row read by observation equation `o`. -/
  obs : Fin k → Fin n

/-- Rows and columns of the update square: steps, inputs (and final equations), observations. -/
abbrev UIdx (m ℓ k : ℕ) := Fin m ⊕ (Fin ℓ ⊕ Fin k)

namespace UpdSystem

variable {n m ℓ k : ℕ} (U : UpdSystem n m ℓ k)

/-- The variable holding row `r` after `t` steps: initially the input placed there (or `none`,
the row being zero); step `t` replaces the holder of row `tgt t` by the updated variable `inl t`. -/
noncomputable def ver : ℕ → Fin n → Option (UIdx m ℓ k)
  | 0, r => (Function.partialInv U.place r).map fun j => .inr (.inl j)
  | t + 1, r =>
    if h : t < m then (if r = U.tgt ⟨t, h⟩ then some (.inl ⟨t, h⟩) else ver t r) else ver t r

/-- What a holder can be: a version made earlier in row `r`, or the input placed in row `r`. -/
theorem ver_spec (t : ℕ) (r : Fin n) (y : UIdx m ℓ k) (hy : U.ver t r = some y) :
    (∃ s : Fin m, y = .inl s ∧ (s : ℕ) < t ∧ U.tgt s = r) ∨
      ∃ j, y = .inr (.inl j) ∧ U.place j = r := by
  induction t generalizing y with
  | zero =>
    rw [ver, Option.map_eq_some_iff] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    exact Or.inr ⟨j, rfl, U.place_inj.isPartialInv _ _ |>.1 hj⟩
  | succ t ih =>
    rw [ver] at hy
    split_ifs at hy with h1 h2
    · cases hy
      exact Or.inl ⟨⟨t, h1⟩, rfl, Nat.lt_succ_self t, h2.symm⟩
    · rcases ih y hy with ⟨s, hs, hst, hr⟩ | hj
      · exact Or.inl ⟨s, hs, Nat.lt_succ_of_lt hst, hr⟩
      · exact Or.inr hj
    · rcases ih y hy with ⟨s, hs, hst, hr⟩ | hj
      · exact Or.inl ⟨s, hs, Nat.lt_succ_of_lt hst, hr⟩
      · exact Or.inr hj

/-- Distinct rows have distinct holders. -/
theorem ver_inj {t : ℕ} {r r' : Fin n} {y : UIdx m ℓ k} (h : U.ver t r = some y)
    (h' : U.ver t r' = some y) : r = r' := by
  rcases U.ver_spec t r y h with ⟨s, rfl, -, hs⟩ | ⟨j, rfl, hj⟩ <;>
    rcases U.ver_spec t r' _ h' with ⟨s', hs', -, hs''⟩ | ⟨j', hj', hj''⟩
  · cases hs'; rw [← hs, hs'']
  · cases hj'
  · cases hs'
  · cases hj'; rw [← hj, hj'']

/-- A holder after `t` steps is never the version of a later step. -/
theorem ver_ne_inl {t : ℕ} {r : Fin n} {s : Fin m} (hs : t ≤ s) :
    U.ver t r ≠ some (.inl s) := fun h => by
  rcases U.ver_spec t r _ h with ⟨s', hs', hst, -⟩ | ⟨j, hj, -⟩
  · cases hs'; omega
  · cases hj

/-- A holder is never an observation variable. -/
theorem ver_ne_obs {t : ℕ} {r : Fin n} {o : Fin k} :
    U.ver t r ≠ some (.inr (.inr o)) := fun h => by
  rcases U.ver_spec t r _ h with ⟨s', hs', -, -⟩ | ⟨j, hj, -⟩
  · cases hs'
  · cases hj

/-- The kinds of entries of the update square. -/
inductive UEntry (m : ℕ) where
  | zero
  | one
  | neg
  | par (t : Fin m)
  deriving DecidableEq

/-- The value of an entry kind at the parameters `q`: `0`, `1`, `-1` or `-q_t`. -/
def UEntry.eval {Q : Type*} [Ring Q] {m : ℕ} (q : Fin m → Q) : UEntry m → Q
  | .zero => 0
  | .one => 1
  | .neg => -1
  | .par t => -q t

/-- **The update square.** Update equation `t`: the updated variable minus the old holder of row
`tgt t` minus `q_t` times the holder of row `src t` (absent holders omitted). Final equation `i`:
the holder of row `piv i`. Observation equation `o`: the observation variable minus the holder of
row `obs o`. -/
noncomputable def entry : UIdx m ℓ k → UIdx m ℓ k → UEntry m
  | .inl t, y =>
    if y = .inl t then .one else if U.ver t (U.tgt t) = some y then .neg
      else if U.ver t (U.src t) = some y then .par t else .zero
  | .inr (.inl i), y => if U.ver m (U.piv i) = some y then .one else .zero
  | .inr (.inr o), y =>
    if y = .inr (.inr o) then .one else if U.ver m (U.obs o) = some y then .neg else .zero

variable {Q : Type*} [Ring Q]

/-- The update square at the parameters `q`. -/
noncomputable def square (q : Fin m → Q) : Matrix (UIdx m ℓ k) (UIdx m ℓ k) Q :=
  fun x y => (U.entry x y).eval q

/-- The product of the first `t` shears, the last applied on the left. -/
def prodTo (q : Fin m → Q) : ℕ → Matrix (Fin n) (Fin n) Q
  | 0 => 1
  | t + 1 => (if h : t < m then shear (U.tgt ⟨t, h⟩) (U.src ⟨t, h⟩) (q ⟨t, h⟩) else 1) *
      prodTo q t

/-- The first `ℓ` columns of the placement: column `j` is the unit vector of row `place j`. -/
def placeMat : Matrix (Fin n) (Fin ℓ) Q := fun r j => if U.place j = r then 1 else 0

/-- The coordinates after `t` steps, as functions of the inputs. -/
def state (q : Fin m → Q) (t : ℕ) : Matrix (Fin n) (Fin ℓ) Q := U.prodTo q t * U.placeMat

/-- **The prefix submatrix** of the product of all shears times the placement, on the pivot
rows. -/
def pivMinor (q : Fin m → Q) : Matrix (Fin ℓ) (Fin ℓ) Q := fun i j => U.state q m (U.piv i) j

/-- The observed rows of the product of all shears times the placement. -/
def obsRows (q : Fin m → Q) : Matrix (Fin k) (Fin ℓ) Q := fun o j => U.state q m (U.obs o) j

/-- The solution: each variable as a function of the inputs. -/
def sol (q : Fin m → Q) : Matrix (UIdx m ℓ k) (Fin ℓ) Q
  | .inl t, j => U.state q (t + 1) (U.tgt t) j
  | .inr (.inl i), j => if i = j then 1 else 0
  | .inr (.inr o), j => U.state q m (U.obs o) j

/-- Left multiplication by a shear adds a multiple of row `j` to row `i`. -/
theorem shear_mul_rect {β : Type*} (i j : Fin n) (x : Q) (X : Matrix (Fin n) β Q)
    (r : Fin n) (c : β) : (shear i j x * X) r c = X r c + if r = i then x * X j c else 0 := by
  rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h
    exact single_mul_apply_same x r j c X
  · exact single_mul_apply_of_ne x i j r c h X

/-- One step of the state. -/
theorem state_succ (q : Fin m → Q) {t : ℕ} (h : t < m) (r : Fin n) (j : Fin ℓ) :
    U.state q (t + 1) r j = U.state q t r j +
      if r = U.tgt ⟨t, h⟩ then q ⟨t, h⟩ * U.state q t (U.src ⟨t, h⟩) j else 0 := by
  rw [state, prodTo, dite_eq_left h, Matrix.mul_assoc, shear_mul_rect]
  rfl

/-- The coordinate of a row through the holder: `0` while there is none. -/
def holderVal (q : Fin m → Q) (y : Option (UIdx m ℓ k)) (j : Fin ℓ) : Q :=
  match y with
  | none => 0
  | some y => U.sol q y j

/-- **The coordinates are the holders' values**, for `t ≤ m` steps. -/
theorem state_eq_holder (q : Fin m → Q) {t : ℕ} (ht : t ≤ m) (r : Fin n) (j : Fin ℓ) :
    U.state q t r j = U.holderVal q (U.ver t r) j := by
  induction t generalizing r with
  | zero =>
    rw [state, prodTo, Matrix.one_mul, placeMat, ver]
    rcases hp : Function.partialInv U.place r with _ | j'
    · simp only [Option.map_none, holderVal]
      rw [ite_eq_right]
      intro e
      rw [← e, Function.partialInv_left U.place_inj] at hp
      cases hp
    · have e := (U.place_inj.isPartialInv _ _).1 hp
      simp only [Option.map_some, holderVal, sol]
      subst e
      by_cases hjj : j' = j
      · subst hjj; simp
      · rw [ite_eq_right hjj, ite_eq_right (fun e => hjj (U.place_inj e).symm)]
  | succ t ih =>
    have h : t < m := ht
    rw [ver, dite_eq_left h]
    by_cases hr : r = U.tgt ⟨t, h⟩
    · rw [ite_eq_left hr, holderVal, sol, hr]
    · rw [ite_eq_right hr, state_succ U q h, ite_eq_right hr, add_zero, ih (Nat.le_of_lt h)]

/-- **The square applied to the solution** is zero on the update and observation equations, and
the prefix submatrix on the final equations. -/
theorem square_mul_sol (q : Fin m → Q) (x : UIdx m ℓ k) (j : Fin ℓ) :
    (U.square q * U.sol q) x j =
      match x with
      | .inr (.inl i) => U.pivMinor q i j
      | _ => 0 := by
  have hsum : ∀ (y₀ : Option (UIdx m ℓ k)),
      ∑ y, (if y₀ = some y then (1 : Q) else 0) * U.sol q y j = U.holderVal q y₀ j := by
    intro y₀
    rcases y₀ with _ | y₀
    · simp [holderVal]
    · rw [sum_eq_single y₀ (fun b _ hb => by
        rw [ite_eq_right (by simpa using Ne.symm hb), zero_mul]) (by simp)]
      simp [holderVal]
  rcases x with t | i | o
  · -- an update equation
    have ht : (t : ℕ) < m := t.2
    have hent : ∀ y, U.square q (.inl t) y = (if y = .inl t then (1 : Q) else 0) -
        (if U.ver t (U.tgt t) = some y then 1 else 0) -
        q t * (if U.ver t (U.src t) = some y then 1 else 0) := by
      intro y
      simp only [square, entry]
      by_cases h1 : y = .inl t
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right (U.ver_ne_inl le_rfl),
          ite_eq_right (U.ver_ne_inl le_rfl)]
        simp [UEntry.eval]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : U.ver t (U.tgt t) = some y
        · have h3 : U.ver t (U.src t) ≠ some y := fun h3 => U.tgt_ne t (U.ver_inj h2 h3)
          rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h3]
          simp [UEntry.eval]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : U.ver t (U.src t) = some y
          · rw [ite_eq_left h3, ite_eq_left h3]; simp [UEntry.eval]
          · rw [ite_eq_right h3, ite_eq_right h3]; simp [UEntry.eval]
    simp only [Matrix.mul_apply, hent, sub_mul, sum_sub_distrib, mul_assoc]
    rw [← mul_sum, hsum, hsum]
    rw [sum_eq_single (.inl t) (fun b _ hb => by rw [ite_eq_right hb, zero_mul]) (by simp),
      ite_eq_left rfl, one_mul]
    simp only [sol]
    rw [← U.state_eq_holder q ht.le, ← U.state_eq_holder q ht.le]
    have := U.state_succ q ht (U.tgt t) j
    simp only [Fin.eta, ↓reduceIte] at this
    rw [this]
    abel
  · -- a final equation
    have hent : ∀ y, U.square q (.inr (.inl i)) y =
        if U.ver m (U.piv i) = some y then (1 : Q) else 0 := by
      intro y
      simp only [square, entry]
      split_ifs <;> rfl
    simp only [Matrix.mul_apply, hent]
    rw [hsum, ← U.state_eq_holder q le_rfl]
    rfl
  · -- an observation equation
    have hent : ∀ y, U.square q (.inr (.inr o)) y = (if y = .inr (.inr o) then (1 : Q) else 0) -
        if U.ver m (U.obs o) = some y then 1 else 0 := by
      intro y
      simp only [square, entry]
      by_cases h1 : y = .inr (.inr o)
      · subst h1
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right U.ver_ne_obs]
        simp [UEntry.eval]
      · rw [ite_eq_right h1, ite_eq_right h1]
        split_ifs <;> simp [UEntry.eval]
    simp only [Matrix.mul_apply, hent, sub_mul, sum_sub_distrib]
    rw [hsum, sum_eq_single (.inr (.inr o)) (fun b _ hb => by rw [ite_eq_right hb, zero_mul])
      (by simp), ite_eq_left rfl, one_mul, ← U.state_eq_holder q le_rfl]
    simp only [sol, sub_self]

end UpdSystem

end Counting
