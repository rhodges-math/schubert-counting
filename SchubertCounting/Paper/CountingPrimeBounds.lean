module

public import SchubertCounting.Paper.CountingPrimeHigh
public import SchubertCounting.Paper.CountingPrimeData
public import SchubertCounting.Paper.CountingLatticeNatural
public import SchubertCounting.Paper.CountingPrimeGenObs
public import SchubertCounting.Paper.CountingRankOptBound
public import SchubertCounting.Paper.CountingRecoverRankHom

/-!
# Entry orders of the data over a prime field

Each incidence and `E_0` have entry orders at least `-M`.

The shears of `X(q)` at parameters `π^{a_i} U_i` have entry orders at least `-c₀` for
`c₀ ≥ max(0, -a_i)`, so `X` has entry orders at least `-L c₀` with `L` the length of the insertion
word (`Counting.intAt_shearList`). The squares `H`, `E` and the incidence blocks read entries of
`X` and integral constants (`Counting.intAt_sq`, `Counting.intAt_obs`, `Counting.intAt_incBlock`).
Hence for `primeData` every `A_f` and `E_0` have entry orders at least `-(L c₀ + β)` when `β`
bounds the incidence and observation exponents (`Counting.intAt_rawMat_primeData`,
`Counting.intAt_obsMat_primeData`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Shear

variable {D : Type*} [DivisionRing D] {n : ℕ}

/-- Integral entries have order at least `-c` for `c ≥ 0`. -/
theorem isIntL_piPow_mul {c : ℤ} (hc : 0 ≤ c) {x : Laur D} (hx : IsIntL x) :
    IsIntL (piPow c * x) :=
  isIntL_mul (isIntL_piPow hc) hx

/-- A conditional integral entry. -/
theorem isIntL_ite {p : Prop} [Decidable p] {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) :
    IsIntL (if p then x else y) := by
  split_ifs
  · exact hx
  · exact hy

/-- The identity. -/
theorem intAt_one {c : ℤ} (hc : 0 ≤ c) : IntAt c (1 : Matrix (Fin n) (Fin n) (Laur D)) :=
  fun i j => isIntL_piPow_mul hc (by rw [Matrix.one_apply]; exact isIntL_ite isIntL_one isIntL_zero)

/-- A shear `I + E_{ij}(x)`. -/
theorem intAt_shear {c : ℤ} (hc : 0 ≤ c) (i j : Fin n) {x : Laur D}
    (hx : IsIntL (piPow c * x)) : IntAt c (shear i j x) := fun u v => by
  rw [shear, Matrix.add_apply, mul_add]
  refine isIntL_add (intAt_one hc u v) ?_
  rw [single_apply, mul_ite, mul_zero]
  exact isIntL_ite hx isIntL_zero

/-- **Shear products**: each shear costs `c`. -/
theorem intAt_shearList {c : ℤ} (hc : 0 ≤ c) (σ : Equiv.Perm (Fin n))
    (word : List (Fin (n - 1))) (choices : List Bool) (q : ℕ → Laur D)
    (hq : ∀ j, IsIntL (piPow c * q j)) :
    IntAt (word.length * c) (shearList σ word choices q) := by
  induction word generalizing σ choices q with
  | nil =>
    simp only [shearList, List.length_nil, Nat.cast_zero, zero_mul]
    exact intAt_one le_rfl
  | cons i word ih =>
    have hl : (word.length : ℤ) * c ≤ ((i :: word).length : ℤ) * c := by
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith
    cases choices with
    | nil =>
      simp only [shearList]
      exact intAt_one (mul_nonneg (Nat.cast_nonneg _) hc)
    | cons b choices =>
      cases b with
      | true =>
        simp only [shearList]
        exact (ih (σ * adjSwap i) choices q hq).mono hl
      | false =>
        simp only [shearList]
        have h := (intAt_shear hc (σ (letterRight i)) (σ (letterLeft i)) (hq 0)).mul
          (ih σ choices (fun j => q (j + 1)) fun j => hq (j + 1))
        convert h using 1
        rw [List.length_cons, Nat.cast_succ]
        ring

variable {G : ℕ} (C : ColSystem n G)

/-- **The square `H`** at `y = 1` reads entries of `X` and integral constants. -/
theorem intAt_sq {c : ℤ} (hc : 0 ≤ c) {X : Matrix (Fin n) (Fin n) (Laur D)} (hX : IntAt c X)
    (jr jc : C.InitIdx → Fin n) : IntAt c (C.sq X (fun _ => 1) jr jc) := by
  rintro (u | u) v
  · simp only [ColSystem.sq]
    rw [mul_ite, mul_zero]
    exact isIntL_ite (hX _ _) isIntL_zero
  · simp only [ColSystem.sq]
    exact isIntL_piPow_mul hc (isIntL_ite (isIntL_add (isIntL_sub
      (isIntL_ite isIntL_one isIntL_zero) (isIntL_ite isIntL_one isIntL_zero))
      (isIntL_ite isIntL_one isIntL_zero)) isIntL_zero)

/-- **The observation matrix** reads entries of `X`. -/
theorem intAt_obs {ι : Type*} {c : ℤ} {X : Matrix (Fin n) (Fin n) (Laur D)} (hX : IntAt c X)
    (er ec : ι → Fin n) : IntAt c (C.obs X er ec) := fun e v => by
  simp only [ColSystem.obs]
  rw [mul_ite, mul_zero]
  exact isIntL_ite (hX _ _) isIntL_zero

/-- **The incidence blocks** read entries of `H`. -/
theorem intAt_incBlock {c : ℤ} {H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) (Laur D)}
    (hH : IntAt c H) (f : C.IncIdx) : IntAt c (C.incBlock H f) := fun u v => by
  simp only [ColSystem.incBlock]
  rw [mul_ite, mul_zero]
  exact isIntL_ite (hH _ _) isIntL_zero

end Shear

section Data

variable {k : Type} [Field k] {r : ℕ}

/-- The constants of `𝔻((π))` commute with everything. -/
theorem constL_commute (x : k) (y : Laur (SkewD k r)) : Commute (constL k r x) y :=
  constL_comm x y

/-- Evaluation of noncommutative polynomials at the letters `π^{a_i} U_i` of `𝔻((π))`. -/
noncomputable def lowEvalHom (a : Fin r → ℤ) : NCPoly k r →+* Laur (SkewD k r) :=
  ncEvalHom (constL k r) (letterL k r a) constL_commute

/-- `π^{c₀} U` is integral at the letters when `c₀ ≥ -a_i`. -/
theorem isIntL_letterL {a : Fin r → ℤ} {c₀ : ℤ} (ha : ∀ i, -a i ≤ c₀) (i : Fin r) :
    IsIntL (piPow c₀ * letterL k r a i) := by
  rw [letterL, ← mul_assoc, piPow_mul]
  exact isIntL_mul (isIntL_piPow (by linarith [ha i])) (isIntL_C _)

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ)

/-- The costs `a_i = κ_i` of the parameters in `primeData`. -/
def primeA (κ : Fin (numParams a a' z) → ℤ) : Fin (paramCount a z) → ℤ :=
  fun i => κ ⟨i, by unfold numParams; omega⟩

/-- **`X` at `π^{a_i} U_i`** has entry orders at least `-L c₀`. -/
theorem intAt_shearX_low {c₀ : ℤ} (hc₀ : 0 ≤ c₀) (ha : ∀ i, -primeA κ i ≤ c₀) :
    IntAt ((insertionWord a).length * c₀)
      (shearX a z (lowEvalHom (k := k) (primeA κ) ∘ xLetter a z k)) := by
  refine intAt_shearList hc₀ _ _ _ _ fun j => ?_
  simp only [Function.comp_apply, xLetter]
  split_ifs with h
  · rw [lowEvalHom, ncEvalHom_single]
    simp only [map_one, one_mul, FreeMonoid.toList_of, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact isIntL_letterL ha _
  · rw [map_one, mul_one]
    exact isIntL_piPow hc₀

end Data

end Counting
