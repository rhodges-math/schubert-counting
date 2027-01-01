module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.PEquiv
public import SchubertCounting.Paper.CountingWordsScan

/-!
# Block shears and the factor product

Throughout, `Q` is a ring of blocks, possibly noncommutative. A matrix in
`Matrix (Fin n) (Fin n) Q` is an `n × n` block matrix; for `Q = Mat_h(R)` it is an `nh × nh`
matrix over `R`. The block matrix unit `E_{ij}(M)` is `Matrix.single i j M`, and
`P_σ = permBlock σ` sends the `j`th coordinate block to the `σ(j)`th.

* `factorProd word choices q`: the factor product `Π` of `P_{s_i}` at a selected letter and of
  `I + E_{i+1,i}(q_j)` at an omitted one, the parameters being consumed in order.
* `shearList σ word choices q`: the product of the shears `I + E_{cp}(q_j)`, where `(p, c)` are
  the letters in positions `i, i + 1` of the list `σ`, which is updated at each selection.
* `permBlock_mul_factorProd`: moving all exchanges to the right,
  `P_σ · Π = shearList σ · P_{σ · ρ}`, with `ρ` the product of the selected letters.
* `scan_permBlock_mul_factorProd` and `isLowerUni_shearList_scan`: started from the state of
  the backwards scan of §2.4, the right factor is `P_z` and the shears are lower unitriangular.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The block permutation matrix `P_σ`, sending the `j`th coordinate block to the `σ(j)`th: its
entry at `(r, c)` is `1` when `r = σ(c)` and `0` otherwise. -/
def permBlock (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) Q :=
  (σ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) Q)

/-- The entries of `P_σ`. -/
theorem permBlock_apply (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    (permBlock σ : Matrix (Fin n) (Fin n) Q) r c = if r = σ c then 1 else 0 := by
  rw [permBlock, PEquiv.toMatrix_apply]
  congr 1
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq]

/-- Left multiplication by `P_σ` moves row `σ⁻¹(r)` to row `r`. -/
theorem permBlock_mul_apply (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) Q)
    (r c : Fin n) : (permBlock σ * M : Matrix (Fin n) (Fin n) Q) r c = M (σ.symm r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm r)]
  · simp [permBlock_apply]
  · intro k _ hk
    rw [permBlock_apply, ite_eq_right fun h => hk (by rw [h, Equiv.symm_apply_apply]), zero_mul]
  · simp

/-- Right multiplication by `P_σ` moves column `σ(c)` to column `c`. -/
theorem mul_permBlock_apply (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) Q)
    (r c : Fin n) : (M * permBlock σ : Matrix (Fin n) (Fin n) Q) r c = M r (σ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
  · simp [permBlock_apply]
  · intro k _ hk
    rw [permBlock_apply, ite_eq_right hk, mul_zero]
  · simp

/-- `P_σ P_τ = P_{στ}`. -/
theorem permBlock_mul (σ τ : Equiv.Perm (Fin n)) :
    (permBlock σ * permBlock τ : Matrix (Fin n) (Fin n) Q) = permBlock (σ * τ) := by
  ext r c
  rw [permBlock_mul_apply, permBlock_apply, permBlock_apply, Equiv.Perm.mul_apply]
  congr 1
  exact propext (Equiv.symm_apply_eq σ)

/-- `P_1 = I`. -/
theorem permBlock_one : (permBlock 1 : Matrix (Fin n) (Fin n) Q) = 1 := by
  ext r c
  rw [permBlock_apply, Matrix.one_apply, Equiv.Perm.coe_one, id_eq]

/-- `P_σ E_{ij}(M) = E_{σ(i),j}(M)`. -/
theorem permBlock_mul_single (σ : Equiv.Perm (Fin n)) (i j : Fin n) (M : Q) :
    permBlock σ * single i j M = single (σ i) j M := by
  ext r c
  rw [permBlock_mul_apply, single_apply, single_apply]
  congr 1
  exact propext (and_congr_left' (Equiv.eq_symm_apply σ))

/-- `E_{ij}(M) P_σ = E_{i,σ⁻¹(j)}(M)`. -/
theorem single_mul_permBlock (σ : Equiv.Perm (Fin n)) (i j : Fin n) (M : Q) :
    single i j M * permBlock σ = single i (σ.symm j) M := by
  ext r c
  rw [mul_permBlock_apply, single_apply, single_apply]
  congr 1
  exact propext (and_congr_right' (Equiv.symm_apply_eq σ).symm)

/-- The block shear `I + E_{ij}(M)`. -/
def shear (i j : Fin n) (M : Q) : Matrix (Fin n) (Fin n) Q := 1 + single i j M

/-- Conjugating a shear by `P_σ` moves its position by `σ`:
`P_σ (I + E_{ij}(M)) = (I + E_{σ(i),σ(j)}(M)) P_σ`. -/
theorem permBlock_mul_shear (σ : Equiv.Perm (Fin n)) (i j : Fin n) (M : Q) :
    permBlock σ * shear i j M = shear (σ i) (σ j) M * permBlock σ := by
  rw [shear, shear, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    permBlock_mul_single, single_mul_permBlock, Equiv.symm_apply_apply]

/-- The factor at the letter `s_i`: `P_{s_i}` at a selection and `I + E_{i+1,i}(q)` at
an omission. -/
def factor (i : Fin (n - 1)) (sel : Bool) (q : Q) : Matrix (Fin n) (Fin n) Q :=
  if sel then permBlock (adjSwap i) else shear (letterRight i) (letterLeft i) q

/-- **The factor product `Π`.** Along a word with a choice at each letter, multiply `P_{s_i}` at a
selected letter and `I + E_{i+1,i}(q_j)` at an omitted one; the `j`th omission (from `0`) uses
the parameter `q j`. -/
def factorProd : List (Fin (n - 1)) → List Bool → (ℕ → Q) → Matrix (Fin n) (Fin n) Q
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | i :: word, true :: choices, q => permBlock (adjSwap i) * factorProd word choices q
  | i :: word, false :: choices, q =>
      shear (letterRight i) (letterLeft i) (q 0) * factorProd word choices fun j => q (j + 1)

/-- The product of the selected letters. -/
def selPerm : List (Fin (n - 1)) → List Bool → Equiv.Perm (Fin n)
  | [], _ => 1
  | _ :: _, [] => 1
  | i :: word, true :: choices => adjSwap i * selPerm word choices
  | _ :: word, false :: choices => selPerm word choices

/-- The product of the recorded shears (§2.4), read forwards from the list `σ`: at a selected
`s_i` exchange the letters in positions `i, i + 1`; at an omission with letters `p, c` in these
positions record `I + E_{cp}(q_j)`. -/
def shearList : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → (ℕ → Q) →
    Matrix (Fin n) (Fin n) Q
  | _, [], _, _ => 1
  | _, _ :: _, [], _ => 1
  | σ, i :: word, true :: choices, q => shearList (σ * adjSwap i) word choices q
  | σ, i :: word, false :: choices, q =>
      shear (σ (letterRight i)) (σ (letterLeft i)) (q 0) *
        shearList σ word choices fun j => q (j + 1)

/-- **Moving all exchanges to the right** conjugates each shear of the factor product
`Π` to the recorded root: `P_σ · Π = shearList σ · P_{σ ρ}`, where `ρ` is the product of the
selected letters. -/
theorem permBlock_mul_factorProd (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    permBlock σ * factorProd word choices q =
      shearList σ word choices q * permBlock (σ * selPerm word choices) := by
  induction word generalizing σ choices q with
  | nil => simp [factorProd, shearList, selPerm]
  | cons i word ih =>
    cases choices with
    | nil => simp [factorProd, shearList, selPerm]
    | cons c choices =>
      cases c with
      | true =>
        simp only [factorProd, shearList, selPerm]
        rw [← Matrix.mul_assoc, permBlock_mul, ih, mul_assoc]
      | false =>
        simp only [factorProd, shearList, selPerm]
        rw [← Matrix.mul_assoc, permBlock_mul_shear, Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- `X` is lower unitriangular: zero above the diagonal and `1` on it. -/
def IsLowerUni (X : Matrix (Fin n) (Fin n) Q) : Prop :=
  (∀ r c : Fin n, r < c → X r c = 0) ∧ ∀ k : Fin n, X k k = 1

/-- The identity is lower unitriangular. -/
theorem isLowerUni_one : IsLowerUni (1 : Matrix (Fin n) (Fin n) Q) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h.ne, fun k => Matrix.one_apply_eq k⟩

/-- Products of lower unitriangular matrices are lower unitriangular. -/
theorem IsLowerUni.mul {X Y : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X)
    (hY : IsLowerUni Y) : IsLowerUni (X * Y) := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge r m with h | h
    · rw [hX.1 r m h, zero_mul]
    · rw [hY.1 m c (lt_of_le_of_lt h hrc), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k, hX.2, hY.2, one_mul]
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · rw [hY.1 m k h, mul_zero]
      · rw [hX.1 k m h, zero_mul]
    · simp

/-- A shear below the diagonal is lower unitriangular. -/
theorem isLowerUni_shear {i j : Fin n} (h : j < i) (M : Q) : IsLowerUni (shear i j M) := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · rw [shear, Matrix.add_apply, Matrix.one_apply_ne hrc.ne, single_apply, ite_eq_right, add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd (h.trans hrc) (lt_irrefl _)
  · rw [shear, Matrix.add_apply, Matrix.one_apply_eq, single_apply, ite_eq_right, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ h

/-- The backwards scan from `z` ends at `e` with `e · ρ = z`, where `ρ` is the product of the
selected letters. -/
theorem scan_mul_selPerm (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    (backwardScan word z).1 * selPerm word (backwardScan word z).2 = z := by
  induction word with
  | nil => simp [backwardScan, selPerm]
  | cons i word ih =>
    rw [backwardScan_cons, scanStep]
    split_ifs
    · simp only [selPerm]
      rw [mul_assoc, ← mul_assoc (adjSwap i), adjSwap, Equiv.swap_mul_self, one_mul, ih]
    · simpa only [selPerm] using ih

/-- **The factor product is `X P_z` up to the scan state.** Started from the final state `e` of the
backwards scan from `z`, `P_e · Π = shearList e · P_z`. -/
theorem scan_permBlock_mul_factorProd (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
    (q : ℕ → Q) :
    permBlock (backwardScan word z).1 * factorProd word (backwardScan word z).2 q =
      shearList (backwardScan word z).1 word (backwardScan word z).2 q * permBlock z := by
  rw [permBlock_mul_factorProd, scan_mul_selPerm]

/-- At an omission of the backwards scan, the letters of the scan state in positions `i, i + 1`
are increasing; so the recorded shears, read from the final scan state, are lower
unitriangular. -/
theorem isLowerUni_shearList_scan (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
    (q : ℕ → Q) :
    IsLowerUni (shearList (backwardScan word z).1 word (backwardScan word z).2 q) := by
  induction word generalizing q with
  | nil => simpa [backwardScan, shearList] using isLowerUni_one
  | cons i word ih =>
    rw [backwardScan_cons, scanStep]
    split_ifs with h
    · simp only [shearList]
      rw [mul_assoc, adjSwap, Equiv.swap_mul_self, mul_one]
      exact ih q
    · simp only [shearList]
      refine (isLowerUni_shear ?_ _).mul (ih _)
      refine lt_of_le_of_ne (not_lt.mp h) fun heq => ?_
      have := congrArg Fin.val ((backwardScan word z).1.injective heq)
      simp [letterLeft, letterRight] at this

end Counting
