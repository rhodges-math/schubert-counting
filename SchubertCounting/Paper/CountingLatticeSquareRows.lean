module

public import SchubertCounting.Paper.CountingLatticeSquare
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.Tactic.Abel

/-!
# The square `H` and the observation matrix `E`

For a column system `C`, a matrix `X` (applied on the left of the final versions), the step
parameters `y`, and the anchor matched with each initial coordinate `w` (row `jr w`, column
`jc w`):
* `sq X y jr jc`: **the square `H`**. Rows: the anchor rows `inl w` (row `jr w` of `X` times the
  final version of column `jc w`), then the update rows `inr (g, i)`:
  `s_new - s_old + y_g s_src = 0` at the row `i`. Columns: the variable coordinates.
* `obs X er ec`: **the observation matrix `E`**: the row of the position `e` reads row `er e` of
  `X` times the final version of column `ec e`; the observation rows act through the entries of
  the final versions (`obs_mulVec`).
* `solMat`: the versions as a matrix in the initial coordinates.
* `sq_mul_solMat`: `H` times the versions is `I_J M_J`, with `M_J` = `anchorSq` the anchor rows
  of `X S T` as a matrix in the initial coordinates; `obs_mul_solMat`: `E` times the versions is
  `X S T` at the observed positions (`obsFull`).
-/

@[expose] public section

namespace Counting

open Matrix Finset

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G) {Q : Type*} [Ring Q]

/-- **The square `H`** of the square system: anchor rows, then the update rows
`s_new - s_old + y_g s_src = 0`. -/
def sq (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (jr jc : C.InitIdx → Fin n) :
    Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q
  | .inl w, v => if C.verOf v = C.hold G (jc w) then X (jr w) (C.rowOf v) else 0
  | .inr u, v => if C.rowOf v = u.1.2 then
      (if C.verOf v = .inr u.1.1 then 1 else 0) -
        (if C.verOf v = C.hold u.1.1 (C.p u.1.1) then 1 else 0) +
        (if C.verOf v = C.hold u.1.1 (C.c u.1.1) then y u.1.1 else 0) else 0

/-- **The observation matrix `E`**: row `e` reads row `er e` of `X` times the final version of
column `ec e`. -/
def obs {ι : Type*} (X : Matrix (Fin n) (Fin n) Q) (er ec : ι → Fin n) :
    Matrix ι (C.InitIdx ⊕ C.NewIdx) Q := fun e v =>
  if C.verOf v = C.hold G (ec e) then X (er e) (C.rowOf v) else 0

/-- The anchor rows act through the entries of the final versions. -/
theorem sq_mulVec_inl (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (jr jc : C.InitIdx → Fin n)
    (x : C.InitIdx ⊕ C.NewIdx → Q) (w : C.InitIdx) :
    (C.sq X y jr jc *ᵥ x) (.inl w) = ∑ i, X (jr w) i * C.val x (C.hold G (jc w)) i := by
  rw [mulVec, dotProduct, ← C.sum_ver x _ (fun i q => X (jr w) i * q) fun _ => mul_zero _]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [sq]
  split_ifs <;> simp

/-- The observation rows act through the entries of the final versions. -/
theorem obs_mulVec {ι : Type*} (X : Matrix (Fin n) (Fin n) Q) (er ec : ι → Fin n)
    (x : C.InitIdx ⊕ C.NewIdx → Q) (e : ι) :
    (C.obs X er ec *ᵥ x) e = ∑ i, X (er e) i * C.val x (C.hold G (ec e)) i := by
  rw [mulVec, dotProduct, ← C.sum_ver x _ (fun i q => X (er e) i * q) fun _ => mul_zero _]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [obs]
  split_ifs <;> simp

/-- The update rows: `(H x)_{(g,i)} = s_new - s_old + y_g s_src` at the row `i`. -/
theorem sq_mulVec_inr (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (jr jc : C.InitIdx → Fin n)
    (x : C.InitIdx ⊕ C.NewIdx → Q) (u : C.NewIdx) :
    (C.sq X y jr jc *ᵥ x) (.inr u) = C.val x (.inr u.1.1) u.1.2 -
      C.val x (C.hold u.1.1 (C.p u.1.1)) u.1.2 +
      y u.1.1 * C.val x (C.hold u.1.1 (C.c u.1.1)) u.1.2 := by
  have h1 := C.sum_ver x (.inr u.1.1) (fun i q => if i = u.1.2 then q else 0) fun _ => by simp
  have h2 := C.sum_ver x (C.hold u.1.1 (C.p u.1.1)) (fun i q => if i = u.1.2 then q else 0)
    fun _ => by simp
  have h3 := C.sum_ver x (C.hold u.1.1 (C.c u.1.1))
    (fun i q => if i = u.1.2 then y u.1.1 * q else 0) fun _ => by simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2 h3
  rw [← h1, ← h2, ← h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [sq]
  split_ifs <;> simp [add_mul]

/-- **The update rows vanish on the versions**: `s_new - s_old + y_g s_src = 0` holds for the
solution. -/
theorem sq_mulVec_solVec_inr (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q)
    (jr jc : C.InitIdx → Fin n) (s : C.InitIdx → Q) (u : C.NewIdx) :
    (C.sq X y jr jc *ᵥ C.solVec y s) (.inr u) = 0 := by
  rw [sq_mulVec_inr, C.val_solVec_inr, C.val_solVec_hold _ _ (Nat.le_of_lt u.1.1.2),
    C.val_solVec_hold _ _ (Nat.le_of_lt u.1.1.2)]
  conv_lhs => rw [state, dite_eq_left u.1.1.2]
  simp

/-- The state is left linear in the initial coordinates. -/
theorem state_eq_sum (y : Fin G → Q) (s : C.InitIdx → Q) (t : ℕ) (j i : Fin n) :
    C.state y s t j i = ∑ w, C.state y (Pi.single w 1) t j i * s w := by
  classical
  induction t generalizing j with
  | zero =>
    simp only [state]
    split_ifs with h
    · simp [Pi.single_apply]
    · simp
  | succ t ih =>
    simp only [state]
    split_ifs
    · rw [ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sub_mul, mul_assoc]
    · exact ih j
    · exact ih j

/-- The versions as a matrix in the initial coordinates. -/
def solMat (y : Fin G → Q) : Matrix (C.InitIdx ⊕ C.NewIdx) C.InitIdx Q := fun v w =>
  C.solVec y (Pi.single w 1) v

/-- **`M_J`**: the anchor rows of `X S T` as a matrix in the initial coordinates. -/
def anchorSq (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (jr jc : C.InitIdx → Fin n) :
    Matrix C.InitIdx C.InitIdx Q := fun w w' =>
  ∑ i, X (jr w) i * C.state y (Pi.single w' 1) G (jc w) i

/-- **`M`**: the entries of `X S T` at the observed positions, as a matrix in the initial
coordinates. -/
def obsFull {ι : Type*} (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (er ec : ι → Fin n) :
    Matrix ι C.InitIdx Q := fun e w' =>
  ∑ i, X (er e) i * C.state y (Pi.single w' 1) G (ec e) i

/-- **`H` times the versions is `I_J M_J`**: the anchor rows give `M_J`, the update rows
vanish. -/
theorem sq_mul_solMat (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q)
    (jr jc : C.InitIdx → Fin n) :
    C.sq X y jr jc * C.solMat y = fromRows (C.anchorSq X y jr jc) 0 := by
  ext v w
  have h : (C.sq X y jr jc * C.solMat y) v w =
      (C.sq X y jr jc *ᵥ C.solVec y (Pi.single w 1)) v := rfl
  rw [h]
  rcases v with w0 | u
  · rw [sq_mulVec_inl, fromRows_apply_inl, anchorSq]
    simp only [C.val_solVec_hold _ _ le_rfl]
  · rw [sq_mulVec_solVec_inr, fromRows_apply_inr, Matrix.zero_apply]

/-- **`E` times the versions is `X S T`** at the observed positions. -/
theorem obs_mul_solMat {ι : Type*} (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q)
    (er ec : ι → Fin n) : C.obs X er ec * C.solMat y = C.obsFull X y er ec := by
  ext e w
  have h : (C.obs X er ec * C.solMat y) e w = (C.obs X er ec *ᵥ C.solVec y (Pi.single w 1)) e :=
    rfl
  rw [h, obs_mulVec, obsFull]
  simp only [C.val_solVec_hold _ _ le_rfl]

end ColSystem

end Counting
