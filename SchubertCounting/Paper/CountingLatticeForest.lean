module

public import SchubertCounting.Paper.CountingLatticeKron
public import SchubertCounting.Paper.CountingLatticeIncidence

/-!
# Forest multipliers (perturbing every incidence)

For a column system `C`, matrices `Y_f ∈ Mat_h(T)` at the incidences `f = (e, v)` and the final
columns `jc w` read by the anchor rows, the unmarked incidences (the versions `new`, `old` of each
update and the final version read by each anchor row) form a forest: the versions of each column
form a path through the update rows, and each anchor row is a leaf on a final version. Starting
with the identity at the initial versions we determine
* `rCur t j`: the right multiplier `R_v` of the holder of column `j` after `t` steps, and
  `verR v` for each version;
* `rowL e`: the left multiplier `L_e` of each row block;

so that `L_e Y_f R_v = I_h` on every unmarked incidence (`forest_old`, `forest_new`,
`forest_anchor`). At the marked incidence of the update `g` (the version `src`) we get
`markM g = L_g Y_f R_src`.

* `Good S M`: entries of `M` in a subring `S`, `det M` a unit with inverse in `S`; products and
  inverses of good matrices are good, so all multipliers are good when all `Y_f` are.
* `blkDiagMul F`: the block diagonal matrix with `F u` in the second factor of the rows of `u`.
* `incSquare_apply`: the entries of the incidence square; **`transform`**: `L H_ℓ(Y) R` is the
  square with the marked perturbations only, `y_g ↦ y_g markM_g` acting on the right.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {T : Type*} [CommRing T] {h : ℕ}

section Good

/-- A matrix with entries in `S` whose determinant is a unit with inverse in `S`. -/
def Good (S : Subring T) (M : Matrix (Fin h) (Fin h) T) : Prop :=
  (∀ i j, M i j ∈ S) ∧ IsUnit M.det ∧ Ring.inverse M.det ∈ S

variable {S : Subring T}

/-- A matrix with entries in `S` has determinant in `S`. -/
theorem det_mem_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι T}
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  set M' : Matrix ι ι S := fun i j => ⟨M i j, hM i j⟩
  have e : S.subtype.mapMatrix M' = M := by ext; rfl
  have h := RingHom.map_det S.subtype M'
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

/-- A matrix with entries in `S` has adjugate with entries in `S`. -/
theorem adjugate_mem_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι T}
    (hM : ∀ i j, M i j ∈ S) (i j : ι) : M.adjugate i j ∈ S := by
  set M' : Matrix ι ι S := fun i j => ⟨M i j, hM i j⟩
  have e : S.subtype.mapMatrix M' = M := by ext; rfl
  have h := RingHom.map_adjugate S.subtype M'
  rw [e] at h
  rw [← h]
  exact (M'.adjugate i j).2

/-- The inverse of a product of units is the product of the inverses in reverse order. -/
theorem inverse_mul_of_isUnit {a b : T} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, _root_.mul_inv_rev,
    Units.val_mul, mul_comm]

/-- The identity matrix is good. -/
theorem good_one : Good S (1 : Matrix (Fin h) (Fin h) T) := by
  refine ⟨fun i j => ?_, by simp, by simp⟩
  rw [Matrix.one_apply]; split_ifs <;> simp [S.one_mem, S.zero_mem]

/-- Products of good matrices are good. -/
theorem Good.mul {A B : Matrix (Fin h) (Fin h) T} (hA : Good S A) (hB : Good S B) :
    Good S (A * B) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact S.sum_mem fun k _ => S.mul_mem (hA.1 i k) (hB.1 k j)
  · rw [det_mul]; exact hA.2.1.mul hB.2.1
  · rw [det_mul, inverse_mul_of_isUnit hA.2.1 hB.2.1]
    exact S.mul_mem hA.2.2 hB.2.2

/-- The inverse of a good matrix is good. -/
theorem Good.inv {A : Matrix (Fin h) (Fin h) T} (hA : Good S A) : Good S A⁻¹ := by
  refine ⟨fun i j => ?_, isUnit_nonsing_inv_det A hA.2.1, ?_⟩
  · rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    exact S.mul_mem hA.2.2 (adjugate_mem_sub hA.1 i j)
  · rw [det_nonsing_inv, Ring.inverse_inverse hA.2.1]
    exact det_mem_sub hA.1

end Good

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G) (Y : C.IncIdx → Matrix (Fin h) (Fin h) T)
  (jc : C.InitIdx → Fin n)

/-- The right multiplier of the holder of column `j` after `t` steps: the identity on the initial
versions, and at step `g` the added version gets `(L_g Y_{g,new})⁻¹` with
`L_g = (Y_{g,old} R_old)⁻¹`. -/
noncomputable def rCur : ℕ → Fin n → Matrix (Fin h) (Fin h) T
  | 0, _ => 1
  | t + 1, j => if hlt : t < G then
      (if j = C.p ⟨t, hlt⟩ then
        ((Y (.inr ⟨t, hlt⟩, C.hold t (C.p ⟨t, hlt⟩)) * rCur t (C.p ⟨t, hlt⟩))⁻¹ *
          Y (.inr ⟨t, hlt⟩, .inr ⟨t, hlt⟩))⁻¹
      else rCur t j)
    else rCur t j

/-- **The right multiplier `R_v`** of a version. -/
noncomputable def verR : Ver n G → Matrix (Fin h) (Fin h) T
  | .inl _ => 1
  | .inr g => C.rCur Y (g + 1) (C.p g)

/-- **The left multiplier `L_e`** of a row block: `(Y_f R_v)⁻¹` along the incoming edge `f`
(the version `old` for an update block, the final version read by an anchor row). -/
noncomputable def rowL : C.RowBlk → Matrix (Fin h) (Fin h) T
  | .inl w => (Y (.inl w, C.hold G (jc w)) * C.rCur Y G (jc w))⁻¹
  | .inr g => (Y (.inr g, C.hold g (C.p g)) * C.rCur Y g (C.p g))⁻¹

/-- The marked perturbation `L_g Y_f R_src` of the update `g`. -/
noncomputable def markM (g : Fin G) : Matrix (Fin h) (Fin h) T :=
  C.rowL Y jc (.inr g) * Y (.inr g, C.hold g (C.c g)) * C.verR Y (C.hold g (C.c g))

/-- The multiplier of the holder after `t ≤ G` steps. -/
theorem verR_hold {t : ℕ} (ht : t ≤ G) (j : Fin n) : C.verR Y (C.hold t j) = C.rCur Y t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have h1 : t < G := ht
    by_cases h2 : j = C.p ⟨t, h1⟩
    · subst h2
      simp only [hold, h1, ↓reduceDIte, ↓reduceIte]
      rfl
    · have e : C.rCur Y (t + 1) j = C.rCur Y t j := by
        simp only [rCur, h1, ↓reduceDIte, h2, ↓reduceIte]
      simp only [hold, h1, ↓reduceDIte, h2, ↓reduceIte, e]
      exact ih (Nat.le_of_lt h1) j

variable {Y} {S : Subring T} (hY : ∀ f, Good S (Y f))
include hY

/-- The right multipliers of the holders are good. -/
theorem rCur_good (t : ℕ) (j : Fin n) : Good S (C.rCur Y t j) := by
  induction t generalizing j with
  | zero => exact good_one
  | succ t ih =>
    simp only [rCur]
    split_ifs
    · exact (((hY _).mul (ih _)).inv.mul (hY _)).inv
    · exact ih j
    · exact ih j

/-- The right multiplier of every version is good. -/
theorem verR_good (v : Ver n G) : Good S (C.verR Y v) := by
  rcases v with j | g
  · exact good_one
  · exact C.rCur_good hY _ _

/-- The left multiplier of every row block is good. -/
theorem rowL_good (e : C.RowBlk) : Good S (C.rowL Y jc e) := by
  rcases e with w | g
  · exact ((hY _).mul (C.rCur_good hY _ _)).inv
  · exact ((hY _).mul (C.rCur_good hY _ _)).inv

/-- **The forest at the version `old`**: `L_g Y_{g,old} R_old = I`. -/
theorem forest_old (g : Fin G) :
    C.rowL Y jc (.inr g) * Y (.inr g, C.hold g (C.p g)) * C.verR Y (C.hold g (C.p g)) = 1 := by
  rw [C.verR_hold Y (Nat.le_of_lt g.2), rowL, Matrix.mul_assoc]
  exact nonsing_inv_mul _ ((hY _).mul (C.rCur_good hY _ _)).2.1

/-- **The forest at the version `new`**: `L_g Y_{g,new} R_new = I`. -/
theorem forest_new (g : Fin G) :
    C.rowL Y jc (.inr g) * Y (.inr g, .inr g) * C.verR Y (.inr g) = 1 := by
  have e : C.verR Y (.inr g) = (C.rowL Y jc (.inr g) * Y (.inr g, .inr g))⁻¹ := by
    simp only [verR, rCur, g.2, ↓reduceDIte, ite_true, rowL]
  rw [e]
  exact mul_nonsing_inv _ ((C.rowL_good jc hY _).mul (hY _)).2.1

/-- **The forest at the anchor rows**: `L_w Y_{w,fin} R_fin = I`. -/
theorem forest_anchor (w : C.InitIdx) :
    C.rowL Y jc (.inl w) * Y (.inl w, C.hold G (jc w)) * C.verR Y (C.hold G (jc w)) = 1 := by
  rw [C.verR_hold Y le_rfl, rowL, Matrix.mul_assoc]
  exact nonsing_inv_mul _ ((hY _).mul (C.rCur_good hY _ _)).2.1

end ColSystem

end Counting
