module

public import SchubertCounting.Paper.CountingLatticeForest

/-!
# The transformed incidence square

* `blkDiagMul F`: the block diagonal matrix acting by `F u` on the second tensor factor at the rows
  `(u, α, ·)`.
* `incSquare_apply`: the entry of the incidence square `H_ℓ(Y) = ∑_f A_{f,ℓ} ⊗ Y_f` at two
  coordinates is the entry of `H_ℓ` times the entry of `Y_f` for the incidence `f` of the two
  blocks.
* **`transform`**: with the forest multipliers `L_e`, `R_v` (`CountingLatticeForest`),
  `L H_ℓ(Y) R` is the square system on `ℓ × h` blocks whose update `g` reads
  `s_new - s_old + s_src (y_g markM_gᵀ)`: the unmarked perturbations disappear, and only the
  marked one at the second chart parameter `y_g` remains.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {T : Type*} [CommRing T] {ℓ h : ℕ}

section Blk

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `κ × (Fin ℓ × Fin h) ≃ Fin h × (κ × Fin ℓ)`. -/
def blkEquiv (κ : Type*) (ℓ h : ℕ) : κ × Fin ℓ × Fin h ≃ Fin h × (κ × Fin ℓ) :=
  (Equiv.prodAssoc κ (Fin ℓ) (Fin h)).symm.trans (Equiv.prodComm _ _)

/-- The block diagonal matrix acting by `F u` on the second factor at the rows of `u`. -/
def blkDiagMul (F : κ → Matrix (Fin h) (Fin h) T) :
    Matrix (κ × Fin ℓ × Fin h) (κ × Fin ℓ × Fin h) T :=
  (blockDiagonal fun p : κ × Fin ℓ => F p.1).submatrix (blkEquiv κ ℓ h) (blkEquiv κ ℓ h)

omit [Fintype κ] in
/-- The entries of the block diagonal multiplication matrix. -/
theorem blkMul_apply (F : κ → Matrix (Fin h) (Fin h) T) (u u' : κ) (α α' : Fin ℓ)
    (β β' : Fin h) :
    blkDiagMul F (u, α, β) (u', α', β') = if u = u' ∧ α = α' then F u β β' else 0 := by
  simp [blkDiagMul, blkEquiv, blockDiagonal_apply, Prod.ext_iff]

/-- The entries of `L M R` for block diagonal `L`, `R`. -/
theorem blkMul_mul_mul_apply (L R : κ → Matrix (Fin h) (Fin h) T)
    (M : Matrix (κ × Fin ℓ × Fin h) (κ × Fin ℓ × Fin h) T) (u v : κ) (α α' : Fin ℓ)
    (β β' : Fin h) :
    (blkDiagMul (ℓ := ℓ) L * M * blkDiagMul (ℓ := ℓ) R) (u, α, β) (v, α', β') =
      ∑ β₂, (∑ β₁, L u β β₁ * M (u, α, β₁) (v, α', β₂)) * R v β₂ β' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blkMul_apply, ite_and, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `∑∑ L (c Y) R = c (L Y R)`. -/
theorem sum_sum_mul_smul (L Y R : Matrix (Fin h) (Fin h) T) (c : T) (β β' : Fin h) :
    ∑ β₂, (∑ β₁, L β β₁ * (c * Y β₁ β₂)) * R β₂ β' = c * (L * Y * R) β β' := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Blk

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- **The entries of the incidence square**: the entry of `H_ℓ` times the entry of `Y_f` at the
incidence `f` of the two blocks. -/
theorem incSquare_apply
    (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) (Matrix (Fin ℓ) (Fin ℓ) T))
    (Y : C.IncIdx → Matrix (Fin h) (Fin h) T) (p p' : (C.InitIdx ⊕ C.NewIdx) × Fin ℓ × Fin h) :
    C.incSquare H Y p p' =
      H p.1 p'.1 p.2.1 p'.2.1 * Y (C.rowBlk p.1, C.verOf p'.1) p.2.2 p'.2.2 := by
  classical
  rw [incSquare, Finset.sum_eq_single (C.rowBlk p.1, C.verOf p'.1)]
  · simp [incBlock]
  · intro f _ hf
    rw [incBlock, ite_eq_right fun hc => hf (Prod.ext hc.1.symm hc.2.symm)]
    simp
  · simp

variable {Y : C.IncIdx → Matrix (Fin h) (Fin h) T} (jc : C.InitIdx → Fin n) {S : Subring T}
  (hY : ∀ f, Good S (Y f)) (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) T))
  (cy : Fin G → T) (jr : C.InitIdx → Fin n)
include hY

/-- The transformed entry at two blocks `u`, `v`. -/
theorem transform_entry (u v : C.InitIdx ⊕ C.NewIdx) (α α' : Fin ℓ) (β β' : Fin h) :
    C.sq X (fun g => scalar (Fin ℓ) (cy g)) jr jc u v α α' *
        (C.rowL Y jc (C.rowBlk u) * Y (C.rowBlk u, C.verOf v) * C.verR Y (C.verOf v)) β β' =
      C.sq (X.map kronL) (fun g => kronR (cy g • (C.markM Y jc g)ᵀ)) jr jc u v (α, β)
        (α', β') := by
  rcases u with w | ⟨⟨g, i⟩, hi⟩
  · simp only [sq, rowBlk]
    by_cases hv : C.verOf v = C.hold G (jc w)
    · rw [ite_eq_left hv, ite_eq_left hv, hv, C.forest_anchor jc hY w, Matrix.map_apply,
        kronL_apply]
    · rw [ite_eq_right hv, ite_eq_right hv]
      simp
  · simp only [sq, rowBlk]
    by_cases hr : C.rowOf v = i
    · rw [ite_eq_left hr, ite_eq_left hr]
      have h1 : C.hold g (C.p g) ≠ .inr g := C.hold_ne_inr _ le_rfl
      have h2 : C.hold g (C.c g) ≠ .inr g := C.hold_ne_inr _ le_rfl
      have h3 : C.hold g (C.p g) ≠ C.hold g (C.c g) := fun e => C.p_ne g (C.hold_injective g e)
      by_cases hn : C.verOf v = .inr g
      · have a1 : ¬ C.verOf v = C.hold g (C.p g) := by rw [hn]; exact h1.symm
        have a2 : ¬ C.verOf v = C.hold g (C.c g) := by rw [hn]; exact h2.symm
        rw [ite_eq_left hn, ite_eq_right a1, ite_eq_right a2, ite_eq_left hn, ite_eq_right a1,
          ite_eq_right a2, hn,
          C.forest_new jc hY]
        by_cases hα : α = α' <;> by_cases hβ : β = β' <;> simp [hα, hβ, Matrix.one_apply]
      · by_cases ho : C.verOf v = C.hold g (C.p g)
        · have a2 : ¬ C.verOf v = C.hold g (C.c g) := by rw [ho]; exact h3
          rw [ite_eq_right hn, ite_eq_left ho, ite_eq_right a2, ite_eq_right hn, ite_eq_left ho,
            ite_eq_right a2, ho,
            C.forest_old jc hY]
          by_cases hα : α = α' <;> by_cases hβ : β = β' <;> simp [hα, hβ, Matrix.one_apply]
        · by_cases hs : C.verOf v = C.hold g (C.c g)
          · rw [ite_eq_right hn, ite_eq_right ho, ite_eq_left hs, ite_eq_right hn, ite_eq_right ho,
              ite_eq_left hs, hs]
            rw [show C.rowL Y jc (.inr g) * Y (.inr g, C.hold g (C.c g)) *
              C.verR Y (C.hold g (C.c g)) = C.markM Y jc g from rfl]
            by_cases hα : α = α' <;>
              simp [hα, kronR_apply, Matrix.scalar_apply]
          · rw [ite_eq_right hn, ite_eq_right ho, ite_eq_right hs, ite_eq_right hn, ite_eq_right ho,
              ite_eq_right hs]
            simp
    · rw [ite_eq_right hr, ite_eq_right hr]
      simp

/-- **The transformed incidence square**: `L H_ℓ(Y) R` is the square system on `ℓ × h` blocks
with the update `g` reading `s_new - s_old + s_src (y_g markM_gᵀ)`. -/
theorem transform :
    blkDiagMul (fun u => C.rowL Y jc (C.rowBlk u)) *
        C.incSquare (C.sq X (fun g => scalar (Fin ℓ) (cy g)) jr jc) Y *
        blkDiagMul (fun v => C.verR Y (C.verOf v)) =
      flatMat (C.sq (X.map kronL) (fun g => kronR (cy g • (C.markM Y jc g)ᵀ)) jr jc) := by
  ext ⟨u, α, β⟩ ⟨v, α', β'⟩
  rw [blkMul_mul_mul_apply]
  simp only [incSquare_apply]
  rw [sum_sum_mul_smul, C.transform_entry jc hY X cy jr]
  rfl

end ColSystem

end Counting
