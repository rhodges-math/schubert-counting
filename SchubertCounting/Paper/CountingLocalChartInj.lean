module

public import SchubertCounting.Paper.CountingDifferentialUpperDirs
public import SchubertCounting.Paper.CountingChartsRecoverMain

/-!
# The chart differential is injective modulo `𝔟⁺`

If a chart variation `δ(X(q) P_z)` in right logarithmic directions `ξ` lies in `X(q) P_z 𝔟⁺`,
then `ξ_j = 0` for every parameter `j < ℓ(a) - ℓ(z)` (`chartDiff_eq_zero_of_upper`). Over the
dual numbers the moved chart `X((1 + ε ξ) q) P_z` is then `X(q) P_z (1 + ε β)` with
`1 + ε β ∈ B⁺`, and the recovery of the parameters from the flag (`chartMatrix_recover`) gives
`(1 + ε ξ_j) q_j = q_j`.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- A block matrix over `R` placed in the `ε`-part over `R[ε]`. -/
def epsLift (β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R)) :=
  β.map fun B => (ε : DualNumber R) • liftBlk B

/-- The value of `ε B` is zero. -/
theorem fstBlk_eps_lift (B : Matrix (Fin h) (Fin h) R) :
    fstBlk ((ε : DualNumber R) • liftBlk B) = 0 := by
  ext x y
  simp [fstBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- The `ε`-part of `ε B` is `B`. -/
theorem epsBlk_eps_lift (B : Matrix (Fin h) (Fin h) R) :
    epsBlk ((ε : DualNumber R) • liftBlk B) = B := by
  ext x y
  simp [epsBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- The value of `1 + ε β` is `1`. -/
theorem fstMat_one_add_epsLift (β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    fstMat (1 + epsLift β) = 1 := by
  ext r c : 1
  simp only [fstMat, epsLift, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply]
  have e : fstBlk ((if r = c then 1 else 0) + (ε : DualNumber R) • liftBlk (β r c)) =
      fstBlk (if r = c then 1 else 0) + fstBlk ((ε : DualNumber R) • liftBlk (β r c)) := by
    ext x y; simp [fstBlk]
  rw [e, fstBlk_eps_lift, add_zero]
  split_ifs <;> simp

/-- The `ε`-part of `1 + ε β` is `β`. -/
theorem epsMat_one_add_epsLift (β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    epsMat (1 + epsLift β) = β := by
  ext r c : 1
  simp only [epsMat, epsLift, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply]
  have e : epsBlk ((if r = c then 1 else 0) + (ε : DualNumber R) • liftBlk (β r c)) =
      epsBlk (if r = c then 1 else 0) + epsBlk ((ε : DualNumber R) • liftBlk (β r c)) := by
    ext x y; simp [epsBlk]
  rw [e, epsBlk_eps_lift]
  split_ifs <;> simp

omit [CommRing R] in
/-- Block matrices over `R[ε]` are determined by their value and `ε`-part. -/
theorem mat_ext_dual {A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))}
    (h1 : fstMat A = fstMat B) (h2 : epsMat A = epsMat B) : A = B := by
  ext r c x y
  · exact congrFun (congrFun (congrFun (congrFun h1 r) c) x) y
  · exact congrFun (congrFun (congrFun (congrFun h2 r) c) x) y

/-- `1 + ε β` lies in `B⁺` for `β` upper. -/
theorem inUpperBorel_one_add_epsLift {β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hβ : IsUpper β) : InUpperBorel (1 + epsLift β) := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · simp only [epsLift, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply_ne hrc.ne',
      hβ r c hrc, zero_add]
    rw [show liftBlk (0 : Matrix (Fin h) (Fin h) R) = 0 from Matrix.map_zero _ (map_zero _),
      smul_zero]
  · have e : varyParams (fun _ => (1 : Matrix (Fin h) (Fin h) R)) (fun _ => β k k) 0 =
        (1 + epsLift β) k k := by
      simp only [varyParams, epsLift, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply_eq]
      rw [show liftBlk (1 : Matrix (Fin h) (Fin h) R) = 1 by simp [liftBlk], Matrix.mul_one,
        add_comm]
    rw [← e]
    exact isUnit_varyParams (fun _ => isUnit_one) _ 0

/-- **The chart differential is injective modulo `𝔟⁺`** (tangent form of the recovery of the
parameters): if `δ(X(q) P_z) = X(q) P_z β` with `β` upper and the parameters invertible, then
`ξ_j = 0` for `j < ℓ(a) - ℓ(z)`. -/
theorem chartDiff_eq_zero_of_upper {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q : ℕ → Matrix (Fin h) (Fin h) R}
    (hq : ∀ k, IsUnit (q k)) {ξ : ℕ → Matrix (Fin h) (Fin h) R}
    {β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hβ : IsUpper β)
    (he : chartDiff (insertionWord a) (scanChoices a z) q ξ = chartMatrix a z q * β)
    (j : ℕ) (hj : j < paramCount a z) : ξ j = 0 := by
  set q' := varyParams q ξ
  set x' := varyParams q fun _ => 0
  have hq' : ∀ k, IsUnit (q' k) := isUnit_varyParams hq ξ
  have hx' : ∀ k, IsUnit (x' k) := isUnit_varyParams hq _
  have hb := inUpperBorel_one_add_epsLift hβ
  have hmat : chartMatrix a z q' = chartMatrix a z x' * (1 + epsLift β) := by
    apply mat_ext_dual
    · rw [fstMat_mul, fstMat_one_add_epsLift, Matrix.mul_one]
      exact (fstMat_factorProd _ _ q ξ).trans (fstMat_factorProd _ _ q _).symm
    · rw [epsMat_mul, fstMat_one_add_epsLift, epsMat_one_add_epsLift, Matrix.mul_one]
      change epsMat (factorProd _ _ (varyParams q ξ)) =
        fstMat (factorProd _ _ (varyParams q fun _ => 0)) * β +
          epsMat (factorProd _ _ (varyParams q fun _ => 0))
      rw [epsMat_factorProd, epsMat_factorProd, fstMat_factorProd, chartDiff_zero, add_zero, he]
      rfl
  obtain ⟨O₁, O₂, hO⟩ := chartMatrix_recover
    (Q := Matrix (Fin h) (Fin h) (DualNumber R)) hz j hj
  have e1 := (hO q' hq' 1 inUpperBorel_one).2
  have e2 := (hO x' hx' _ hb).2
  rw [Matrix.mul_one] at e1
  rw [← hmat] at e2
  have e3 : q' j = x' j := e1.trans e2.symm
  have e4 := congrArg epsBlk e3
  rw [epsBlk_varyParams, epsBlk_varyParams, zero_mul] at e4
  obtain ⟨u, hu⟩ := hq j
  calc ξ j = ξ j * q j * ↑u⁻¹ := by rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = 0 := by rw [e4, Matrix.zero_mul]

end Counting
