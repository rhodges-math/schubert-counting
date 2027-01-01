module

public import SchubertCounting.Paper.CountingPerturbConjDeriv
public import SchubertCounting.Paper.CountingPerturbTraceRich

/-! # The varied common flag lies on the new chart

In fact `P_{w₀}` takes `𝓡_{w₀w,w₀u}` to `𝓡_{u,w}` and diagonal multiplication preserves the two
orbits. Over any ring of blocks:
* `inRichardson_rev_mul'`: `P_{w₀}` takes `R_{a,z}` to `R_{w₀z, w₀a}`;
* `inRichardson_diagonal_mul`: a diagonal of units preserves `R_{a,z}`;
* `inRichardson_rotRep_rev`, `inRichardson_rotRep_one`: the varied common flag
  `D P_π X(q B) P_{z₁}` with invertible relative parameters lies in `R_{w₀z₁, w₀a₁}` for
  `π = w₀` (reversal) and in `R_{a₁,z₁}` for `π = 1` (diagonal multiplication).
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Ring

variable {Q : Type*} [Ring Q]

/-- **`P_{w₀} B⁻ F_z = B⁺ F_{w₀z}`**, over any ring. -/
theorem inUpperOrbit_rev_mul {z : Equiv.Perm (Fin n)} {g : Matrix (Fin n) (Fin n) Q}
    (hg : InLowerOrbit z g) : InUpperOrbit (Fin.revPerm * z) (permBlock Fin.revPerm * g) := by
  obtain ⟨X, b, hX, hb, rfl⟩ := hg
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  refine ⟨permBlock Fin.revPerm * X * permBlock Fin.revPerm, b, ⟨fun r c hcr => ?_, fun k => ?_⟩,
    hb, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply]
    exact hX.1 _ _ (Fin.rev_lt_rev.2 hcr)
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, Fin.revPerm_apply, hX.2]
    exact isUnit_one
  · rw [← permBlock_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permBlock Fin.revPerm) (permBlock Fin.revPerm), hPP, Matrix.one_mul]

/-- **`P_{w₀}` takes `R_{a,z}` to `R_{w₀z,w₀a}`**, over any ring. -/
theorem inRichardson_rev_mul' {a z : Equiv.Perm (Fin n)} {g : Matrix (Fin n) (Fin n) Q}
    (hg : InRichardson a z g) :
    InRichardson (Fin.revPerm * z) (Fin.revPerm * a) (permBlock Fin.revPerm * g) :=
  ⟨inUpperOrbit_rev_mul hg.2, inLowerOrbit_rev_mul hg.1⟩

/-- **A diagonal of units preserves `R_{a,z}`**, over any ring. -/
theorem inRichardson_diagonal_mul {a z : Equiv.Perm (Fin n)} {g : Matrix (Fin n) (Fin n) Q}
    {L : Fin n → Q} (hL : ∀ r, IsUnit (L r)) (hg : InRichardson a z g) :
    InRichardson a z (diagonal L * g) := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, e₁⟩, ⟨X, b, hX, hb, e₂⟩⟩ := hg
  refine ⟨⟨diagonal L * b₁, b₂, (inUpperBorel_diagonal_units hL).mul hb₁, hb₂, ?_⟩, ?_⟩
  · rw [e₁]; simp only [Matrix.mul_assoc]
  · have := inLowerOrbit_of_lower_unit (M := diagonal L * X) (fun r c hrc => by
      rw [diagonal_mul, hX.1 r c hrc, mul_zero]) (fun k => by
      rw [diagonal_mul, hX.2, mul_one]; exact hL k) z hb
    rw [e₂]
    simpa only [Matrix.mul_assoc] using this

end Ring

variable {K : Type u} [Field K] {h : ℕ} {σ : Type*}

/-- The scalar diagonal of a rotated chart has invertible entries. -/
theorem isUnit_C_smul_one' {d : K} (hd : d ≠ 0) :
    IsUnit ((C d : MvPowerSeries σ K) • (1 : Matrix (Fin h) (Fin h) (MvPowerSeries σ K))) :=
  isUnit_of_const_smul hd (by
    refine Matrix.ext fun i l => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp)

/-- **The varied common flag under reversal lies in `R_{w₀z₁,w₀a₁}`.** -/
theorem inRichardson_rotRep_rev {a₁ z₁ : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q : ℕ → K} {B : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hqB : ∀ j, IsUnit ((C (q j) : MvPowerSeries σ K) • B j)) :
    InRichardson (Fin.revPerm * z₁) (Fin.revPerm * a₁) (rotRep d Fin.revPerm a₁ z₁ q B) := by
  rw [rotRep, Matrix.mul_assoc]
  exact inRichardson_diagonal_mul (fun r => isUnit_C_smul_one' (hd r))
    (inRichardson_rev_mul' (inRichardson_chartMatrix hz₁ hqB))

/-- **The varied common flag under diagonal multiplication lies in `R_{a₁,z₁}`.** -/
theorem inRichardson_rotRep_one {a₁ z₁ : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q : ℕ → K} {B : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hqB : ∀ j, IsUnit ((C (q j) : MvPowerSeries σ K) • B j)) :
    InRichardson a₁ z₁ (rotRep d 1 a₁ z₁ q B) := by
  rw [rotRep, permBlock_one, Matrix.mul_one]
  exact inRichardson_diagonal_mul (fun r => isUnit_C_smul_one' (hd r))
    (inRichardson_chartMatrix hz₁ hqB)

/-- The relative chart parameters `q_j (I_h + ξ_j)` are invertible for nonzero `q_j`. -/
theorem isUnit_C_smul_relVar {p : ℕ} {q : ℕ → K} (hq : ∀ i, q i ≠ 0) (j : ℕ) :
    IsUnit ((C (q j) : MvPowerSeries (Fin p × Fin h × Fin h) K) • relVar (K := K) p h j) :=
  isUnit_of_const_smul (hq j) (by
    refine Matrix.ext fun i l => ?_
    have := congrFun (congrFun (relVar_const (K := K) p h j) i) l
    simp only [Matrix.map_apply] at this
    simp [this])

end Counting
