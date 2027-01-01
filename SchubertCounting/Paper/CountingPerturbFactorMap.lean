module

public import SchubertCounting.Paper.CountingPerturbFactor
public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.Paper.CountingChartsSolve
public import SchubertCounting.Paper.CountingPerturbThirdFlagRow

/-! # (4.3), the third flag and prefix solves under ring homomorphisms

The factorization (4.3) `g = U P_{w₀} τ V` is unique (`thirdFlag_factor_unique`), so the
representative `𝓗 = U⁻¹ X` of the third flag is a function `reprH g X` of `g` and `X`, and so are
its observations `obsH O g X` (the blocks of the prefix solves). A ring homomorphism
of the rings of blocks carries (4.3) to (4.3) (`IsFactor.map`), hence commutes with `reprH`
(`reprH_map`) and with observations whose pivot square is invertible (`obsH_map`). Consequently
two ring homomorphisms that agree on `g` and on `X` agree on every such observation
(`obsH_eq_of_map`). This is how the solves respect conjugation, and how the constructions over
rational functions and over power series are compared, in the bound on the prefix fractions.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {Q Q' : Type*} [Ring Q] [Ring Q']

/-- **(4.3) with the factors `U, τ, V`**: `g = U P_{w₀} τ V`, `U, V` upper unitriangular, `τ`
block diagonal with invertible blocks. -/
def IsFactor (g U τ V : Matrix (Fin n) (Fin n) Q) : Prop :=
  IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧ g = U * permBlock Fin.revPerm * τ * V

/-- Ring homomorphisms carry (4.3) to (4.3). -/
theorem IsFactor.map (f : Q →+* Q') {g U τ V : Matrix (Fin n) (Fin n) Q}
    (hf : IsFactor g U τ V) : IsFactor (g.map f) (U.map f) (τ.map f) (V.map f) := by
  obtain ⟨hU, hτ, hV, rfl⟩ := hf
  refine ⟨⟨fun r c h => by simp [hU.1 r c h], fun k => by simp [hU.2 k]⟩,
    ⟨fun r c h => by simp [hτ.1 r c h], fun k => (hτ.2 k).map f⟩,
    ⟨fun r c h => by simp [hV.1 r c h], fun k => by simp [hV.2 k]⟩, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, permBlock_map_hom]

/-- (4.3) is unique. -/
theorem IsFactor.unique {g U τ V U' τ' V' : Matrix (Fin n) (Fin n) Q} (hf : IsFactor g U τ V)
    (hf' : IsFactor g U' τ' V') : U = U' ∧ τ = τ' ∧ V = V' :=
  thirdFlag_factor_unique hf.1 hf'.1 hf.2.1 hf'.2.1 hf.2.2.1 hf'.2.2.1
    (hf.2.2.2.symm.trans hf'.2.2.2)

/-- An upper unitriangular matrix is a unit, with upper unitriangular inverse. -/
theorem IsUpperUni.ringInverse {U : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) :
    IsUpperUni (Ring.inverse U) ∧ Ring.inverse U * U = 1 ∧ U * Ring.inverse U = 1 := by
  obtain ⟨W, hW, hl, hr⟩ := hU.exists_inv_uni
  rw [ring_inverse_eq hr hl]
  exact ⟨hW, hl, hr⟩

/-- An upper unitriangular matrix is a unit. -/
theorem IsUpperUni.isUnit {U : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) : IsUnit U :=
  ⟨⟨U, Ring.inverse U, hU.ringInverse.2.2, hU.ringInverse.2.1⟩, rfl⟩

/-- The ring inverse of a unit square commutes with ring homomorphisms. -/
theorem ringInverse_map (f : Q →+* Q') {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m Q} (hA : IsUnit A) : Ring.inverse (A.map f) = (Ring.inverse A).map f := by
  apply ring_inverse_eq
  · rw [← Matrix.map_mul, Ring.mul_inverse_cancel _ hA, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, Ring.inverse_mul_cancel _ hA, Matrix.map_one _ (map_zero f) (map_one f)]

open Classical in
/-- **The representative `𝓗 = U⁻¹ X` of the third flag**, for the factor `U` of (4.3) of `g`
(`0` when `g` has no factorization (4.3)). -/
noncomputable def reprH (g X : Matrix (Fin n) (Fin n) Q) : Matrix (Fin n) (Fin n) Q :=
  if h : ∃ U τ V, IsFactor g U τ V then Ring.inverse h.choose * X else 0

/-- `reprH g X = U⁻¹ X` for the factor `U` of any factorization (4.3) of `g`. -/
theorem reprH_eq {g U τ V : Matrix (Fin n) (Fin n) Q} (hf : IsFactor g U τ V)
    (X : Matrix (Fin n) (Fin n) Q) : reprH g X = Ring.inverse U * X := by
  rw [reprH]
  split_ifs with h
  · obtain ⟨τ', V', hf'⟩ := h.choose_spec
    rw [(hf'.unique hf).1]
  · exact absurd ⟨U, τ, V, hf⟩ h

/-- **`reprH` commutes with ring homomorphisms.** -/
theorem reprH_map (f : Q →+* Q') {g U τ V : Matrix (Fin n) (Fin n) Q} (hf : IsFactor g U τ V)
    (X : Matrix (Fin n) (Fin n) Q) : (reprH g X).map f = reprH (g.map f) (X.map f) := by
  rw [reprH_eq hf, reprH_eq (hf.map f), Matrix.map_mul, ringInverse_map f hf.1.isUnit]

/-- **Observations commute with ring homomorphisms** (when the pivot square is invertible). -/
theorem observation_map (f : Q →+* Q') (O : ObsData n) {g : Matrix (Fin n) (Fin n) Q}
    (hA : IsUnit (prefixSquare g O.l O.hl O.R)) :
    f (observation O g) = observation O (g.map f) := by
  have e1 : prefixSquare (g.map f) O.l O.hl O.R = (prefixSquare g O.l O.hl O.R).map f := rfl
  have e2 : prefixCols (g.map f) O.l O.hl = (prefixCols g O.l O.hl).map f := rfl
  rw [observation, observation, prefixSolve, prefixSolve, e1, e2, ringInverse_map f hA,
    ← Matrix.map_mul]
  rfl

/-- **An observation of the third flag**: a block of a prefix solve of `𝓗 = U⁻¹ X`. -/
noncomputable def obsH (O : ObsData n) (g X : Matrix (Fin n) (Fin n) Q) : Q :=
  observation O (reprH g X)

/-- **Observations of the third flag commute with ring homomorphisms.** -/
theorem obsH_map (f : Q →+* Q') (O : ObsData n) {g U τ V X : Matrix (Fin n) (Fin n) Q}
    (hf : IsFactor g U τ V) (hA : IsUnit (prefixSquare (reprH g X) O.l O.hl O.R)) :
    f (obsH O g X) = obsH O (g.map f) (X.map f) := by
  rw [obsH, obsH, observation_map f O hA, reprH_map f hf]

/-- **Two ring homomorphisms that agree on `g` and `X` agree on the observations of the third
flag.** -/
theorem obsH_eq_of_map (φ ψ : Q →+* Q') (O : ObsData n) {g U τ V X : Matrix (Fin n) (Fin n) Q}
    (hf : IsFactor g U τ V) (hA : IsUnit (prefixSquare (reprH g X) O.l O.hl O.R))
    (hg : g.map φ = g.map ψ) (hX : X.map φ = X.map ψ) : φ (obsH O g X) = ψ (obsH O g X) := by
  rw [obsH_map φ O hf hA, obsH_map ψ O hf hA, hg, hX]

/-- The pivot square of the image is invertible. -/
theorem isUnit_prefixSquare_map (f : Q →+* Q') {g : Matrix (Fin n) (Fin n) Q} {l : ℕ}
    {hl : l ≤ n} {R : Fin l → Fin n} (hA : IsUnit (prefixSquare g l hl R)) :
    IsUnit (prefixSquare (g.map f) l hl R) :=
  hA.map f.mapMatrix

end Counting
