module

public import SchubertCounting.Paper.CountingPerturbCompareObs
public import SchubertCounting.Paper.CountingPerturbCyclicLin
public import SchubertCounting.Paper.CountingPerturbThirdFlagObs
public import SchubertCounting.Paper.CountingIndependenceMap

/-! # Relative observations of a rotated chart (flag changes)

Implement each solve in the old product of shears as an update square. The enlarged square
satisfies the hypotheses of the block matching rule, so each relative observation has integral
Taylor coefficients and constant term `I_h`. The old flag is
`D P_π X(q̃) P_z` with parameters `q̃_j = q_j B_j`, the scalar centers `q_j` of independent values
and integral relative blocks `B_j` of constant term `I_h`, and the diagonal multipliers `D` held at
their scalar centers (`rotRep`). **`obs_rot_rel`**: every observation whose prefix square is
invertible at the center has an invertible prefix square, constant term `o I_h`, and, when `o ≠ 0`,
integral Taylor coefficients after division by `o`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

namespace UpdSystem

variable {n m ℓ k : ℕ} (U : UpdSystem n m ℓ k) {Q Q' : Type*} [Ring Q] [Ring Q'] (f : Q →+* Q')

/-- The update square is carried by ring homomorphisms. -/
theorem square_map (q : Fin m → Q) : (U.square q).map f = U.square fun t => f (q t) := by
  ext x y
  simp only [Matrix.map_apply, square]
  cases U.entry x y <;> simp [UEntry.eval]

/-- Shears are carried by ring homomorphisms. -/
theorem shear_map' (i j : Fin n) (x : Q) : (shear i j x).map f = shear i j (f x) := by
  ext r c
  simp only [Matrix.map_apply, shear, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- The states are carried by ring homomorphisms. -/
theorem state_map (q : Fin m → Q) (t : ℕ) :
    (U.state q t).map f = U.state (fun t => f (q t)) t := by
  have hp : ∀ t, (U.prodTo q t).map f = U.prodTo (fun t => f (q t)) t := by
    intro t
    induction t with
    | zero => exact Matrix.map_one f (map_zero f) (map_one f)
    | succ t ih =>
      rw [prodTo, prodTo, Matrix.map_mul, ih]
      split_ifs
      · rw [shear_map']
      · rw [Matrix.map_one f (map_zero f) (map_one f)]
  have hpl : (U.placeMat : Matrix (Fin n) (Fin ℓ) Q).map f = U.placeMat := by
    ext r j
    simp only [Matrix.map_apply, placeMat]
    split_ifs <;> simp
  rw [state, state, Matrix.map_mul, hp, hpl]

/-- The pivot minor is carried by ring homomorphisms. -/
theorem pivMinor_map (q : Fin m → Q) :
    (U.pivMinor q).map f = U.pivMinor fun t => f (q t) := by
  ext i j
  simp only [Matrix.map_apply, pivMinor]
  rw [← U.state_map f q m]
  rfl

/-- **The scalar update square and the prefix minor have the same determinant** (the case
`h = 1` of `det_flat_square`). -/
theorem det_square_scalar {K : Type*} [Field K] (q : Fin m → K) :
    (U.square q).det = (U.pivMinor q).det := by
  set f : K →+* Matrix (Fin 1) (Fin 1) K := Matrix.scalar (Fin 1)
  have h1 := U.det_flat_square (R := K) (h := 1) fun t => f (q t)
  rw [← square_map, ← pivMinor_map] at h1
  have e : ∀ {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α K),
      (flatBlk (X.map f)).det = X.det := by
    intro α _ _ X
    have : flatBlk (X.map f) =
        X.submatrix (Equiv.uniqueProd α (Fin 1)) (Equiv.uniqueProd α (Fin 1)) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      fin_cases i; fin_cases j
      simp [flatBlk, f]
    rw [this, det_submatrix_equiv_self]
  rw [e, e] at h1
  exact h1

end UpdSystem

/-- Independent values stay independent under reindexing. -/
theorem indepVals_comp_equiv {Γ₀ κ κ' : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
    [Fintype κ] [Fintype κ'] {w : κ → Γ₀} (hw : IndepVals w) (e : κ' ≃ κ) :
    IndepVals (w ∘ e) := by
  intro E E' hE
  have hs : ∀ F : κ' → ℕ, ∑ k, (F ∘ e.symm) k • w k = ∑ k', F k' • (w ∘ e) k' := fun F => by
    rw [← e.sum_comp]
    simp
  have := hw (E ∘ e.symm) (E' ∘ e.symm) (by rw [hs, hs]; exact hE)
  funext x
  simpa using congrFun this (e x)

/-- A diagonal matrix of units is a unit. -/
theorem isUnit_diagonal_of {Q ι : Type*} [Ring Q] [Fintype ι] [DecidableEq ι] {d : ι → Q}
    (hd : ∀ i, IsUnit (d i)) : IsUnit (diagonal d) :=
  ⟨⟨diagonal d, diagonal fun i => Ring.inverse (d i),
    by rw [diagonal_mul_diagonal, ← diagonal_one]
       exact congrArg diagonal (funext fun i => Ring.mul_inverse_cancel _ (hd i)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]
       exact congrArg diagonal (funext fun i => Ring.inverse_mul_cancel _ (hd i))⟩, rfl⟩

/-- A square of blocks whose flattening has a unit determinant is a unit. -/
theorem isUnit_of_flatBlk {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α] {h : ℕ}
    (A : Matrix α α (Matrix (Fin h) (Fin h) R)) (hA : IsUnit (flatBlk A).det) : IsUnit A :=
  ⟨⟨A, unflatBlk (flatBlk A)⁻¹,
    flatBlk_injective (by rw [flatBlk_mul, flatBlk_unflatBlk, mul_nonsing_inv _ hA, flatBlk_one]),
    unflatBlk_inv_mul A hA⟩, rfl⟩

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

local notation "Blk" => Matrix (Fin h) (Fin h) (MvPowerSeries σ K)

/-- The scalar block `c I_h`. -/
theorem isUnit_C_smul_one {c : K} (hc : c ≠ 0) : IsUnit ((C c : MvPowerSeries σ K) • (1 : Blk)) :=
  ⟨⟨_, (C c⁻¹ : MvPowerSeries σ K) • (1 : Blk),
    by rw [smul_mul_smul, Matrix.one_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, one_smul],
    by rw [smul_mul_smul, Matrix.one_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]⟩, rfl⟩

/-- The ring inverse of a scalar block. -/
theorem ringInverse_C_smul_one {c : K} (hc : c ≠ 0) :
    Ring.inverse ((C c : MvPowerSeries σ K) • (1 : Blk)) = (C c⁻¹ : MvPowerSeries σ K) • 1 :=
  ring_inverse_eq
    (by rw [smul_mul_smul, Matrix.one_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, one_smul])
    (by rw [smul_mul_smul, Matrix.one_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul])

/-- **The rotated representative of a varied chart**: `D P_π X(q̃) P_z` with `q̃_j = q_j B_j` and
the diagonal multipliers `D = diag(d)` held at their scalar centers. -/
noncomputable def rotRep (d : Fin n → K) (π a z : Equiv.Perm (Fin n)) (q : ℕ → K)
    (B : ℕ → Blk) : Matrix (Fin n) (Fin n) Blk :=
  diagonal (fun r => (C (d r) : MvPowerSeries σ K) • (1 : Blk)) * permBlock π *
    chartMatrix a z fun j => (C (q j) : MvPowerSeries σ K) • B j

/-- **The relative observations of a rotated chart**. If the parameter
values of the chart for `(a, z)` are independent and the prefix square of an observation `O` is
invertible at the scalar center `D P_π X(q) P_z`, then at `D P_π X(q̃) P_z` the prefix square is
invertible, the observed block has constant term `o I_h`, and for `o ≠ 0` its quotient by `o` has
integral Taylor coefficients. -/
theorem obs_rot_rel {a z π : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {d : Fin n → K} (hd : ∀ r, d r ≠ 0) {q : ℕ → K}
    (hw : IndepVals fun j : Fin (paramCount a z) => v (q j)) (O : ObsData n)
    (hsq : IsUnit (prefixSquare (diagonal d * permBlock π * chartMatrix a z q) O.l O.hl O.R))
    {B : ℕ → Blk} (hB : ∀ j a b, B j a b ∈ intSeries v σ)
    (hB0 : ∀ j, (B j).map constantCoeff = 1) :
    IsUnit (prefixSquare (rotRep d π a z q B) O.l O.hl O.R) ∧
      ∃ o : K, (observation O (rotRep d π a z q B)).map constantCoeff = o • 1 ∧
        (o ≠ 0 → ∀ i l, C o⁻¹ * observation O (rotRep d π a z q B) i l ∈ intSeries v σ) := by
  set m := (chartPairs a z).length
  set U := obsSys a z π O
  set qU : Fin m → K := revPar q
  set BU : Fin m → Blk := revPar B
  have hBU : ∀ t i l, BU t i l ∈ intSeries v σ := fun t => hB _
  have hBU0 : ∀ t, (BU t).map constantCoeff = 1 := fun t => hB0 _
  have hpar : (revPar fun j => (C (q j) : MvPowerSeries σ K) • B j : Fin m → Blk) =
      UpdSystem.pertPar qU BU := rfl
  obtain ⟨hP0, -⟩ := observation_rot (Q := K) hz (fun r => isUnit_iff_ne_zero.2 (hd r)) O q hsq
  have hdet : (U.square qU).det ≠ 0 := by
    rw [U.det_square_scalar]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hP0).ne_zero
  have hw' : IndepVals fun t => v (qU t) := by
    have e : (fun t => v (qU t)) = (fun j : Fin (paramCount a z) => v (q j)) ∘
        (Fin.revPerm.trans (finCongr (length_chartPairs a z))) := by
      funext t
      simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
        Fin.val_cast, Fin.val_rev, qU, revPar]
      congr 2
      omega
    rw [e]
    exact indepVals_comp_equiv hw _
  obtain ⟨σ₀, hσ₀⟩ := U.isUniqueLeast_upd hw' hdet
  obtain ⟨w, -, hw1⟩ := exists_det_blockPert hσ₀ (U.pertBlk_mem hBU) (U.pertBlk_const hBU0)
  have hblk : IsUnit (blockPert (U.square qU) (U.pertBlk BU)).det := IsUnit.of_mul_eq_one _ hw1
  have hY : IsUnit (flatBlk (U.pivMinor (UpdSystem.pertPar qU BU))).det := by
    rw [← U.det_flat_square, U.flatBlk_square_pert]
    exact hblk
  have hdB : ∀ r, IsUnit ((C (d r) : MvPowerSeries σ K) • (1 : Blk)) :=
    fun r => isUnit_C_smul_one (hd r)
  have hsq' : IsUnit (prefixSquare (rotRep d π a z q B) O.l O.hl O.R) := by
    rw [rotRep, prefixSquare_rot hz, hpar]
    exact (isUnit_diagonal_of fun i => hdB _).mul (isUnit_of_flatBlk _ hY)
  refine ⟨hsq', ?_⟩
  obtain ⟨-, hobs⟩ := observation_rot (Q := Blk) hz hdB O _ hsq'
  rw [hpar, ringInverse_eq_unflat _ hY, ringInverse_C_smul_one (hd _)] at hobs
  set s := (U.square qU)⁻¹ (.inr (.inr 0)) (.inr (.inl O.col))
  have hent : ∀ i l, observation O (rotRep d π a z q B) i l =
      C (d O.row * (d (O.R O.col))⁻¹) * (blockPert (U.square qU) (U.pertBlk BU))⁻¹
        (i, .inr (.inr 0)) (l, .inr (.inl O.col)) := by
    intro i l
    rw [rotRep, hobs, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_mul,
      ← U.flatBlk_square_pert, U.inv_flat_square_obs _ hY]
    congr 1
    · rw [mul_comm]
    have e := congrFun (congrFun (flatBlk_mul (U.obsRows (UpdSystem.pertPar qU BU))
      (unflatBlk (flatBlk (U.pivMinor (UpdSystem.pertPar qU BU)))⁻¹)) (i, 0)) (l, O.col)
    rw [flatBlk_unflatBlk] at e
    exact e
  refine ⟨d O.row * s * (d (O.R O.col))⁻¹, ?_, fun ho i l => ?_⟩
  · ext i l
    rw [Matrix.map_apply, hent, map_mul, constantCoeff_C,
      constantCoeff_inv_blockPert hdet (U.pertBlk_const hBU0) hblk, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · have hs : s ≠ 0 := fun h0 => ho (by rw [h0, mul_zero, zero_mul])
    have hint := (U.obs_pert hw' hdet hBU hBU0 i l 0 O.col).2 hs
    rw [← U.inv_flat_square_obs _ hY, U.flatBlk_square_pert] at hint
    rw [hent, ← mul_assoc, ← map_mul]
    convert hint using 2
    congr 1
    field_simp [hd O.row, hd (O.R O.col)]
    exact (div_self hs).symm

end Counting
