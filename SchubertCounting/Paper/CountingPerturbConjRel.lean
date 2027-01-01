module

public import SchubertCounting.Paper.CountingPerturbConjDiag
public import SchubertCounting.Paper.CountingPerturbThirdFlagZeta

/-! # The relative diagonal action: integrality and first variation

In relative coordinates the multipliers vary by units with constant term `I_h`. Hence the changes
remain integral, and the additional first variations are the differences `l_c - l_p`. For the
relative diagonal action `diagRel` on a chart:
* `constantCoeff_diagRel`: it has no constant term;
* **`diagRel_split`**: it is the identity `X (inl p)` plus an integral series each of whose terms
  involves a multiplier variable (`InvolvesDiag`), the form used for the pair obstruction
  (`diag_invariant`);
* **`linCoeff_diagRel`**: its first variation is `ξ_j + λ_{c_j} - λ_{p_j}`.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

section Involves

variable {σ τ : Type*}

/-- **Every term involves a multiplier variable** `inr d`. -/
def InvolvesDiag (f : MvPowerSeries (σ ⊕ τ) K) : Prop :=
  ∀ e : σ ⊕ τ →₀ ℕ, coeff e f ≠ 0 → ∃ d, e (Sum.inr d) ≠ 0

/-- Sums of series involving a multiplier variable involve one. -/
theorem involvesDiag_add {f g : MvPowerSeries (σ ⊕ τ) K} (hf : InvolvesDiag f)
    (hg : InvolvesDiag g) : InvolvesDiag (f + g) := fun e he => by
  rw [map_add] at he
  by_cases h1 : coeff e f = 0
  · rw [h1, zero_add] at he; exact hg e he
  · exact hf e h1

/-- Negatives of series involving a multiplier variable involve one. -/
theorem involvesDiag_neg {f : MvPowerSeries (σ ⊕ τ) K} (hf : InvolvesDiag f) :
    InvolvesDiag (-f) := fun e he => hf e (by rwa [map_neg, neg_ne_zero] at he)

/-- Differences of series involving a multiplier variable involve one. -/
theorem involvesDiag_sub {f g : MvPowerSeries (σ ⊕ τ) K} (hf : InvolvesDiag f)
    (hg : InvolvesDiag g) : InvolvesDiag (f - g) := by
  rw [sub_eq_add_neg]; exact involvesDiag_add hf (involvesDiag_neg hg)

/-- Finite sums of series involving a multiplier variable involve one. -/
theorem involvesDiag_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (σ ⊕ τ) K}
    (hf : ∀ i ∈ s, InvolvesDiag (f i)) : InvolvesDiag (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact involvesDiag_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Multiples of series involving a multiplier variable involve one. -/
theorem involvesDiag_mul {f g : MvPowerSeries (σ ⊕ τ) K}
    (h : InvolvesDiag f ∨ InvolvesDiag g) : InvolvesDiag (f * g) := fun e he => by
  classical
  rw [coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
  subst hmem
  rcases h with hf | hg
  · obtain ⟨d, hd⟩ := hf e₁ (left_ne_zero_of_mul hne)
    exact ⟨d, by simp only [add_apply]; omega⟩
  · obtain ⟨d, hd⟩ := hg e₂ (right_ne_zero_of_mul hne)
    exact ⟨d, by simp only [add_apply]; omega⟩

/-- A multiplier variable involves a multiplier variable. -/
theorem involvesDiag_X (d : τ) : InvolvesDiag (X (Sum.inr d) : MvPowerSeries (σ ⊕ τ) K) :=
  fun e he => by
    classical
    rw [coeff_X] at he
    split_ifs at he with h
    · exact ⟨d, by rw [h]; simp⟩
    · exact absurd rfl he

/-- Entries of matrix products with a factor all of whose entries involve a multiplier variable. -/
theorem involvesDiag_matMul {ι κ μ : Type*} [Fintype κ]
    {A : Matrix ι κ (MvPowerSeries (σ ⊕ τ) K)} {B : Matrix κ μ (MvPowerSeries (σ ⊕ τ) K)}
    (h : (∀ i k, InvolvesDiag (A i k)) ∨ ∀ k l, InvolvesDiag (B k l))
    (i : ι) (l : μ) : InvolvesDiag ((A * B) i l) := by
  rw [Matrix.mul_apply]
  refine involvesDiag_sum _ fun k _ => involvesDiag_mul ?_
  rcases h with h | h
  · exact Or.inl (h i k)
  · exact Or.inr (h k l)

end Involves

/-- Entries of a product of matrices with entries in a subring lie in the subring. -/
theorem mul_mem_subring' {R ι κ μ : Type*} [CommRing R] [Fintype κ] (S : Subring R)
    {A : Matrix ι κ R} {B : Matrix κ μ R} (hA : ∀ i k, A i k ∈ S) (hB : ∀ k l, B k l ∈ S)
    (i : ι) (l : μ) : (A * B) i l ∈ S := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => S.mul_mem (hA i k) (hB k l)

variable {a z : Equiv.Perm (Fin n)}

/-- **The multiplier variables** `λ_r`, with entries `inr (r, i, l)`; `Λ_r = I_h + λ_r`. -/
noncomputable def multVar {σ : Type*} (n h : ℕ) (r : Fin n) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (σ ⊕ (Fin n × Fin h × Fin h)) K) :=
  Matrix.of fun i l => X (Sum.inr (r, i, l))

/-- `Λ_r = I_h + λ_r`. -/
theorem multBlk_eq {σ : Type*} (r : Fin n) :
    multBlk (K := K) (σ := σ) n h r = 1 + multVar n h r := rfl

/-- `Λ_p Λ_p⁻¹ = I_h`. -/
theorem multBlk_mul_inverse {σ : Type*} (r : Fin n) :
    multBlk (K := K) (σ := σ) n h r * Ring.inverse (multBlk n h r) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_multBlk r)

/-- **The relative diagonal action minus the identity**:
`Λ_c Ξ_j Λ_p⁻¹ - Ξ_j = λ_c (Ξ_j Λ_p⁻¹) - Ξ_j (λ_p Λ_p⁻¹)`. -/
theorem diagRel_sub_X (p : Fin (paramCount a z) × Fin h × Fin h) :
    diagRel (K := K) a z h p - X (Sum.inl p) =
      (multVar n h (chartRoot a z p.1).1 * (chartBlk (K := K) (paramCount a z) h p.1 *
          Ring.inverse (multBlk n h (chartRoot a z p.1).2)) -
        chartBlk (K := K) (paramCount a z) h p.1 * (multVar n h (chartRoot a z p.1).2 *
          Ring.inverse (multBlk n h (chartRoot a z p.1).2)) :
        Matrix (Fin h) (Fin h) (MvPowerSeries (diagVars a z h) K)) p.2.1 p.2.2 := by
  obtain ⟨j, i, l⟩ := p
  have hX : (X (Sum.inl (j, i, l)) : MvPowerSeries (diagVars a z h) K) =
      (chartBlk (K := K) _ h j - 1 : Matrix (Fin h) (Fin h) _) i l := by
    rw [chartBlk, add_sub_cancel_left, Matrix.of_apply, dite_eq_left j.isLt]
  have hlam : multVar (K := K) (σ := Fin (paramCount a z) × Fin h × Fin h) n h
      (chartRoot a z j).2 * Ring.inverse (multBlk n h (chartRoot a z j).2) =
        1 - Ring.inverse (multBlk n h (chartRoot a z j).2) := by
    rw [← multBlk_mul_inverse (K := K) (σ := Fin (paramCount a z) × Fin h × Fin h) (h := h)
      (chartRoot a z j).2]
    conv_rhs => rw [multBlk_eq (r := (chartRoot a z j).2)]
    rw [add_mul, one_mul, add_sub_cancel_left]
    rfl
  have hM : diagRelBlk (K := K) a z h j - 1 - (chartBlk (K := K) _ h j - 1) =
      multVar n h (chartRoot a z j).1 * (chartBlk (K := K) (paramCount a z) h j *
          Ring.inverse (multBlk n h (chartRoot a z j).2)) -
        chartBlk (K := K) (paramCount a z) h j * (multVar n h (chartRoot a z j).2 *
          Ring.inverse (multBlk n h (chartRoot a z j).2)) := by
    rw [diagRelBlk, dite_eq_left j.isLt, hlam, multBlk_eq (r := (chartRoot a z ⟨j, _⟩).1)]
    noncomm_ring
  rw [diagRel, hX, ← Matrix.sub_apply, hM]

/-- The multiplier variables involve a multiplier variable. -/
theorem involvesDiag_multVar {σ : Type*} (r : Fin n) (i l : Fin h) :
    InvolvesDiag (multVar (K := K) (σ := σ) n h r i l) := involvesDiag_X _

/-- Each term of the relative diagonal action minus the identity involves a multiplier
variable. -/
theorem involvesDiag_diagRel (p : Fin (paramCount a z) × Fin h × Fin h) :
    InvolvesDiag (diagRel (K := K) a z h p - X (Sum.inl p)) := by
  rw [diagRel_sub_X, Matrix.sub_apply]
  exact involvesDiag_sub (involvesDiag_matMul (Or.inl (involvesDiag_multVar _)) _ _)
    (involvesDiag_matMul (Or.inr (involvesDiag_matMul (Or.inl (involvesDiag_multVar _)))) _ _)

/-- **The relative diagonal action is the identity plus terms in the multipliers** (allowing the
multipliers to vary): `diagRel p = X (inl p) + R p` with `R p` integral and each of its terms
involving a multiplier variable. -/
theorem diagRel_split (p : Fin (paramCount a z) × Fin h × Fin h) :
    diagRel (K := K) a z h p - X (Sum.inl p) ∈ intSeries v _ ∧
      InvolvesDiag (diagRel (K := K) a z h p - X (Sum.inl p)) := by
  refine ⟨?_, involvesDiag_diagRel p⟩
  rw [diagRel_sub_X]
  have hm : ∀ r i l, multVar (K := K) (σ := Fin (paramCount a z) × Fin h × Fin h) n h r i l ∈
      intSeries v _ := fun r i l => X_mem_intSeries_of _
  have hRi : ∀ r i l, Ring.inverse (multBlk (K := K)
      (σ := Fin (paramCount a z) × Fin h × Fin h) n h r) i l ∈ intSeries v _ := fun r =>
    inv_blk_mem (fun i l => multBlk_mem r i l) (multBlk_const r)
  exact Subring.sub_mem _ (mul_mem_subring' _ (hm _) (mul_mem_subring' _
    (chartBlk_mem _ _) (hRi _)) _ _) (mul_mem_subring' _ (chartBlk_mem _ _)
      (mul_mem_subring' _ (hm _) (hRi _)) _ _)

/-- A series all of whose terms involve a multiplier variable has no constant term. -/
theorem constantCoeff_of_involvesDiag {σ τ : Type*} {f : MvPowerSeries (σ ⊕ τ) K}
    (hf : InvolvesDiag f) : constantCoeff f = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := hf 0 (by rwa [coeff_zero_eq_constantCoeff_apply])
  exact hd rfl

/-- The relative diagonal action has no constant term. -/
theorem constantCoeff_diagRel (p : Fin (paramCount a z) × Fin h × Fin h) :
    constantCoeff (diagRel (K := K) a z h p) = 0 := by
  have := constantCoeff_of_involvesDiag (involvesDiag_diagRel (K := K) p)
  rwa [map_sub, constantCoeff_X, sub_zero] at this

section Deriv

variable {σ : Type*}

/-- The multiplier variables have no constant term. -/
theorem multVar_const (r : Fin n) :
    (multVar (K := K) (σ := σ) n h r).map constantCoeff = 0 := by
  ext i l
  simp [multVar]

/-- The inverse relative multipliers have constant term `I_h`. -/
theorem inverse_multBlk_const (r : Fin n) :
    (Ring.inverse (multBlk (K := K) (σ := σ) n h r)).map constantCoeff = 1 := by
  have e := map_ringInverse (constantCoeff (σ := σ ⊕ (Fin n × Fin h × Fin h)) (R := K)).mapMatrix
    (isUnit_multBlk (K := K) (σ := σ) (h := h) r)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, multBlk_const, Ring.inverse_one] at e
  exact e

variable {ι κ μ : Type*} [Fintype κ] {τ : Type*}

/-- First variation of a product whose left factor has no constant term. -/
theorem linMap_mul_left (s : τ) {A : Matrix ι κ (MvPowerSeries τ K)} [DecidableEq κ]
    {B : Matrix κ κ (MvPowerSeries τ K)} (hA : A.map constantCoeff = 0)
    (hB : B.map constantCoeff = 1) : (A * B).map (linCoeff s) = A.map (linCoeff s) := by
  rw [linCoeff_matrix_mul, hA, hB, Matrix.zero_mul, zero_add, Matrix.mul_one]

/-- First variation of a product whose left factor has constant term `I`. -/
theorem linMap_mul_right (s : τ) [DecidableEq κ] {A : Matrix κ κ (MvPowerSeries τ K)}
    {B : Matrix κ μ (MvPowerSeries τ K)} (hA : A.map constantCoeff = 1)
    (hB : B.map constantCoeff = 0) : (A * B).map (linCoeff s) = B.map (linCoeff s) := by
  rw [linCoeff_matrix_mul, hA, hB, Matrix.mul_zero, add_zero, Matrix.one_mul]

end Deriv

/-- **The diagonal subspace of a chart**: the infinitesimal diagonal action `(l_c - l_p)` at the
roots `(p, c)` of its shears, for multiplier variations `l`. -/
def diagVec (a z : Equiv.Perm (Fin n)) (h : ℕ) (l : Fin n × Fin h × Fin h → K)
    (p : Fin (paramCount a z) × Fin h × Fin h) : K :=
  l ((chartRoot a z p.1).1, p.2) - l ((chartRoot a z p.1).2, p.2)

/-- **The first variation of the relative diagonal action**: `ξ_j + λ_{c_j} - λ_{p_j}`. -/
theorem linCoeff_diagRel (p : Fin (paramCount a z) × Fin h × Fin h) (s : diagVars a z h) :
    linCoeff s (diagRel (K := K) a z h p) = (if s = Sum.inl p then 1 else 0) +
      ((if s = Sum.inr ((chartRoot a z p.1).1, p.2) then 1 else 0) -
        (if s = Sum.inr ((chartRoot a z p.1).2, p.2) then 1 else 0)) := by
  classical
  have e := diagRel_sub_X (K := K) p
  rw [sub_eq_iff_eq_add'] at e
  have hΞ := chartBlk_const (K := K) (τ := Fin n × Fin h × Fin h) (h := h) (paramCount a z) p.1
  have h1 : ((chartBlk (K := K) (paramCount a z) h p.1 *
      Ring.inverse (multBlk n h (chartRoot a z p.1).2)).map constantCoeff) = 1 := by
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hΞ,
      inverse_multBlk_const, Matrix.one_mul]
  have h0 : ((multVar (K := K) (σ := Fin (paramCount a z) × Fin h × Fin h) n h
      (chartRoot a z p.1).2 * Ring.inverse (multBlk n h (chartRoot a z p.1).2)).map
        constantCoeff) = 0 := by
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      multVar_const, Matrix.zero_mul]
  rw [e, linCoeff_add, linCoeff_X, Matrix.sub_apply, linCoeff_sub,
    ← Matrix.map_apply (f := linCoeff s), ← Matrix.map_apply (f := linCoeff s),
    linMap_mul_left s (multVar_const _) h1, linMap_mul_right s hΞ h0,
    linMap_mul_left s (multVar_const _) (inverse_multBlk_const _)]
  simp only [Matrix.map_apply, multVar, Matrix.of_apply, linCoeff_X]

/-- **The derivative of the relative diagonal action**: the identity on the chart variables, and
on the multiplier variations `l` the diagonal subspace `(l_c - l_p)` (allowing the multipliers to
vary adds only a vector in this last subspace to the first variation). -/
theorem derivMat_diagRel (p : Fin (paramCount a z) × Fin h × Fin h) :
    (∀ p', derivMat (diagRel (K := K) a z h) p (Sum.inl p') = if p = p' then 1 else 0) ∧
      ∀ l : Fin n × Fin h × Fin h → K,
        ∑ t, derivMat (diagRel (K := K) a z h) p (Sum.inr t) * l t = diagVec a z h l p := by
  classical
  refine ⟨fun p' => ?_, fun l => ?_⟩
  · change linCoeff _ _ = _
    rw [linCoeff_diagRel]
    simp [eq_comm]
  · simp only [derivMat]
    change ∑ t, linCoeff _ _ * l t = _
    simp only [linCoeff_diagRel, Sum.inr.injEq, reduceCtorEq, ite_false, zero_add, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, diagVec]

end Counting
