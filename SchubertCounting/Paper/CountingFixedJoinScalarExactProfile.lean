module

public import SchubertCounting.Paper.CountingFixedJoinScalarProfile
public import SchubertCounting.Paper.CountingFixedJoinWitnessSplit
public import SchubertCounting.Paper.CountingOrderPriceCentralLaur

/-! # Scalar entry orders and the invertible initial block -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

noncomputable section

variable {D E S α β : Type*} [DivisionRing D] [DivisionRing E] [DivisionRing S]
  [Fintype α] [DecidableEq α]

/-- Infinity denotes the zero block. A finite order gives an invertible coefficient
at that order and vanishing coefficients below it. -/
def ExactScalarProfile (P : Matrix α α (Laur D)) (d : WithTop ℤ) : Prop :=
  (d = ⊤ ∧ P = 0) ∨ ∃ n : ℤ, d = ↑n ∧ IsUnit (laurCoeffMat P n) ∧
    ∀ i j e, e < n → coeffL (P i j) e = 0

/-- A scalar output profile gives an exact profile at the order of the scalar. -/
theorem ScalarOutputProfile.toExact {D₀ E₀ : Type} [DivisionRing D₀] [DivisionRing E₀]
    {f : Laur E₀} {P : Matrix α α (Laur D₀)}
    (h : ScalarOutputProfile f P) : ExactScalarProfile P (ordL f) := by
  rcases h with ⟨rfl, hz⟩ | ⟨hf, hLead, hLower⟩
  · exact Or.inl ⟨by simp [ordL], hz⟩
  refine Or.inr ⟨ordZ f, ordL_of_ne hf, hLead, fun i j e he => ?_⟩
  by_cases hz : P i j = 0
  · simp [hz, coeffL_zero]
  have h := hLower i j
  rw [ordL_of_ne hz, WithTop.coe_le_coe] at h
  exact coeffL_lt_ordZ (he.trans_le h)

/-- Exact profiles are preserved by the regular representation. -/
theorem ExactScalarProfile.regularFlat {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : D →+* Matrix J J E) {P : Matrix α α (Laur D)} {d : WithTop ℤ}
    (h : ExactScalarProfile P d) : ExactScalarProfile (laurRegularFlat ρ P) d := by
  rcases h with ⟨hd, rfl⟩ | ⟨n, hd, hLead, hLower⟩
  · apply Or.inl
    refine ⟨hd, Matrix.ext fun p q => laur_ext fun e => ?_⟩
    simp only [coeff_laurRegularFlat, Matrix.zero_apply, coeffL_zero, map_zero]
  refine Or.inr ⟨n, hd, ?_, ?_⟩
  · have he : laurCoeffMat (laurRegularFlat ρ P) n = flatMat ((laurCoeffMat P n).map ρ) :=
      Matrix.ext fun i j => coeff_laurRegularFlat ρ P i j n
    exact he.symm ▸ isUnit_flatMat_map ρ hLead
  · intro p q e he
    rw [coeff_laurRegularFlat, hLower p.1 q.1 e he, map_zero, Matrix.zero_apply]

/-- Exact profiles are invariant under a ring homomorphism of the coefficients. -/
theorem ExactScalarProfile.map_iff (f : D →+* S) (P : Matrix α α (Laur D)) (d : WithTop ℤ) :
    ExactScalarProfile (P.map (mapL f)) d ↔ ExactScalarProfile P d := by
  have h₀ : P.map (mapL f) = 0 ↔ P = 0 := by
    refine ⟨fun h => Matrix.ext fun i j => (mapL f).injective ?_, ?_⟩
    · have h := congrArg (fun M : Matrix α α (Laur S) => M i j) h
      simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using h
    · rintro rfl
      exact Matrix.map_zero _ (map_zero _)
  have h₁ (n : ℤ) : IsUnit (laurCoeffMat (P.map (mapL f)) n) ↔ IsUnit (laurCoeffMat P n) := by
    have he : laurCoeffMat (P.map (mapL f)) n = (laurCoeffMat P n).map f :=
      Matrix.ext fun i j => coeffL_mapL (P i j) n
    rw [he]
    exact OrderPrice.isUnit_matrix_map_divisionRing f _
  have h₂ (n : ℤ) (i j : α) : coeffL ((P.map (mapL f)) i j) n = 0 ↔ coeffL (P i j) n = 0 := by
    rw [Matrix.map_apply, coeffL_mapL, map_eq_zero_iff _ f.injective]
  simp only [ExactScalarProfile, h₀, h₁, h₂]

/-- Exact profiles are invariant under reindexing. -/
theorem ExactScalarProfile.submatrix_iff [Fintype β] [DecidableEq β] (e : β ≃ α)
    (P : Matrix α α (Laur D)) (d : WithTop ℤ) :
    ExactScalarProfile (P.submatrix e e) d ↔ ExactScalarProfile P d := by
  have h₀ : P.submatrix e e = 0 ↔ P = 0 := by
    refine ⟨fun h => Matrix.ext fun i j => ?_, fun h => h.symm ▸ rfl⟩
    have hp := congrArg (fun M : Matrix β β (Laur D) => M (e.symm i) (e.symm j)) h
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] using hp
  have h₁ (n : ℤ) : IsUnit (laurCoeffMat (P.submatrix e e) n) ↔ IsUnit (laurCoeffMat P n) :=
    by
      change IsUnit ((Matrix.reindexRingEquiv D e.symm) (laurCoeffMat P n)) ↔ _
      exact MulEquiv.isUnit_map (Matrix.reindexRingEquiv D e.symm)
  have h₂ (n : ℤ) : (∀ i j : β, ∀ k < n, coeffL (P (e i) (e j)) k = 0) ↔
      ∀ i j : α, ∀ k < n, coeffL (P i j) k = 0 := by
    constructor
    · intro h i j k hk
      simpa only [Equiv.apply_symm_apply] using h (e.symm i) (e.symm j) k hk
    · exact fun h i j => h (e i) (e j)
  simp only [ExactScalarProfile, h₀, h₁, Matrix.submatrix_apply, h₂]

/-- In positive block dimension the finite order specified by the initial matrix
is exactly the least entry order. -/
theorem ExactScalarProfile.min_eq [Nonempty α] {P : Matrix α α (Laur D)}
    {d : WithTop ℤ} (h : ExactScalarProfile P d) :
    (Finset.univ.inf fun ij : α × α => ordL (P ij.1 ij.2)) = d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, rfl, hLead, hLower⟩
  · simp [ordL]
  have hn : laurCoeffMat P n ≠ 0 := fun h => not_isUnit_zero (h ▸ hLead)
  obtain ⟨i, j, hij⟩ : ∃ i j, coeffL (P i j) n ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  have hEntry : P i j ≠ 0 := fun hz => hij (by rw [hz, coeffL_zero])
  have hOrd : ordL (P i j) = ↑n := by rw [ordL_of_ne hEntry, ordZ_eq (hLower i j) hij]
  refine le_antisymm ((Finset.inf_le (f := fun ij : α × α => ordL (P ij.1 ij.2))
    (Finset.mem_univ (i, j))).trans_eq hOrd) (Finset.le_inf_iff.mpr ?_)
  rintro ⟨p, q⟩ _
  by_cases hz : P p q = 0
  · simp [hz, ordL]
  rw [ordL_of_ne hz, WithTop.coe_le_coe]
  exact le_of_not_gt fun h => coeffL_ordZ hz (hLower p q _ h)

end

end Counting.FixedJoin
