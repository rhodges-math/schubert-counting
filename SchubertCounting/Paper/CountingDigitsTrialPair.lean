module

public import SchubertCounting.Paper.CountingDigitsTrialRange

/-!
# The lattice iteration in trial coordinates

For a division ring `D`, incidences `A_f`, initial columns `Σ` and a matrix `Hi` (for the trial
range, `M(Y)⁻¹`) indexed by `Fin s × Fin h`, `genPairR` and `genPairV` are the lattices `R_l`,
`V_l` of the iteration `R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l`,
where `K_{ij}` inserts a column in slice `j`, applies `Hi` and projects to slice `i` (`genSlice`).
Over `𝔻_K` these are RANK's `pairR`, `pairV` (`pairR_eq_genPairR`).

* `image_rSpan_eq`: images of right `𝒪`-spans; `genSlice_conj`: `K_{ij}` after the changes of
  basis to trial coordinates (used in `genPair_conj`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s h : ℕ}

/-- All entries of `M` have order at least `e`: `π^{-e} M` is integral. -/
def IsOrdGe {m n : Type*} (M : Matrix m n (Laur D)) (e : ℤ) : Prop :=
  ∀ i j, IsIntL (piPow (-e) * M i j)

/-- `K_{ij}`: insert a column in slice `j`, apply `Hi`, project to slice `i`. -/
noncomputable def genSlice (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)) (i j : Fin h)
    (x : Fin s → Laur D) : Fin s → Laur D :=
  fun p => (Hi *ᵥ fun q => if q.2 = j then x q.1 else 0) (p, i)

variable {ι : Type*}

/-- The row lattices `R_l` of **the lattice iteration**. -/
noncomputable def genPairR (A : ι → Matrix (Fin s) (Fin s) (Laur D))
    (S : Matrix (Fin s) (Fin s) (Laur D)) (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)) :
    ℕ → Set (Fin s → Laur D)
  | 0 => latOf S
  | l + 1 => rSpan (latOf S ∪
      {y | ∃ f x, x ∈ rSpan {z | ∃ i j w, w ∈ genPairR A S Hi l ∧ z = genSlice Hi i j w} ∧
        y = A f *ᵥ x})

/-- The variable lattices `V_l = ∑_{i,j} K_{ij} R_l` of **the lattice iteration**. -/
noncomputable def genPairV (A : ι → Matrix (Fin s) (Fin s) (Laur D))
    (S : Matrix (Fin s) (Fin s) (Laur D)) (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))
    (l : ℕ) : Set (Fin s → Laur D) :=
  rSpan {z | ∃ i j w, w ∈ genPairR A S Hi l ∧ z = genSlice Hi i j w}

/-- RANK's lattice iteration is `genPairR`, `genPairV` for the data `A_f`, `Σ` over `𝔻_K`. -/
theorem pairR_eq_genPairR {k : Type} [Field k] {r : ℕ} {F : Type}
    (P : OptData k r s F) {K : Type} [Field K] [Algebra k K]
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) (l : ℕ) :
    P.pairR Hi l = genPairR (P.rawMat K) (P.sigmaMat.map (extendL K r)) Hi l ∧
      P.pairV Hi l = genPairV (P.rawMat K) (P.sigmaMat.map (extendL K r)) Hi l := by
  induction l with
  | zero => exact ⟨rfl, by simp only [OptData.pairV, genPairV]; rfl⟩
  | succ l ih =>
    have e : P.pairR Hi (l + 1) = genPairR (P.rawMat K) (P.sigmaMat.map (extendL K r)) Hi (l + 1)
      := by
      simp only [OptData.pairR, genPairR, ih.1]; rfl
    refine ⟨e, ?_⟩
    simp only [OptData.pairV, genPairV, e]; rfl

section Image

variable {m n : Type*} [Fintype n]

/-- **Images of right `𝒪`-spans**: `M (rSpan S) = rSpan (M S)`. -/
theorem image_rSpan_eq (M : Matrix m n (Laur D)) (S : Set (n → Laur D)) :
    (M *ᵥ ·) '' rSpan S = rSpan ((M *ᵥ ·) '' S) := by
  refine (image_mulVec_rSpan_subset M S).antisymm (rSpan_min ⟨⟨0, (isRClosed_rSpan S).1,
    mulVec_zero M⟩, ?_, ?_⟩ (Set.image_mono (subset_rSpan S)))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, (isRClosed_rSpan S).2.1 x hx y hy, mulVec_add M x y⟩
  · rintro _ ⟨x, hx, rfl⟩ o ho
    exact ⟨rMul x o, (isRClosed_rSpan S).2.2 x hx o ho, mulVec_rMul M x o⟩

end Image

/-- Entries of `(G ⊗ I_h) z`. -/
theorem kronId_mulVec_apply (G : Matrix (Fin s) (Fin s) (Laur D)) (z : Fin s × Fin h → Laur D)
    (p : Fin s) (a : Fin h) : (kronId G *ᵥ z) (p, a) = (G *ᵥ fun q => z (q, a)) p := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronId_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `(G ⊗ I_h)` applied to a column inserted in slice `j`. -/
theorem kronId_mulVec_ins (G : Matrix (Fin s) (Fin s) (Laur D)) (y : Fin s → Laur D) (j : Fin h) :
    (kronId G *ᵥ fun q : Fin s × Fin h => if q.2 = j then y q.1 else 0) =
      fun q => if q.2 = j then (G *ᵥ y) q.1 else 0 := by
  funext ⟨p, a⟩
  rw [kronId_mulVec_apply]
  by_cases ha : a = j
  · simp only [ha, ite_true]
  · simp only [ha, ite_false]
    rw [show (fun _ : Fin s => (0 : Laur D)) = 0 from rfl, mulVec_zero]; rfl

/-- `K_{ij}` after the changes of basis. -/
theorem genSlice_conj {SVi SR SRi : Matrix (Fin s) (Fin s) (Laur D)} (hR : SR * SRi = 1)
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)) (i j : Fin h) (x : Fin s → Laur D) :
    genSlice (kronId SVi * Hi * kronId SR) i j (SRi *ᵥ x) = SVi *ᵥ genSlice Hi i j x := by
  funext p
  simp only [genSlice]
  rw [← mulVec_mulVec, ← mulVec_mulVec, kronId_mulVec_ins, mulVec_mulVec x SR SRi, hR, one_mulVec,
    kronId_mulVec_apply]
  rfl

end Counting
