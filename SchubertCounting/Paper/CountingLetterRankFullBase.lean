module

public import SchubertCounting.Paper.CountingLetterRankFlatRank
public import SchubertCounting.Paper.CountingLetterRankFamily
public import SchubertCounting.Paper.CountingLetterRankRegular

/-! # Full tensor substitutions over the original field

Replace every scalar in an extension-field substitution by its multiplication
matrix over the base field. The repeated substitution is the flattened regular
representation of the original evaluation, so it is full in the same squares.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] {d h : ℕ}

/-- A scalar matrix over the extension field acting on the copies of the base field. -/
def regularSubMatrix (b : Basis (Fin d) k K) (Y : Matrix (Fin h) (Fin h) K) :
    Matrix (Fin (h * d)) (Fin (h * d)) k :=
  reindex finProdFinEquiv finProdFinEquiv fun (p, a) (q, c) => b.repr (Y p q * b c) a

omit [FiniteDimensional k K] in
private theorem regularSubMatrix_apply (b : Basis (Fin d) k K) (Y : Matrix (Fin h) (Fin h) K)
    (p q : Fin h × Fin d) :
    regularSubMatrix b Y (finProdFinEquiv p) (finProdFinEquiv q) =
      b.repr (Y p.1 q.1 * b q.2) p.2 := by
  let e : Fin h × Fin d ≃ Fin (h * d) := finProdFinEquiv
  change b.repr (Y (e.symm (e p)).1 (e.symm (e q)).1 * b (e.symm (e q)).2)
    (e.symm (e p)).2 = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

omit [FiniteDimensional k K] in
private theorem regularSubMatrix_one (b : Basis (Fin d) k K) :
    regularSubMatrix b (1 : Matrix (Fin h) (Fin h) K) = 1 := by
  let e : Fin h × Fin d ≃ Fin (h * d) := finProdFinEquiv
  apply (Matrix.reindex e.symm e.symm).injective
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  change regularSubMatrix b _ (e (p, i)) (e (q, j)) = (1 : Matrix _ _ k) (e (p, i)) (e (q, j))
  rw [regularSubMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq, Prod.ext_iff]
  by_cases hpq : p = q
  · subst q
    simp [Finsupp.single_apply]
  · simp [hpq]

variable {F : Type*} [Fintype F] {r s : ℕ}

omit [FiniteDimensional k K] in
private theorem regularTensor_eq (b : Basis (Fin d) k K)
    (C : F → Matrix (Fin s) (Fin s) (SkewD k r)) (Y : F → Matrix (Fin h) (Fin h) K) :
    let reix : (Fin s × Fin h) × Fin d ≃ Fin s × Fin (h * d) :=
      (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)
    reindex reix reix (flatMat ((secondMat K C Y).map (extensionRegular b))) =
      divisionPencilTensor (RingHom.id _) C
        (fun i => (regularSubMatrix b (Y i)).map (constD k r)) := by
  let reix : (Fin s × Fin h) × Fin d ≃ Fin s × Fin (h * d) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)
  change reindex reix reix _ = _
  apply (Matrix.reindex reix reix).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Matrix.ext fun ⟨⟨p, a⟩, i⟩ ⟨⟨q, c⟩, j⟩ => ?_
  let e : Fin h × Fin d ≃ Fin (h * d) := finProdFinEquiv
  change extensionRegular b (secondMat K C Y (p, a) (q, c)) i j =
    ∑ f, C f p q * constD k r (regularSubMatrix b (Y f) (e (a, i)) (e (c, j)))
  simp only [secondMat, map_sum, map_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [extensionRegular_coeff, Matrix.diagonal_mul, extensionRegular_const]
  exact congrArg (fun x => C f p q * constD k r x)
    (regularSubMatrix_apply b (Y f) (a, i) (c, j)).symm

omit [FiniteDimensional k K] in
/-- A full substitution over the extension remains full after replacing the scalar entries by
their multiplication matrices over the original field. -/
theorem letterAffine_regular (b : Basis (Fin d) k K) {ι : Type*} [Fintype ι]
    (C : Option ι → Matrix (Fin s) (Fin s) (SkewD k r)) (Y : ι → Matrix (Fin h) (Fin h) K)
    (hY : IsUnit (secondMat K C (optLetter Y))) :
    IsUnit (divisionPencilTensor (RingHom.id _) C
      (fun i => (optLetter (fun j => regularSubMatrix b (Y j)) i).map (constD k r))) := by
  let reix : (Fin s × Fin h) × Fin d ≃ Fin s × Fin (h * d) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)
  have hA := isUnit_flatMat_map (extensionRegular b) hY
  have hB := hA.map (Matrix.reindexRingEquiv (SkewD k r) reix).toRingHom
  have he : (fun i => regularSubMatrix b (optLetter Y i)) =
      optLetter (fun j => regularSubMatrix b (Y j)) := by
    funext i
    cases i with
    | none => exact regularSubMatrix_one b
    | some i => rfl
  rw [← he]
  exact (regularTensor_eq b C (optLetter Y)) ▸ hB

end

section Family

variable {k ι κ : Type} [Field k] [Finite k] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] {r : ℕ}

/-- A finite family of full pencils has a simultaneous affine substitution over the original
field, with size at most the square-size bound times the degree of the working extension. -/
theorem exists_letterAffine_family_base (m : κ → ℕ)
    (C : (j : κ) → Option ι → Matrix (Fin (m j)) (Fin (m j)) (SkewD k r))
    (hC : ∀ j, IsUnit (evalDivisionPencil FreeExtension.coeffIncl (C j) FreeExtension.letter)) :
    let N := ∑ j, m j
    ∃ (h : ℕ) (Z : ι → Matrix (Fin h) (Fin h) k),
      0 < h ∧ h ≤ (N + 1) * (Nat.log 2 (max (normRankTrialBound N) ((N + 1) * (N + 1))) + 1) ∧
      ∀ j, IsUnit (divisionPencilTensor (RingHom.id _) (C j)
        (fun i => (optLetter Z i).map (constD k r))) := by
  classical
  obtain ⟨h, K, _, _, _, _, Z, hh, hSize, hDeg, hZ⟩ := exists_letterAffine_family m C hC
  let b := Module.finBasis k K
  refine ⟨h * finrank k K, (fun i => regularSubMatrix b (Z i)), ?_, ?_, ?_⟩
  · exact Nat.mul_pos hh Module.finrank_pos
  · rw [hDeg]
    exact Nat.mul_le_mul_right _ hSize
  · exact fun j => letterAffine_regular b (C j) Z (hZ j)

end Family

end Counting
