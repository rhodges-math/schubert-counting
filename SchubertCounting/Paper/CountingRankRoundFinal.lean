module

public import SchubertCounting.Paper.CountingRankRoundMain

/-!
# Rounding the rank, the proof

Express each given `Y_i` in this basis. Change the scalar coefficients one at a time from `L` to
`K` while preserving rank greater than `(t-1)h`. Restore the indeterminate `z` in `Z`. At
`z = 1` the rank exceeds `(t-1)h`, so over `𝔻_L(z)` the rank is at least `th`. Test each
candidate at `rh+1` values of `z` in `K`. Finally change the individual entries of the `Y_i`
from `L` to `K`, one at a time, preserving this square by the same specialization bound.

* `exists_cycV1_form`: the substitution in the cyclic form `V₁(c_i)` over `L`, with rank `≥ s`;
* `exists_round`: **rounding**: rank `> (t-1)h` at size `h` gives a substitution of size `h` over
  `K` with an invertible square on at least `t` whole block rows and block columns. The
  invertible square of whole blocks over the cyclic division algebra is taken at once
  from a rank factorization (`exists_block_square`) instead of being grown one block at a time.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {K : Type*} [Field K] [Fintype K] {r : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
  {n : ℕ} {L : Type*} [Field L] [Algebra K L] {m : ℕ} (σ : L ≃ₐ[K] L)

/-- Expansion of a family of matrices in the elementary matrices of each member. -/
theorem eq_sum_single_fam {R : Type*} [Semiring R] {F ι : Type*} [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (Y : F → Matrix ι ι R) :
    Y = fun i => ∑ ω : F × ι × ι, Y ω.1 ω.2.1 ω.2.2 •
      (if i = ω.1 then Matrix.single ω.2.1 ω.2.2 (1 : R) else 0) := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun i' _ hi' =>
    Finset.sum_eq_zero fun ab _ => by simp [Ne.symm hi']) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  exact Matrix.matrix_eq_sum_single (Y i)

omit [Fintype K] in
/-- `∑_{j,l} d_{jl} V₁(b_l e_j) = V₁(∑_l d_{jl} b_l)` for coefficients `d_{jl}` in `K`. -/
theorem cycV1_sum_smul (b : Fin (m + 1) → L) (d : Fin (m + 1) → Fin (m + 1) → K) :
    ∑ j, ∑ l, algebraMap K L (d j l) • cycV1 σ (Pi.single j (b l)) =
      cycV1 σ (fun j => ∑ l, d j l • b l) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cycV1]
  rw [Finset.sum_eq_single (p - q) (fun j _ hj => Finset.sum_eq_zero fun l _ => by
    simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes]

/-- **The substitution in cyclic form**, coefficients in `K`. -/
theorem exists_cycV1_form (hfin : finrank K L = m + 1) (hσ : orderOf σ = m + 1)
    (C : F → Matrix (Fin n) (Fin n) (SkewD K r)) (Y : F → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {s : ℕ} (hK : n * (m + 1) < Fintype.card K) (hs : s ≤ rightRank (tensMat C Y)) :
    ∃ c : F → Fin (m + 1) → L, s ≤ rightRank (tensMat (extC L C) fun i => cycV1 σ (c i)) := by
  classical
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let b : Basis (Fin (m + 1)) K L := Module.finBasisOfFinrankEq K L hfin
  let T : Finset L := Finset.univ.image (algebraMap K L)
  have hT : T.card = Fintype.card K :=
    Finset.card_image_of_injective _ (algebraMap K L).injective
  have hsle : s ≤ n * (m + 1) := hs.trans ((rightRank_le_card _).trans (by simp))
  choose lam hlam using fun i => exists_cycV1_coords σ hσ b ((Y i).map (algebraMap K L))
  let Yω : F × Fin (m + 1) × Fin (m + 1) → F → Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
    fun ω i => if i = ω.1 then cycV1 σ (Pi.single ω.2.1 (b ω.2.2)) else 0
  have hY : (fun i => (Y i).map (algebraMap K L)) =
      fun i => ∑ ω, lam ω.1 ω.2.1 ω.2.2 • Yω ω i := by
    funext i
    rw [hlam i, Fintype.sum_prod_type (fun ω => lam ω.1 ω.2.1 ω.2.2 • Yω ω i),
      Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun ab _ => by
        simp [Yω, Ne.symm hi']) (fun h => absurd (Finset.mem_univ _) h),
      Fintype.sum_prod_type]
    simp [Yω]
  have h1 : s ≤ rightRank ((tensMat (extC L C) fun i =>
      ∑ ω, lam ω.1 ω.2.1 ω.2.2 • Yω ω i).submatrix id id) := by
    rw [Matrix.submatrix_id_id, ← hY, tensMat_extC, rightRank_map_ringHom]
    exact hs
  obtain ⟨β, hβ, h2⟩ := exists_moved (extC L C) Yω (fun ω => lam ω.1 ω.2.1 ω.2.2) id id T
    (by omega) h1
  choose β' _ hβ' using fun ω => Finset.mem_image.mp (hβ ω)
  refine ⟨fun i j => ∑ l, β' (i, j, l) • b l, ?_⟩
  have hc : (fun i => ∑ ω, β ω • Yω ω i) =
      fun i => cycV1 σ (fun j => ∑ l, β' (i, j, l) • b l) := by
    funext i
    rw [Fintype.sum_prod_type (fun ω => β ω • Yω ω i),
      Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun ab _ => by
        simp [Yω, Ne.symm hi']) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Fintype.sum_prod_type]
    simp only [Yω, ite_true, ← hβ']
    exact cycV1_sum_smul σ b (fun j l => β' (i, j, l))
  rw [Matrix.submatrix_id_id, hc] at h2
  exact h2

/-- **Rounding the rank.** -/
theorem exists_round (hfin : finrank K L = m + 1) (hσ : orderOf σ = m + 1)
    (C : F → Matrix (Fin n) (Fin n) (SkewD K r)) (Y : F → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {t : ℕ} (hK : n * (m + 1) < Fintype.card K)
    (hY : (t - 1) * (m + 1) < rightRank (tensMat C Y)) :
    ∃ Y' : F → Matrix (Fin (m + 1)) (Fin (m + 1)) K, HasBlocks (tensMat C Y') t := by
  classical
  have hσ1 : σ ^ (m + 1) = 1 := hσ ▸ pow_orderOf_eq_one σ
  obtain ⟨c, hc⟩ := exists_cycV1_form σ hfin hσ C Y hK (s := (t - 1) * (m + 1) + 1) hY
  obtain ⟨P₀, hP₀⟩ : ∃ P, P = tensMat (extC L C) fun i => cycVlow σ (c i) := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = tensMat (extC L C) fun i => cycVup σ (c i) := ⟨_, rfl⟩
  have h5 : (t - 1) * (m + 1) + 1 ≤ rightRank (affZ P₀ P₁) := by
    refine le_rank_affZ P₀ P₁ (1 : L) ?_
    rw [hP₀, hP₁, ← tensMat_add_smul]
    simpa only [one_smul, cycVlow_add_cycVup] using hc
  obtain ⟨ρ, R, Sc, hle, hunit⟩ :=
    exists_block_square (cycS (cycRho r σ)).subtype (cycBlocks σ hσ1 C c)
  rw [flatMat_cycBlocks, ← hP₀, ← hP₁] at hle hunit
  have heq : (affZ P₀ P₁).submatrix (Prod.map R id) (Prod.map Sc id) =
      affZ (P₀.submatrix (Prod.map R id) (Prod.map Sc id))
        (P₁.submatrix (Prod.map R id) (Prod.map Sc id)) := rfl
  rw [heq] at hunit
  have hsq : ρ * (m + 1) ≤ rightRank (affZ (P₀.submatrix (Prod.map R id) (Prod.map Sc id))
      (P₁.submatrix (Prod.map R id) (Prod.map Sc id))) := by
    have := card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp hunit)
    simpa [Fintype.card_prod] using this
  have hρn : ρ * (m + 1) ≤ n * (m + 1) := by
    refine hsq.trans ?_
    rw [← heq]
    exact (rightRank_submatrix_le _ _ _).trans ((rightRank_le_card _).trans (by simp))
  have ht : t ≤ ρ := by
    have h' : (t - 1) * (m + 1) < ρ * (m + 1) := by
      simp only [Fintype.card_fin] at hle
      omega
    have := Nat.lt_of_mul_lt_mul_right h'
    omega
  let T : Finset L := Finset.univ.image (algebraMap K L)
  have hT : T.card = Fintype.card K :=
    Finset.card_image_of_injective _ (algebraMap K L).injective
  obtain ⟨α, -, hα⟩ := exists_good_scalar _ _ hsq T (by omega)
  have e : P₀.submatrix (Prod.map R id) (Prod.map Sc id) +
      α • P₁.submatrix (Prod.map R id) (Prod.map Sc id) =
      (P₀ + α • P₁).submatrix (Prod.map R id) (Prod.map Sc id) := rfl
  rw [e, hP₀, hP₁, ← tensMat_add_smul,
    eq_sum_single_fam (fun i => cycVlow σ (c i) + α • cycVup σ (c i))] at hα
  obtain ⟨β, hβ, h8⟩ := exists_moved (extC L C) _ _ (Prod.map R id) (Prod.map Sc id) T
    (by omega) hα
  choose β' _ hβ' using fun ω => Finset.mem_image.mp (hβ ω)
  refine ⟨fun i => Matrix.of fun a b => β' (i, a, b), ρ, R, Sc, ht,
    ker_of_card_le_rightRank _ ?_⟩
  have hY₃ : (fun i => ∑ ω : F × Fin (m + 1) × Fin (m + 1), β ω •
      (if i = ω.1 then Matrix.single ω.2.1 ω.2.2 (1 : L) else 0)) =
      fun i => (Matrix.of fun a b => β' (i, a, b)).map (algebraMap K L) := by
    rw [eq_sum_single_fam (fun i => (Matrix.of fun a b => β' (i, a, b)).map (algebraMap K L))]
    simp only [Matrix.map_apply, Matrix.of_apply, hβ']
  rw [hY₃, tensMat_extC, Matrix.submatrix_map, rightRank_map_ringHom] at h8
  simpa [Fintype.card_prod] using h8

end Counting
