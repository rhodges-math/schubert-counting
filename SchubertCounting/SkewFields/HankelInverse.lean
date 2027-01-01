module

public import SchubertCounting.SkewFields.HankelDelete
public import SchubertCounting.SkewFields.Hankel

/-! # The Hankel rank of the entries of an inverse

Let `Q = Q_ε + ∑_ℓ Q_ℓ [ℓ]` be an invertible square of size `P` over `k((G))`, with coefficient
matrices over the central field `K₀` (given by `C : SkewFields.CentralCoeffs P k K₀`). Consider
the space of columns `f` for which `Q f` is supported, in the free group coordinate, on the empty
word and the single letters. It is stable under each `J_ℓ` (`SkewFields.freeSupp_mulVec_deleteCol`)
by the deletion identity, and every column `f` in it has the form `Q⁻¹ t` with `t` determined by
`(1 + |𝒜|) P` central coefficients (`SkewFields.eq_sum_letterElt`). The Hankel column at a
suffix `s` of an entry of `Q⁻¹` is the coefficient function of a column obtained by deleting the
letters of `s`, so all columns lie in a span of `(1 + |𝒜|) P` functions, and so does the row
space (`SkewFields.hankelRank_inv_le`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function Matrix

variable {ι : Type*} [DecidableEq ι]
  {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {P : FreeProj ι G} {k K : Type*} [Field k] [Field K] (C : CentralCoeffs P k K)

/-- The commutator of `J_ℓ` with left multiplication by an affine expression in the letters is
supported over `{ε} ∪ 𝒜`. -/
theorem freeSupp_deleteLast_affine_mul [Fintype ι] (ℓ : ι × Bool) (c₀ : K) (c : ι × Bool → K)
    (h : MNSeries G k) :
    FreeSupp P (letterSet ι)
      (deleteLast P ℓ ((C.emb c₀ + ∑ b, C.emb (c b) * MNSeries.of (P.letter b)) * h) -
        (C.emb c₀ + ∑ b, C.emb (c b) * MNSeries.of (P.letter b)) * deleteLast P ℓ h) := by
  have e : deleteLast P ℓ ((C.emb c₀ + ∑ b, C.emb (c b) * MNSeries.of (P.letter b)) * h) -
      (C.emb c₀ + ∑ b, C.emb (c b) * MNSeries.of (P.letter b)) * deleteLast P ℓ h =
      ∑ b, C.emb (c b) * (deleteLast P ℓ (MNSeries.of (P.letter b) * h) -
        MNSeries.of (P.letter b) * deleteLast P ℓ h) := by
    simp only [add_mul, Finset.sum_mul, deleteLast_add, deleteLast_sum, mul_assoc,
      deleteLast_central_mul ℓ (C.isCentral_emb _), mul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact freeSupp_sum _ fun b _ =>
    FreeSupp.central_mul (C.isCentral_emb _) (freeSupp_deleteLast_letter_mul ℓ b h)

variable {m : Type*} [Fintype m]

variable (P) in
/-- `J_ℓ` applied to a column entry by entry. -/
def deleteCol (ℓ : ι × Bool) (v : m → MNSeries G k) : m → MNSeries G k :=
  fun j => deleteLast P ℓ (v j)

variable (P) in
/-- Deleting the letters of a suffix `s` from last to first: `J_{s_1} ∘ ⋯ ∘ J_{s_j}`. -/
def deleteWordCol : Word ι → (m → MNSeries G k) → (m → MNSeries G k)
  | [], v => v
  | ℓ :: s, v => deleteCol P ℓ (deleteWordCol s v)

omit [Fintype m] in
/-- The coefficient function of a column with the letters of `s` deleted is the coefficient function
of the original column at `p s`. -/
theorem wordCoeff_deleteWordCol (s : Word ι) (v : m → MNSeries G k) (i : m) (p : Word ι) :
    C.wordCoeff (deleteWordCol P s v i) p = C.wordCoeff (v i) (p ++ s) := by
  induction s generalizing p with
  | nil => simp [deleteWordCol]
  | cons ℓ s ih =>
    change C.wordCoeff (deleteLast P ℓ (deleteWordCol P s v i)) p = _
    rw [C.wordCoeff_deleteLast, ih]
    simp

/-- The space of columns `f` with `Q f` supported over `{ε} ∪ 𝒜` is stable under `J_ℓ`. -/
theorem freeSupp_mulVec_deleteCol [Fintype ι] {Q : Matrix m m (MNSeries G k)}
    {Q₀ : Matrix m m K} {Qℓ : ι × Bool → Matrix m m K}
    (hQ : ∀ i j, Q i j = C.emb (Q₀ i j) + ∑ b, C.emb (Qℓ b i j) * MNSeries.of (P.letter b))
    {v : m → MNSeries G k} (hv : ∀ i, FreeSupp P (letterSet ι) ((Q *ᵥ v) i)) (ℓ : ι × Bool)
    (i : m) : FreeSupp P (letterSet ι) ((Q *ᵥ deleteCol P ℓ v) i) := by
  have e : (Q *ᵥ deleteCol P ℓ v) i = deleteLast P ℓ ((Q *ᵥ v) i) -
      ∑ j, (deleteLast P ℓ (Q i j * v j) - Q i j * deleteLast P ℓ (v j)) := by
    simp only [mulVec, dotProduct, deleteLast_sum, Finset.sum_sub_distrib, deleteCol]
    abel
  rw [e]
  refine (freeSupp_deleteLast (hv i)).sub (freeSupp_sum _ fun j _ => ?_)
  rw [hQ i j]
  exact freeSupp_deleteLast_affine_mul C ℓ _ _ (v j)

/-- The space of columns `f` with `Q f` supported over `{ε} ∪ 𝒜` is stable under deleting the
letters of a word. -/
theorem freeSupp_mulVec_deleteWordCol [Fintype ι] {Q : Matrix m m (MNSeries G k)}
    {Q₀ : Matrix m m K} {Qℓ : ι × Bool → Matrix m m K}
    (hQ : ∀ i j, Q i j = C.emb (Q₀ i j) + ∑ b, C.emb (Qℓ b i j) * MNSeries.of (P.letter b))
    {v : m → MNSeries G k} (hv : ∀ i, FreeSupp P (letterSet ι) ((Q *ᵥ v) i)) (s : Word ι)
    (i : m) : FreeSupp P (letterSet ι) ((Q *ᵥ deleteWordCol P s v) i) := by
  induction s generalizing i with
  | nil => exact hv i
  | cons ℓ s ih => exact freeSupp_mulVec_deleteCol C hQ ih ℓ i

/-- A series supported over `{ε} ∪ 𝒜` is the sum of its parts `[e] c_e` over these elements. -/
theorem eq_sum_letterElt [Fintype ι] {h : MNSeries G k} (hh : FreeSupp P (letterSet ι) h) :
    h = ∑ e, MNSeries.of (P.σ (letterElt e)) * C.emb (C.coeffAt (letterElt e) h) := by
  simp only [← C.restrictFree_eq]
  ext g
  rw [show (∑ x, restrictFree P (letterElt x) h).coeff g =
    ∑ x, (restrictFree P (letterElt x) h).coeff g from map_sum (MNSeries.coeffHom g) _ _]
  simp only [coeff_restrictFree]
  by_cases hg : h.coeff g = 0
  · simp [hg]
  · obtain ⟨e₀, he₀⟩ := hh g hg
    rw [Finset.sum_eq_single e₀ (fun b _ hb => ite_eq_right fun h' =>
      hb (letterElt_injective (h'.symm.trans he₀.symm))) (by simp), ite_eq_left he₀.symm]

/-- **The Hankel rank of the entries of an inverse.** If `Q = Q_ε + ∑_ℓ Q_ℓ [ℓ]` is invertible with
coefficient matrices over `K₀`, every entry of `Q⁻¹` has Hankel rank at most `(1 + |𝒜|) P` over
`K₀`. -/
theorem hankelRank_inv_le [Fintype ι] [DecidableEq m] {Q Qi : Matrix m m (MNSeries G k)}
    {Q₀ : Matrix m m K} {Qℓ : ι × Bool → Matrix m m K}
    (hQ : ∀ i j, Q i j = C.emb (Q₀ i j) + ∑ b, C.emb (Qℓ b i j) * MNSeries.of (P.letter b))
    (h₁ : Q * Qi = 1) (h₂ : Qi * Q = 1) (i₀ j₀ : m) :
    hankelRank (C.wordCoeff (Qi i₀ j₀)) ≤ (1 + Fintype.card (ι × Bool)) * Fintype.card m := by
  set v₀ : m → MNSeries G k := fun i => Qi i j₀
  have hv₀ : ∀ i, FreeSupp P (letterSet ι) ((Q *ᵥ v₀) i) := by
    intro i
    have e : (Q *ᵥ v₀) i = (Q * Qi) i j₀ := rfl
    rw [e, h₁, Matrix.one_apply]
    split_ifs
    · refine ((freeSupp_of (P := P) (k := k) 1).mono ?_)
      rw [map_one, Set.singleton_subset_iff]
      exact one_mem_letterSet
    · exact freeSupp_zero _
  let b : m × Option (ι × Bool) → Word ι → K :=
    fun x => C.wordCoeff (Qi i₀ x.1 * MNSeries.of (P.σ (letterElt x.2)))
  refine (hankelRank_le_of_cols _ b fun s => ?_).trans (le_of_eq ?_)
  · set w := deleteWordCol P s v₀
    set t := Q *ᵥ w
    have ht : ∀ j, FreeSupp P (letterSet ι) (t j) := freeSupp_mulVec_deleteWordCol C hQ hv₀ s
    have hw : w i₀ = ∑ x : m × Option (ι × Bool), Qi i₀ x.1 *
        MNSeries.of (P.σ (letterElt x.2)) * C.emb (C.coeffAt (letterElt x.2) (t x.1)) := by
      have e : w = Qi *ᵥ t := by rw [mulVec_mulVec, h₂, one_mulVec]
      rw [e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [eq_sum_letterElt C (ht j)]
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    have hcol : (fun p => C.wordCoeff (Qi i₀ j₀) (p ++ s)) =
        ∑ x, C.coeffAt (letterElt x.2) (t x.1) • b x := by
      funext p
      rw [← wordCoeff_deleteWordCol C s v₀ i₀ p, show deleteWordCol P s v₀ i₀ = w i₀ from rfl, hw,
        C.wordCoeff_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C.wordCoeff_mul_emb, b]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcol]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [Fintype.card_prod, Fintype.card_option]
    push_cast
    ring

end SkewFields
