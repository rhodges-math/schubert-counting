module

public import SchubertCounting.Paper.CountingRankOrdSeries
public import SchubertCounting.SkewFields.RightRank

/-!
# Truncation modulo `π^N` and the uniqueness of `orddet`
The determinant order is well defined: for a full integral square, the sum of
the exponents of a diagonal form is the codimension over `𝔻` of its image lattice modulo `π^N`
for large `N`. Here the image modulo `π^N` is described by matrices over `D`:

* `truncVec N y`: the coefficients `0, …, N-1` of an integral column `y`;
* `truncMat N A`: the block lower triangular matrix of the coefficients of `A`, so that
  `truncVec N (A y) = truncMat N A (truncVec N y)` for integral `A`, `y` (`truncVec_mulVec`),
  `truncMat` is multiplicative on integral matrices (`truncMat_mul`) and sends units over `𝒪`
  to units (`isUnit_truncMat`);
* `rightRank_truncMat_diag`: the image of `diag(π^{μ_i})` modulo `π^N` has rank `nN - ∑ μ_i`;
* `isOrdDet_unique`: **`orddet` is well defined**.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module MulOpposite

variable {D : Type*} [DivisionRing D]

section IntMat

variable {m n l : Type*} [Fintype n]

/-- An integral matrix maps integral vectors to integral vectors. -/
theorem isIntL_mulVec {A : Matrix m n (Laur D)} {y : n → Laur D} (hA : IsIntMat A)
    (hy : ∀ j, IsIntL (y j)) (i : m) : IsIntL ((A *ᵥ y) i) :=
  isIntL_sum _ fun c _ => isIntL_mul (hA i c) (hy c)

/-- Products of integral matrices are integral. -/
theorem isIntMat_mul {A : Matrix m n (Laur D)} {B : Matrix n l (Laur D)} (hA : IsIntMat A)
    (hB : IsIntMat B) : IsIntMat (A * B) :=
  fun i j => isIntL_sum _ fun c _ => isIntL_mul (hA i c) (hB c j)

variable [DecidableEq n]

/-- Products of units over `𝒪` are units over `𝒪`. -/
theorem IsIntUnit.mul {P Q : Matrix n n (Laur D)} (hP : IsIntUnit P) (hQ : IsIntUnit Q) :
    IsIntUnit (P * Q) := by
  obtain ⟨hPi, P', hP', h1, h2⟩ := hP
  obtain ⟨hQi, Q', hQ', h3, h4⟩ := hQ
  refine ⟨isIntMat_mul hPi hQi, Q' * P', isIntMat_mul hQ' hP', ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h3, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', h2, Matrix.one_mul, h4]

omit [Fintype n] in
/-- A diagonal matrix of nonnegative powers of `π` is integral. -/
theorem isIntMat_diag (μ : n → ℕ) : IsIntMat (diagonal fun i => (piPow (μ i) : Laur D)) :=
  fun i j => by
    by_cases h : i = j
    · subst h; rw [diagonal_apply_eq]; exact isIntL_piPow (Nat.cast_nonneg _)
    · rw [diagonal_apply_ne _ h]; exact isIntL_zero

/-- The scalar matrix `π^j I` commutes with every matrix. -/
theorem piPow_scalar_comm (j : ℤ) (X : Matrix n n (Laur D)) :
    diagonal (fun _ => piPow j) * X = X * diagonal fun _ => piPow j := by
  ext p q
  rw [diagonal_mul, mul_diagonal, piPow_comm]

/-- `diag(π^{μ_i}) diag(π^{ν_i}) = diag(π^{μ_i + ν_i})`. -/
theorem diag_piPow_mul (μ ν : n → ℤ) :
    (diagonal fun i => (piPow (μ i) : Laur D)) * diagonal (fun i => piPow (ν i)) =
      diagonal fun i => piPow (μ i + ν i) := by
  rw [diagonal_mul_diagonal]
  simp only [piPow_mul]

end IntMat

section Trunc

variable (N : ℕ) {m n : Type*}

/-- The coefficients `0, …, N-1` of a column over `D((π))`. -/
def truncVec (y : n → Laur D) : n × Fin N → D := fun p => coeffL (y p.1) p.2

/-- The matrix over `D` of an integral matrix acting on columns modulo `π^N`. -/
def truncMat (A : Matrix m n (Laur D)) : Matrix (m × Fin N) (n × Fin N) D :=
  fun p q => if (q.2 : ℕ) ≤ p.2 then coeffL (A p.1 q.1) ((p.2 : ℤ) - q.2) else 0

variable {N}

/-- The coefficient of a product, summed over the right factor. -/
theorem coeffL_mul' (x y : Laur D) (a : ℤ) :
    coeffL (x * y) a = ∑ᶠ b : ℤ, coeffL x (a - b) * coeffL y b := by
  rw [coeffL_mul, ← finsum_comp_equiv (Equiv.subLeft a)]
  refine finsum_congr fun b => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- The coefficient below `N` of a product of integral series. -/
theorem coeffL_mul_trunc {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) (a : Fin N) :
    coeffL (x * y) a =
      ∑ b : Fin N, (if (b : ℕ) ≤ a then coeffL x ((a : ℤ) - b) else 0) * coeffL y b := by
  rw [coeffL_mul', finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun b : Fin N => ((b : ℕ) : ℤ)) ?_]
  · rw [Finset.sum_image fun b _ c _ h => Fin.ext (by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    · rw [hx _ (by omega), zero_mul]
  · intro b hb
    rw [Function.mem_support] at hb
    have h1 : 0 ≤ b := by
      by_contra h
      exact hb (by rw [hy b (by omega), mul_zero])
    have h2 : b ≤ a := by
      by_contra h
      exact hb (by rw [hx _ (by omega), zero_mul])
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨⟨b.toNat, by omega⟩, by simp only [Int.toNat_of_nonneg h1]⟩

variable [Fintype n]

/-- **`truncVec N (A y) = truncMat N A (truncVec N y)`** for integral `A` and `y`. -/
theorem truncVec_mulVec {A : Matrix m n (Laur D)} {y : n → Laur D} (hA : IsIntMat A)
    (hy : ∀ j, IsIntL (y j)) : truncVec N (A *ᵥ y) = truncMat N A *ᵥ truncVec N y := by
  funext p
  simp only [truncVec, Matrix.mulVec, dotProduct, truncMat]
  rw [coeffL_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffL_mul_trunc (hA _ _) (hy _)]

/-- Applying a matrix to a basis vector picks out a column. -/
theorem mulVec_single_apply [DecidableEq n] (X : Matrix m n (Laur D)) (j : n) (c : Laur D)
    (i : m) : (X *ᵥ Pi.single j c) i = X i j * c := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype n] in
/-- Basis vectors are integral. -/
theorem isIntL_single [DecidableEq n] (j : n) (b : ℕ) (i : n) :
    IsIntL ((Pi.single j (piPow b) : n → Laur D) i) := by
  rw [Pi.single_apply]
  split_ifs
  · exact isIntL_piPow (Nat.cast_nonneg _)
  · exact isIntL_zero

/-- The columns of `truncMat N X` are the truncations of the columns `X π^b e_j`. -/
theorem truncMat_col [DecidableEq n] {X : Matrix m n (Laur D)} (hX : IsIntMat X) (p : m × Fin N)
    (j : n) (b : Fin N) :
    truncMat N X p (j, b) = truncVec N (X *ᵥ Pi.single j (piPow (b : ℕ))) p := by
  simp only [truncMat, truncVec, mulVec_single_apply, coeffL_mul_piPow]
  split_ifs with h
  · rfl
  · exact (hX _ _ _ (by omega)).symm

/-- **Truncation is multiplicative** on integral matrices. -/
theorem truncMat_mul {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix m n (Laur D)} {B : Matrix n l (Laur D)} (hA : IsIntMat A) (hB : IsIntMat B) :
    truncMat N (A * B) = truncMat N A * truncMat N B := by
  ext p ⟨j, b⟩
  rw [truncMat_col (isIntMat_mul hA hB), ← Matrix.mulVec_mulVec,
    truncVec_mulVec hA (isIntL_mulVec hB (isIntL_single j b)), Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [truncMat_col hB]

/-- The coefficients of `1`. -/
theorem coeffL_one (a : ℤ) : coeffL (1 : Laur D) a = if a = 0 then 1 else 0 := by
  rw [← map_one (MNSeries.C (G := Multiplicative ℤ) (R := D)), coeffL_C]

omit [Fintype n] in
/-- `truncMat N 1 = 1`. -/
theorem truncMat_one [DecidableEq n] : truncMat N (1 : Matrix n n (Laur D)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [truncMat, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, true_and, coeffL_one]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a : ℤ) - b ≠ 0 := fun h => hab (Fin.ext (by omega))
      simp [hab, this]
  · simp only [hij, ite_false, false_and, coeffL_zero, ite_self]

/-- **Truncations of units over `𝒪` are invertible.** -/
theorem isUnit_truncMat [DecidableEq n] {U : Matrix n n (Laur D)} (hU : IsIntUnit U) :
    IsUnit (truncMat N U) := by
  obtain ⟨hUi, U', hU', h1, h2⟩ := hU
  refine ⟨⟨truncMat N U, truncMat N U', ?_, ?_⟩, rfl⟩
  · rw [← truncMat_mul hUi hU', h1, truncMat_one]
  · rw [← truncMat_mul hU' hUi, h2, truncMat_one]

omit [Fintype n] in
/-- The truncation of `diag(π^{μ_i})`. -/
theorem truncMat_diag [DecidableEq n] (μ : n → ℕ) (p q : n × Fin N) :
    truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) p q =
      if q.1 = p.1 ∧ ((q.2 : ℕ) + μ q.1 : ℕ) = p.2 then 1 else 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  simp only [truncMat, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, true_and, coeffL_piPow]
    by_cases h : (b : ℕ) + μ i = a
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right h]
      split_ifs <;> first | rfl | omega
  · simp [hij, Ne.symm hij, coeffL_zero]

end Trunc

section Rank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] in
/-- The standard columns are right linearly independent. -/
theorem linearIndependent_single_one :
    LinearIndependent Dᵐᵒᵖ (fun p : m => (Pi.single p (1 : D) : m → D)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, ite_eq_left hi, Pi.zero_apply] at this
  rw [smul_eq_mul_unop, one_mul] at this
  exact unop_injective this

omit [Fintype m] in
/-- The rank of a matrix whose columns in `S` are distinct standard columns `e_{σ q}` and whose
other columns vanish is `|S|`. -/
theorem rightRank_eq_card (A : Matrix m n D) (S : Finset n) (σ : n → m) (hσ : Set.InjOn σ S)
    (hA : ∀ p q, A p q = if q ∈ S ∧ σ q = p then 1 else 0) : rightRank A = S.card := by
  have hcol : ∀ q, A *ᵥ Pi.single q (1 : D) = if q ∈ S then Pi.single (σ q) 1 else 0 := by
    intro q
    funext p
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    simp only [hA]
    split_ifs <;> simp_all
  have hrange : LinearMap.range (mulVecRight A) =
      Submodule.span Dᵐᵒᵖ (Set.range fun q : S => (Pi.single (σ q) (1 : D) : m → D)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨f, rfl⟩
      have hf : f = ∑ q, op (f q) • (Pi.single q (1 : D) : n → D) := by
        conv_lhs => rw [← Finset.univ_sum_single f]
        refine Finset.sum_congr rfl fun q _ => ?_
        funext p
        simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, smul_eq_mul_unop,
          unop_op, one_mul]
      rw [hf, map_sum]
      refine Submodule.sum_mem _ fun q _ => ?_
      rw [map_smul, mulVecRight_apply, hcol]
      split_ifs with hq
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
      · rw [smul_zero]; exact Submodule.zero_mem _
    · rintro _ ⟨⟨q, hq⟩, rfl⟩
      exact ⟨Pi.single q 1, by rw [mulVecRight_apply, hcol, ite_eq_left hq]⟩
  have hli : LinearIndependent Dᵐᵒᵖ fun q : S => (Pi.single (σ q) (1 : D) : m → D) :=
    linearIndependent_single_one.comp (fun q : S => σ q)
      fun x y h => Subtype.ext (hσ x.2 y.2 h)
  rw [rightRank, hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Counting the levels `b < N` with `b + μ < N`. -/
theorem card_filter_add_lt (N μ : ℕ) :
    (Finset.univ.filter fun b : Fin N => (b : ℕ) + μ < N).card = N - μ := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i + μ < N then 1 else 0) N,
    ← Finset.card_filter,
    show (Finset.range N).filter (fun i => i + μ < N) = Finset.range (N - μ) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.card_range]

/-- **The image of `diag(π^{μ_i})` modulo `π^N`** has rank `nN - ∑ μ_i` for `μ_i ≤ N`. -/
theorem rightRank_truncMat_diag (N : ℕ) (μ : n → ℕ) (hμ : ∀ i, μ i ≤ N) :
    rightRank (truncMat N (diagonal fun i => (piPow (μ i) : Laur D))) + ∑ i, μ i =
      Fintype.card n * N := by
  let S : Finset (n × Fin N) := Finset.univ.filter fun q => (q.2 : ℕ) + μ q.1 < N
  let σ : n × Fin N → n × Fin N := fun q => (q.1, ⟨((q.2 : ℕ) + μ q.1) % N, Nat.mod_lt _ q.2.pos⟩)
  have hσS : ∀ q ∈ S, ((σ q).2 : ℕ) = q.2 + μ q.1 := fun q hq =>
    Nat.mod_eq_of_lt (Finset.mem_filter.mp hq).2
  have hrank : rightRank (truncMat N (diagonal fun i => (piPow (μ i) : Laur D))) = S.card := by
    refine rightRank_eq_card _ S σ ?_ fun p q => ?_
    · intro q hq q' hq' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun x => ((Prod.snd x : Fin N) : ℕ)) h
      simp only [hσS q hq, hσS q' hq'] at h2
      simp only [σ] at h1
      exact Prod.ext h1 (Fin.ext (by rw [h1] at h2; omega))
    · rw [truncMat_diag]
      by_cases hq : q ∈ S
      · have hq2 := hσS q hq
        by_cases h : q.1 = p.1 ∧ ((q.2 : ℕ) + μ q.1 : ℕ) = p.2
        · rw [ite_eq_left h, ite_eq_left ⟨hq, Prod.ext h.1 (Fin.ext (by rw [hq2]; exact h.2))⟩]
        · rw [ite_eq_right h, ite_eq_right]
          rintro ⟨-, he⟩
          exact h ⟨by rw [← he], by rw [← hq2, ← he]⟩
      · rw [ite_eq_right (fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := p.2.isLt; omega⟩)), ite_eq_right fun h => hq h.1]
  have hcard : S.card = ∑ i, (N - μ i) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    exact card_filter_add_lt N (μ i)
  rw [hrank, hcard, ← Finset.sum_add_distrib]
  simp only [fun i => Nat.sub_add_cancel (hμ i), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Ranks are unchanged by an invertible right factor. -/
theorem rightRank_mul_isUnit {l : Type*} {A : Matrix l n D} {Q : Matrix n n D}
    (hQ : IsUnit Q) : rightRank (A * Q) = rightRank A := by
  have hsurj : Function.Surjective (mulVecRight Q) := by
    obtain ⟨u, rfl⟩ := hQ
    intro y
    exact ⟨(↑u⁻¹ : Matrix n n D) *ᵥ y, by
      rw [mulVecRight_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
  have h : mulVecRight (A * Q) = (mulVecRight A).comp (mulVecRight Q) :=
    LinearMap.ext fun f => by
      simp only [LinearMap.comp_apply, mulVecRight_apply, Matrix.mulVec_mulVec]
  rw [rightRank, rightRank, h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hsurj)]

/-- Ranks are unchanged by an invertible left factor. -/
theorem rightRank_isUnit_mul {l : Type*} [Fintype l] {P : Matrix m m D} {A : Matrix m l D}
    (hP : IsUnit P) : rightRank (P * A) = rightRank A := by
  have hinj : Function.Injective (mulVecRight P) := by
    obtain ⟨u, rfl⟩ := hP
    intro x y hxy
    have := congrArg (fun v => (↑u⁻¹ : Matrix m m D) *ᵥ v) hxy
    simpa only [mulVecRight_apply, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec] using this
  have h : mulVecRight (P * A) = (mulVecRight P).comp (mulVecRight A) :=
    LinearMap.ext fun f => by
      simp only [LinearMap.comp_apply, mulVecRight_apply, Matrix.mulVec_mulVec]
  rw [rightRank, rightRank, h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end Rank

section Unique

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `diag(π^{μ_i}) = U diag(π^{ν_i}) V` with `U`, `V` units over `𝒪` and `μ, ν ≥ 0`, then
`∑ μ_i = ∑ ν_i`: compare the ranks of the images modulo `π^N` for large `N`. -/
theorem sum_eq_of_diag_eq {μ ν : n → ℕ} {U V : Matrix n n (Laur D)} (hU : IsIntUnit U)
    (hV : IsIntUnit V)
    (h : (diagonal fun i => (piPow (μ i) : Laur D)) = U * diagonal (fun i => piPow (ν i)) * V) :
    ∑ i, μ i = ∑ i, ν i := by
  let N := ∑ i, (μ i + ν i)
  have hle : ∀ i, μ i + ν i ≤ N := fun i =>
    Finset.single_le_sum (f := fun i => μ i + ν i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have key := congrArg (truncMat N) h
  rw [truncMat_mul (isIntMat_mul hU.1 (isIntMat_diag ν)) hV.1,
    truncMat_mul hU.1 (isIntMat_diag ν)] at key
  have r1 := rightRank_truncMat_diag (D := D) N μ fun i => by have := hle i; omega
  have r2 := rightRank_truncMat_diag (D := D) N ν fun i => by have := hle i; omega
  rw [key, rightRank_mul_isUnit (isUnit_truncMat hV), rightRank_isUnit_mul (isUnit_truncMat hU)]
    at r1
  omega

/-- **`orddet` is well defined**: two diagonal forms of the same square have the same sum of
exponents. -/
theorem isOrdDet_unique {M : Matrix n n (Laur D)} {d d' : ℤ} (h : IsOrdDet M d)
    (h' : IsOrdDet M d') : d = d' := by
  obtain ⟨P, Q, μ, hP, hQ, hM, rfl⟩ := h
  obtain ⟨P', Q', ν, hP', hQ', hM', rfl⟩ := h'
  obtain ⟨hPm, Pi, hPi, hPr, hPl⟩ := hP
  obtain ⟨hQm, Qi, hQi, hQr, hQl⟩ := hQ
  let j : ℤ := ∑ i, ((μ i).natAbs + (ν i).natAbs : ℕ)
  have hj : ∀ i, -μ i ≤ j ∧ -ν i ≤ j := fun i => by
    have := Finset.single_le_sum (f := fun i => ((μ i).natAbs + (ν i).natAbs : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : (j : ℤ) = ((∑ i, ((μ i).natAbs + (ν i).natAbs) : ℕ) : ℤ) := by
      simp only [j, Nat.cast_sum]
    omega
  let μ' : n → ℕ := fun i => (μ i + j).toNat
  let ν' : n → ℕ := fun i => (ν i + j).toNat
  have hμ' : (diagonal fun i => (piPow (μ' i) : Laur D)) =
      diagonal (fun _ => piPow j) * diagonal fun i => piPow (μ i) := by
    rw [diag_piPow_mul]
    congr 1; funext i; congr 1; have := hj i; simp only [μ']; omega
  have hν' : (diagonal fun i => (piPow (ν' i) : Laur D)) =
      diagonal (fun _ => piPow j) * diagonal fun i => piPow (ν i) := by
    rw [diag_piPow_mul]
    congr 1; funext i; congr 1; have := hj i; simp only [ν']; omega
  have e1 : Pi * M * Qi = diagonal fun i => piPow (μ i) := by
    rw [hM]
    simp only [← Matrix.mul_assoc, hPl, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQr, Matrix.mul_one]
  have e2 : (diagonal fun i => (piPow (μ' i) : Laur D)) =
      (Pi * P') * diagonal (fun i => piPow (ν' i)) * (Q' * Qi) := by
    rw [hμ', hν', ← e1, hM']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ Pi, piPow_scalar_comm, Matrix.mul_assoc, ← Matrix.mul_assoc _ P',
      piPow_scalar_comm, Matrix.mul_assoc]
  have hsum := sum_eq_of_diag_eq (IsIntUnit.mul ⟨hPi, _, hPm, hPl, hPr⟩ hP')
    (IsIntUnit.mul hQ' ⟨hQi, _, hQm, hQl, hQr⟩) e2
  have hc : ∀ i, ((μ' i : ℕ) : ℤ) = μ i + j ∧ ((ν' i : ℕ) : ℤ) = ν i + j := fun i => by
    have := hj i; simp only [μ', ν']; omega
  have := congrArg (fun x : ℕ => (x : ℤ)) hsum
  simp only [Nat.cast_sum, fun i => (hc i).1, fun i => (hc i).2, Finset.sum_add_distrib] at this
  linarith

end Unique

end Counting
