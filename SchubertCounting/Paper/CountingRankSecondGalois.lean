module

public import SchubertCounting.Paper.CountingRankSecondSpan

/-!
# Descent of the smallest maximizing subspace

The unique reduced column echelon basis of `L` is fixed by every automorphism of `K/𝕜`. Indeed,
the original `C_i` are fixed and the smallest maximizing space is unique. In the group series
embedding, each entry of this basis has coefficients fixed by these automorphisms. Ranks are
preserved on extending constants, so the descended subspace attains the same difference.
Every maximizing subspace over `𝔻` contains it by extension and the rank test for containment.

* `galD τ`: an automorphism `τ` of `K/k` acting on the coefficients of `𝔻_K`; it fixes `𝔻`;
* `galD_stable`: the smallest maximizing subspace over `𝔻_K` is stable under every `galD τ`;
* `le_extSub_of_stable`: for `K/k` Galois, a subspace of `𝔻_Kⁿ` stable under all `galD τ` is
  spanned by vectors over `𝔻` (the echelon basis is replaced by Dedekind's
  independence of the automorphisms, which expresses each coordinate `d_j` of
  `v = ∑_j b_j d_j` through the conjugates of `v`);
* `descend`: **the smallest maximizing subspace over `𝔻_K` descends to `𝔻`.**
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ} {K : Type*} [Field K] [Algebra k K]

/-- The coefficientwise action of `τ` preserves `𝔻_K`. -/
theorem mapCoeff_mem_closure (τ : K ≃ₐ[k] K) {x : SeriesField K (Fin r) 0}
    (hx : x ∈ rationalClosure K (Fin r) 0) :
    MNSeries.mapCoeffHom (τ : K →+* K) x ∈ rationalClosure K (Fin r) 0 := by
  have h : rationalClosure K (Fin r) 0 ≤
      (rationalClosure K (Fin r) 0).comap (MNSeries.mapCoeffHom (τ : K →+* K)) := by
    rw [rationalClosure, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap]
      have : MNSeries.mapCoeffHom (τ : K →+* K) (algebraMap K (SeriesField K (Fin r) 0) c) =
          algebraMap K (SeriesField K (Fin r) 0) (τ c) := by
        ext g
        simp only [MNSeries.coeff_mapCoeffHom, MNSeries.algebraMap_apply, MNSeries.coeff_single]
        split_ifs <;> simp
      rw [this]
      exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap]
      have : MNSeries.mapCoeffHom (τ : K →+* K) (SeriesField.U (k := K) 0 i) =
          SeriesField.U 0 i := by
        ext g
        simp only [MNSeries.coeff_mapCoeffHom, U_eq_of, MNSeries.of_apply, MNSeries.coeff_single]
        split_ifs <;> simp
      rw [this]
      exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  exact h hx

/-- **`τ` acting on the coefficients of `𝔻_K`.** -/
noncomputable def galD (τ : K ≃ₐ[k] K) : SkewD K r →+* SkewD K r :=
  ((MNSeries.mapCoeffHom (τ : K →+* K)).comp (rationalClosure K (Fin r) 0).subtype).codRestrict
    (rationalClosure K (Fin r) 0) fun x => mapCoeff_mem_closure τ x.2

/-- `τ` fixes `𝔻`. -/
theorem galD_extendD (τ : K ≃ₐ[k] K) (d : SkewD k r) :
    galD τ (extendD K r d) = extendD K r d := by
  refine Subtype.ext (MNSeries.ext (funext fun g => ?_))
  change τ ((extendD K r d).1.coeff g) = (extendD K r d).1.coeff g
  rw [coeff_extendD, AlgEquiv.commutes]

/-- `τ` on constants. -/
theorem galD_constD (τ : K ≃ₐ[k] K) (c : K) : galD τ (constD K r c) = constD K r (τ c) := by
  refine Subtype.ext (MNSeries.ext (funext fun g => ?_))
  change τ ((constD K r c).1.coeff g) = (constD K r (τ c)).1.coeff g
  change τ ((algebraMap K (SeriesField K (Fin r) 0) c).coeff g) =
    (algebraMap K (SeriesField K (Fin r) 0) (τ c)).coeff g
  simp only [MNSeries.algebraMap_apply, MNSeries.coeff_single]
  split_ifs <;> simp

variable {F : Type*} {n : ℕ}

/-- The extension of `C` to `𝔻_K`. -/
noncomputable def extC (K : Type*) [Field K] [Algebra k K]
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) :
    F → Matrix (Fin n) (Fin n) (SkewD K r) :=
  fun i => (C i).map (extendD K r)

/-- **The smallest maximizing subspace over `𝔻_K` is `τ`-stable.** -/
theorem galD_stable (C : F → Matrix (Fin n) (Fin n) (SkewD k r))
    {V : Submodule (SkewD K r)ᵐᵒᵖ (Fin n → SkewD K r)}
    (hleast : ∀ L', defect (extC K C) L' = defect (extC K C) V → V ≤ L') (τ : K ≃ₐ[k] K)
    {v : Fin n → SkewD K r} (hv : v ∈ V) : (fun p => galD τ (v p)) ∈ V := by
  have hC : (fun i => (extC K C i).map (galD (r := r) τ)) = extC K C := by
    funext i; ext p q; simp [extC, galD_extendD]
  have hdef := defect_extSub (galD (r := r) τ) (extC K C) V
  rw [hC] at hdef
  have hle := hleast _ hdef
  have heq : V = extSub (galD τ) V :=
    Submodule.eq_of_le_of_finrank_eq hle (finrank_extSub _ V).symm
  rw [heq]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- **Dedekind.** The rows `(τ(b_j))_j` for the automorphisms `τ` of `K/k` are independent. -/
theorem gal_rows_indep {m : ℕ} (b : Module.Basis (Fin m) k K) :
    LinearIndependent K (fun τ : K ≃ₐ[k] K => fun j => τ (b j)) := by
  rw [linearIndependent_iff']
  intro s g hg τ hτ
  have hD := (linearIndependent_monoidHom K K).comp
    (fun τ : K ≃ₐ[k] K => ((τ : K ≃+* K) : K →+* K).toMonoidHom) (fun τ τ' h => by
      ext x; exact DFunLike.congr_fun h x)
  rw [linearIndependent_iff'] at hD
  refine hD s g ?_ τ hτ
  funext x
  have hx : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  change ∑ σ ∈ s, g σ * σ x = 0
  rw [hx]
  simp only [map_sum, map_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  calc ∑ σ ∈ s, g σ * (b.repr x j • σ (b j))
      = algebraMap k K (b.repr x j) * ∑ σ ∈ s, g σ * σ (b j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Algebra.smul_def]; ring
    _ = 0 := by rw [this, mul_zero]

/-- A left inverse of the matrix `(τ(b_l))_{τ,l}` for `K/k` Galois. -/
theorem exists_galInv [FiniteDimensional k K] [IsGalois k K] {m : ℕ}
    (b : Module.Basis (Fin m) k K) :
    ∃ (B : Fin m → (K ≃ₐ[k] K) → K) (s : Finset (K ≃ₐ[k] K)),
      ∀ j l, ∑ τ ∈ s, B j τ * τ (b l) = if j = l then 1 else 0 := by
  classical
  have := Fintype.ofFinite (K ≃ₐ[k] K)
  have hcard : Fintype.card (K ≃ₐ[k] K) = Fintype.card (Fin m) := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis b]
  let e : (K ≃ₐ[k] K) ≃ Fin m := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin m) (Fin m) K := fun i j => (e.symm i) (b j)
  have hA : IsUnit A := by
    rw [← linearIndependent_row_iff_isUnit]
    exact (gal_rows_indep b).comp e.symm e.symm.injective
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  refine ⟨fun j τ => A⁻¹ j (e τ), Finset.univ, fun j l => ?_⟩
  have := congrFun (congrFun hinv j) l
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [← this]
  exact Fintype.sum_equiv e _ _ fun τ => by simp [A]

/-- The vectors over `𝔻` whose extensions lie in `V`. -/
def descSub (V : Submodule (SkewD K r)ᵐᵒᵖ (Fin n → SkewD K r)) :
    Submodule (SkewD k r)ᵐᵒᵖ (Fin n → SkewD k r) where
  carrier := {w | (fun p => extendD K r (w p)) ∈ V}
  add_mem' {a b} ha hb := by
    have : (fun p => extendD K r ((a + b) p)) =
        (fun p => extendD K r (a p)) + fun p => extendD K r (b p) := by funext p; simp
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [this]; exact V.add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]
    exact V.zero_mem
  smul_mem' c a ha := by
    have : (fun p => extendD K r ((c • a) p)) =
        MulOpposite.op (extendD K r c.unop) • fun p => extendD K r (a p) := by
      funext p; simp [MulOpposite.smul_eq_mul_unop]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [this]; exact V.smul_mem _ ha

/-- **A `τ`-stable subspace is spanned by vectors over `𝔻`** (`K/k` Galois). -/
theorem le_extSub_of_stable [FiniteDimensional k K] [IsGalois k K]
    (V : Submodule (SkewD K r)ᵐᵒᵖ (Fin n → SkewD K r))
    (hV : ∀ (τ : K ≃ₐ[k] K) v, v ∈ V → (fun p => galD τ (v p)) ∈ V) :
    V ≤ extSub (extendD K r) (descSub (k := k) V) := by
  let b := Module.finBasis k K
  obtain ⟨B, s, hB⟩ := exists_galInv b
  intro v hv
  choose d hd using fun p => exists_spanD b (v p)
  have hw : ∀ j, (fun p => extendD K r (d p j)) ∈ V := by
    intro j
    have : (fun p => extendD K r (d p j)) =
        ∑ τ ∈ s, MulOpposite.op (constD K r (B j τ)) • fun p => galD τ (v p) := by
      funext p
      simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rw [← hd p]
      simp only [spanD, map_sum, map_mul, galD_constD, galD_extendD, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hl : ∀ l, ∑ τ ∈ s, constD K r (τ (b l)) * extendD K r (d p l) * constD K r (B j τ) =
          constD K r (if j = l then 1 else 0) * extendD K r (d p l) := by
        intro l
        rw [← hB j l, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [mul_assoc, ← constD_mul_swap, ← mul_assoc, ← map_mul, mul_comm (τ (b l))]
      simp only [hl]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [this]
    exact V.sum_mem fun τ _ => V.smul_mem _ (hV τ v hv)
  have hv' : v = ∑ j, MulOpposite.op (constD K r (b j)) • fun p => extendD K r (d p j) := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ← constD_mul_swap]
    rw [← hd p]
    rfl
  rw [hv']
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun p => d p j, hw j, rfl⟩)

/-- **Descent.** For `K/k` finite Galois, if the maximum of `dim L - dim C(L)` over
the subspaces of `𝔻_Kⁿ` is `t`, attained by a smallest subspace, then the same holds over `𝔻`. -/
theorem descend [FiniteDimensional k K] [IsGalois k K]
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) (t : ℤ)
    (h : ∃ V : Submodule (SkewD K r)ᵐᵒᵖ (Fin n → SkewD K r), defect (extC K C) V = t ∧
      (∀ L', defect (extC K C) L' ≤ t) ∧ ∀ L', defect (extC K C) L' = t → V ≤ L') :
    ∃ L, defect C L = t ∧ (∀ L', defect C L' ≤ t) ∧ ∀ L', defect C L' = t → L ≤ L' := by
  obtain ⟨V, hVt, hmax, hleast⟩ := h
  have hstab := fun τ v (hv : v ∈ V) =>
    galD_stable C (fun L' hL' => hleast L' (hL'.trans hVt)) τ hv
  have hVW : V = extSub (extendD K r) (descSub (k := k) V) := by
    refine le_antisymm (le_extSub_of_stable V hstab) (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hdef : ∀ L, defect (extC K C) (extSub (extendD K r) L) = defect C L :=
    fun L => defect_extSub (extendD K r) C L
  refine ⟨descSub (k := k) V, ?_, fun L' => (hdef L').symm ▸ hmax _, fun L' hL' => ?_⟩
  · rw [← hdef, ← hVW, hVt]
  · have := hleast _ ((hdef L').trans hL')
    rw [hVW] at this
    exact le_of_extSub_le (extendD K r) this

end Counting
