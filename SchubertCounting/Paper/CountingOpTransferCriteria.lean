module

public import SchubertCounting.Paper.CountingOpTransferStat
public import SchubertCounting.Paper.CountingSpecAnchor
public import SchubertCounting.Paper.CountingSpecGauss

/-! # The two criteria in the proof of Proposition 5.36

Lemma 5.15 with `P = 𝓜`, `r = h²`, `𝕀 = K[H]`, `K_gen = K(H)`, `K_sp = K` and `ord = ord₀`.
`d_p(τ)` is the minimum (5.16) (`opMin`). `G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)` over `K(q, 𝐗, 𝐘, T)`.

* `opAnchor_isUnit_iff`: `𝓜_𝒜` is invertible exactly when `det P_𝒜 ≠ 0` over `K(H)(q)`.
* `operator_ordinary`: **(5.38)**, consistency over `K` is `𝐝(τ) = ω^δ` for all large `τ`.
* `psiE_val`: by (5.40), `min_{i,j} ν_τ((G_p)_{ij}) = d_p(τ)` for `τ ≥ 0`.
* `gauss_matrix_spec`: Corollary 5.8 for the minima of the entry valuations of matrices.
* `operator_generic`: **(5.39)**, the equalities (5.37) are `𝐝(0) = ω^δ`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText Incidence Finset
open BruhatIntervals.TypeA

noncomputable section

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "KH" => FractionRing (HRing u v w (m + 1) K)

/-- **The minimum `d_p(τ)` of (5.16)** for `P = 𝓜`, `ord = ord₀`, `ν_τ(q) = Val_{ω^δ}(L)` and
anchor values `ω_a^δ`. -/
def opMin (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) (p : LowerPos n) :
    WithTop ℝ :=
  anchorSpecMin KH (ordZero K (HVar u v w (m + 1))) (realPriority δ b ∘ L.values ω)
    (opP u v w (m + 1) K) (anchorRows ζ L) (fun a => realPriority δ b (ω (anchorRows ζ L a))) τ
    p

omit [Field K] in
/-- The determinant commutes with a ring homomorphism applied entrywise. -/
theorem det_map_hom {ι R R' : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing R']
    (f : R →+* R') (M : Matrix ι ι R) : (M.map f).det = f M.det :=
  (f.map_det M).symm

/-- `𝓜_𝒜` over `K(q, 𝐗, 𝐘, T)` is invertible exactly when the block rows `P_𝒜` of `P = 𝓜` have
nonzero determinant over `K(H)(q)`. -/
theorem opAnchor_isUnit_iff (L : Label n d) :
    IsUnit (opAnchor α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K)
      (genY u v w (m + 1) K)) ↔
    (blockRows ((opP u v w (m + 1) K).map (genFracH u v w (m + 1) K)) (anchorRows ζ L)).det ≠
      0 := by
  let e : AllowedPos ζ × Fin ((m + 1) * (m + 1)) ≃ AllowedPos ζ × (Fin (m + 1) × Fin (m + 1)) :=
    Equiv.prodCongr (Equiv.refl _) (blockEquiv (m + 1))
  let M : Matrix (AllowedPos ζ × (Fin (m + 1) × Fin (m + 1)))
      (AllowedPos ζ × (Fin (m + 1) × Fin (m + 1))) (opRing u v w (m + 1) K) :=
    (opIncH u v w (m + 1) K).submatrix
      (fun x : AllowedPos ζ × (Fin (m + 1) × Fin (m + 1)) => (anchorRows ζ L x.1, x.2)) id
  have hA : opAnchor α α′ ζ L (pathHom u v w (m + 1) K ∘ fun i => X i)
      (fun i => (opXH u v w (m + 1) K i).map (pathHom u v w (m + 1) K))
      (fun j => (opYH u v w (m + 1) K j).map (pathHom u v w (m + 1) K)) =
        (M.map (genFracH u v w (m + 1) K)).map (inlFrac KH (Fin d) (AVar w (m + 1))) := by
    rw [Matrix.map_map, ← opAnchor_map]
    rfl
  have hB : blockRows ((opP u v w (m + 1) K).map (genFracH u v w (m + 1) K)) (anchorRows ζ L) =
      (M.map (genFracH u v w (m + 1) K)).submatrix e e := rfl
  rw [isUnit_opAnchor_stat_iff, ← isUnit_opAnchor_path_iff, hA, hB, det_submatrix_equiv_self,
    isUnit_iff_isUnit_det, det_map_hom, isUnit_iff_ne_zero, ne_eq, ne_eq,
    map_eq_zero_iff _ (inlFrac KH (Fin d) (AVar w (m + 1))).injective]

/-- **(5.38).** If `det P_𝒜 ≠ 0`, there is `ε₁ > 0` such that for every transcendental
`δ ∈ (0, ε₁)`, `L` is consistent over `K` if and only if `𝐝(τ) = ω^δ` for all sufficiently
large `τ`. -/
theorem operator_ordinary (ha : (permutationCoxeterSystem n).BruhatLE ζ α)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Label n d)
    (ω : LowerPos n → Fin b → ℚ)
    (hPA : (blockRows ((opP u v w (m + 1) K).map (genFracH u v w (m + 1) K))
      (anchorRows ζ L)).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      (IsConsistentOver u v w K ω L ↔
        ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ p, opMin u v w m K L ω δ τ p = ↑(realPriority δ b (ω p))) := by
  obtain ⟨ε, hε, h⟩ := anchor_specialization (K := KH) (Ksp := K) u v w ha ha' L ω
    (ordZero K (HVar u v w (m + 1))) (ordZero_separates K _) (Nat.mul_pos m.succ_pos m.succ_pos)
    (opP u v w (m + 1) K) (opP_specialize u v w (m + 1) K) hPA
  exact ⟨ε, hε, fun δ h0 hδ ht => (h δ h0 hδ ht).symm⟩

/-- Consistency over `K` makes `det P_𝒜 ≠ 0`: `P_𝒜` specializes to `Inc_𝒜(q) ⊗ Id_{h²}`. -/
theorem det_ne_zero_of_consistent (L : Label n d) (ω : LowerPos n → Fin b → ℚ)
    (hc : IsConsistentOver u v w K ω L) :
    (blockRows ((opP u v w (m + 1) K).map (genFracH u v w (m + 1) K)) (anchorRows ζ L)).det ≠
      0 := by
  have hdet := ((isConsistentOver_iff_min K u v w ω L).mp hc).1
  have hpoly : (((formalMatZ α α′ ζ).map (MvPolynomial.map (Int.castRingHom K))).submatrix
      (anchorRows ζ L) id).det ≠ 0 := by
    intro h0
    apply hdet
    have hm : (incFrac K α α′ ζ).submatrix (anchorRows ζ L) id =
        (((formalMatZ α α′ ζ).map (MvPolynomial.map (Int.castRingHom K))).submatrix
          (anchorRows ζ L) id).map (algebraMap _ (FractionRing (MvPolynomial (Fin d) K))) := by
      ext
      rfl
    rw [hm, det_map_hom, h0, map_zero]
  have h := det_opP_anchor_ne_zero u v w (m + 1) K L hpoly
  have hB : blockRows ((opP u v w (m + 1) K).map (genFracH u v w (m + 1) K)) (anchorRows ζ L) =
      (blockRows (opP u v w (m + 1) K) (anchorRows ζ L)).map (genFracH u v w (m + 1) K) := rfl
  rw [hB, det_map_hom]
  exact fun h0 => h (genFrac_injective KH (Fin d) (h0.trans (map_zero _).symm))

/-- By (5.40), for `τ ≥ 0`, `min_{i,j} ν_τ((G_p)_{ij}) = d_p(τ)`, `ν_τ` the Gauss valuation on
`K(q, H, T)` with values `Val_{ω^δ}(L)` on `q`, `τ` on `H` and `ω_a^δ` on `T_a`. -/
theorem psiE_val (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (p : LowerPos n) :
    (univ.inf fun ij : Fin (m + 1) × Fin (m + 1) =>
      Counting.weightedGaussFrac zeroConstantValuation (gaussCosts (eWeights u v w m L ω δ τ))
        (psiE u v w m K L p ij.1 ij.2)) = opMin u v w m K L ω δ τ p := by
  rw [opMin, ← matrix_valuation_path u v w (m + 1) K m.succ_pos L ω δ τ p,
    ← Finset.map_univ_equiv (blockEquiv (m + 1)).symm, Finset.inf_map]
  refine Finset.inf_congr rfl fun ij _ => ?_
  rw [← pathEmb_psi u v w m K L p, Matrix.map_apply, pathPsi_apply]
  exact pathEmb_val u v w m K L ω δ hτ _

/-- At `τ = 0`: `min_{i,j} ν^δ((G_p)_{ij}) = d_p(0)` over `K(q, 𝐗, 𝐘, T)`. -/
theorem stat_val (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) (p : LowerPos n) :
    (univ.inf fun ij : Fin (m + 1) × Fin (m + 1) =>
      trivialGauss (realPriority δ b ∘ opCosts u v w (m + 1) ω L)
        (opPsi α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K) (genY u v w (m + 1) K)
          (genT u v w (m + 1) K) p ij.1 ij.2)) = opMin u v w m K L ω δ 0 p := by
  rw [← psiE_val u v w m K L ω δ le_rfl p]
  refine Finset.inf_congr rfl fun ij _ => ?_
  rw [← statEmb_val, ← statEmb_psi u v w m K L p, Matrix.map_apply]

omit [Field K] in
/-- For finitely many elements `x_i` of a field, a valuation `ν` with values in `ℚ^N` (lex) and
a real valuation `ν'` with `ν'(x_i) = φ(ν(x_i))` for `x_i ≠ 0`, where `φ` is injective and
order preserving on the values `ν(x_i)`: `min_i ν(x_i) = v` if and only if
`min_i ν'(x_i) = φ(v)`. -/
theorem inf_spec_iff {ι E : Type*} [Fintype ι] [Nonempty ι] [Field E]
    (ν : AddValuation E (WithTop (Lex (Fin b → ℚ)))) (ν' : AddValuation E (WithTop ℝ))
    (φ : (Fin b → ℚ) → ℝ) (hφ : Function.Injective φ) (x : ι → E)
    (hval : ∀ i, x i ≠ 0 → ν' (x i) = ↑(φ (ofLex (val0 ν (x i)))))
    (hord : ∀ i j, x i ≠ 0 → x j ≠ 0 → val0 ν (x i) < val0 ν (x j) →
      φ (ofLex (val0 ν (x i))) < φ (ofLex (val0 ν (x j)))) (v : Fin b → ℚ) :
    (univ.inf fun i => ν (x i)) = ↑(toLex v) ↔ (univ.inf fun i => ν' (x i)) = ↑(φ v) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf univ univ_nonempty fun i => ν (x i)
  by_cases h0 : x i₀ = 0
  · have hall (i : ι) : x i = 0 := by
      have h := Finset.inf_le (f := fun i => ν (x i)) (mem_univ i)
      rw [hi₀, h0, AddValuation.map_zero, top_le_iff] at h
      exact (AddValuation.top_iff ν).mp h
    have h1 : (univ.inf fun i => ν (x i)) = ⊤ := by
      rw [hi₀, h0, AddValuation.map_zero]
    have h2 : (univ.inf fun i => ν' (x i)) = ⊤ :=
      eq_top_iff.mpr (Finset.le_inf fun i _ => by rw [hall i, AddValuation.map_zero])
    rw [h1, h2]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  have hmin : (univ.inf fun i => ν' (x i)) = ν' (x i₀) := by
    refine le_antisymm (Finset.inf_le (mem_univ _)) (Finset.le_inf fun i _ => ?_)
    by_cases hi : x i = 0
    · rw [hi, AddValuation.map_zero]
      exact le_top
    have hle : ν (x i₀) ≤ ν (x i) := hi₀ ▸ Finset.inf_le (f := fun i => ν (x i)) (mem_univ i)
    rw [← coe_val0 ν h0, ← coe_val0 ν hi, WithTop.coe_le_coe] at hle
    rw [hval i₀ h0, hval i hi, WithTop.coe_le_coe]
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (hord i₀ i h0 hi hlt).le
  rw [hmin, hi₀, ← coe_val0 ν h0, hval i₀ h0, WithTop.coe_inj, WithTop.coe_inj]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    rw [← hφ h]
    rfl

omit [Field K] in
/-- Corollary 5.8 for the entries of finitely many matrices `G_p` over `K(z)`: there is `ε > 0`
such that for every transcendental `δ ∈ (0, ε)`, `ω^δ` is strictly Monge and
`min_{i,j} ν((G_p)_{ij}) = ω_p` if and only if `min_{i,j} ν^δ((G_p)_{ij}) = ω_p^δ`. -/
theorem gauss_matrix_spec {σ ι E : Type*} [Fintype σ] [Fintype ι] [Nonempty ι] [Field E]
    (c : σ → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ) (hm : IsStrictMonge ω)
    (G : LowerPos n → ι → FractionRing (MvPolynomial σ E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      IsStrictMongeValue (realPriority δ b ∘ ω) ∧ ∀ p,
        ((univ.inf fun i => lexGauss c (G p i)) = ↑(toLex (ω p)) ↔
          (univ.inf fun i => trivialGauss (realPriority δ b ∘ c) (G p i)) =
            ↑(realPriority δ b (ω p))) := by
  classical
  obtain ⟨ε, hε, hcor⟩ := gauss_specialization c
    (univ.image (fun xy : LowerPos n × LowerPos n => ω xy.1 + ω xy.2) ∪
      ((univ.image fun x : LowerPos n × ι => G x.1 x.2).filter (· ≠ 0)).image
        fun f => ofLex (val0 (lexGauss c) f))
    ((univ.image fun x : LowerPos n × ι => G x.1 x.2).filter (· ≠ 0))
    fun f hf => (Finset.mem_filter.mp hf).2
  refine ⟨ε, hε, fun δ h0 hδ ht => ?_⟩
  obtain ⟨hord, hval⟩ := hcor δ h0 hδ ht
  have hR (p : LowerPos n) (i : ι) (hz : G p i ≠ 0) :
      G p i ∈ (univ.image fun x : LowerPos n × ι => G x.1 x.2).filter (· ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, i), Finset.mem_univ _, rfl⟩, hz⟩
  refine ⟨fun i k j l' hjl hli hik => ?_, fun p => ?_⟩
  · have hs (x y : LowerPos n) : ω x + ω y ∈
        univ.image (fun xy : LowerPos n × LowerPos n => ω xy.1 + ω xy.2) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
    have h := hord _ (Finset.mem_union_left _ (hs _ _)) _ (Finset.mem_union_left _ (hs _ _))
      (hm i j k l' hjl hli hik)
    simpa only [Function.comp_apply, map_add] using h
  refine inf_spec_iff (lexGauss c) (trivialGauss (realPriority δ b ∘ c)) (realPriority δ b)
    (realPriority_injective ht b) (G p) ?_ ?_ (ω p)
  · intro i hz
    exact hval _ (hR p i hz)
  · intro i j hi hj hlt
    have hi' := Finset.mem_union_right (univ.image fun xy : LowerPos n × LowerPos n =>
      ω xy.1 + ω xy.2) (Finset.mem_image_of_mem (fun f => ofLex (val0 (lexGauss c) f)) (hR p i hi))
    have hj' := Finset.mem_union_right (univ.image fun xy : LowerPos n × LowerPos n =>
      ω xy.1 + ω xy.2) (Finset.mem_image_of_mem (fun f => ofLex (val0 (lexGauss c) f)) (hR p j hj))
    exact hord _ hi' _ hj' hlt

/-- **(5.39).** There is `ε₂ > 0` such that for every transcendental `δ ∈ (0, ε₂)`, `ω^δ` is
strictly Monge and the equalities (5.37) hold if and only if `𝐝(0) = ω^δ`. -/
theorem operator_generic (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (hm : IsStrictMonge ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      IsStrictMongeValue (realPriority δ b ∘ ω) ∧
      ((∀ p : LowerPos n, (univ.inf fun ij : Fin (m + 1) × Fin (m + 1) =>
          lexGauss (opCosts u v w (m + 1) ω L)
            (opPsi α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K)
              (genY u v w (m + 1) K) (genT u v w (m + 1) K) p ij.1 ij.2)) = ↑(toLex (ω p))) ↔
        ∀ p, opMin u v w m K L ω δ 0 p = ↑(realPriority δ b (ω p))) := by
  obtain ⟨ε, hε, h⟩ := gauss_matrix_spec (opCosts u v w (m + 1) ω L) ω hm fun p
    (ij : Fin (m + 1) × Fin (m + 1)) => opPsi α α′ ζ L (genQ u v w (m + 1) K)
      (genX u v w (m + 1) K) (genY u v w (m + 1) K) (genT u v w (m + 1) K) p ij.1 ij.2
  refine ⟨ε, hε, fun δ h0 hδ ht => ⟨(h δ h0 hδ ht).1, forall_congr' fun p => ?_⟩⟩
  rw [(h δ h0 hδ ht).2 p, stat_val u v w m K L ω δ p]

end

end Counting.OpTransfer
