module

public import SchubertCounting.Paper.CountingRectDivFolded

/-! # The polynomial vanishing bound

Lemma 7.8. Let `E` be a division ring, finite-dimensional over a field `k` of central scalars
(the center of `E` in the text), and let `γ ∈ k^×` have multiplicative order at least `d`.
Let `𝒮` be a finite collection of stretches of consecutive powers of `γ` whose entries are
pairwise distinct, and let `V ⊆ E[x]` be a `t`-dimensional left subspace of polynomials of
degree below `d`. With `V_S = {f ∈ V | f|_S = 0}` (`rectPolyVanish`), (7.9) holds:
`∑_{S ∈ 𝒮} (|S| - t + 1) dim V_S ≤ t (d - 1)`.

The proof is the folded Wronskian. For a stretch `S` and a basis of `V` whose first
`dim V_S` members span `V_S`, the change of basis `C` satisfies (7.14): the first `dim V_S`
rows of `C M(α)` vanish at each of the first `|S| - t + 1` entries `α` of `S`. The
corresponding `r dim V_S` rows of `Ĉ M̂(x)` vanish at `α`, and since `det Ĉ` is a nonzero
constant, (7.15) `(x - α)^{r dim V_S}` divides `det M̂(x)`. Summing over the distinct starting
points and comparing with (7.13) gives (7.9). Stretches of length below `t` contribute no
starting points.
-/

@[expose] public section

namespace Counting

open Polynomial Matrix Module

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]

/-- **(7.14)**, first two equalities: the `(i, j)` entry of `C M(α)` is
`∑ₗ C_{il} gₗ(γʲ α)`, the value at `γʲ α` of the `i`-th member `∑ₗ C_{il} gₗ` of the new
family. -/
theorem rectDivFolded_window {t : ℕ} (γ α : k) (g : Fin t → E[X])
    (C : Matrix (Fin t) (Fin t) E) (i j : Fin t) :
    ((C.map Polynomial.C * rectDivFolded γ g) i j).eval (algebraMap k E α) =
      (∑ l, C i l • g l).eval (algebraMap k E (γ ^ (j : ℕ) * α)) := by
  rw [Matrix.mul_apply, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, eval_C_mul, eval_smul, smul_eq_mul]
  simp only [rectDivFolded, Matrix.of_apply]
  rw [rectDivScale_eval]

variable [FiniteDimensional k E]

/-- **(7.15).** Let `g₁, …, g_t` span the `t`-dimensional space `V` and let `W ⊆ V` consist of
polynomials vanishing at `γʲ α` for `0 ≤ j < t`. Then `(x - α)^{r dim W}` divides
`det M̂(x)`. -/
theorem rectDiv_window_dvd (γ : k) {t : ℕ} (g : Fin t → E[X]) (V W : Submodule E E[X])
    (hspan : Submodule.span E (Set.range g) = V) (ht : t = finrank E V) (hW : W ≤ V) (α : k)
    (hvan : ∀ f ∈ W, ∀ j : Fin t, f.eval (algebraMap k E (γ ^ (j : ℕ) * α)) = 0) :
    (X - C α) ^ (finrank k E * finrank E W) ∣ (rectDivHat k (rectDivFolded γ g)).det := by
  classical
  have hVfin : FiniteDimensional E V := hspan ▸ Module.Finite.span_of_finite E (Set.finite_range g)
  have hWfin : FiniteDimensional E W := Submodule.finiteDimensional_of_le hW
  -- a basis of `V` whose first members form a basis of `W`
  let bW := Module.finBasis E W
  let w : Fin (finrank E W) → V := fun q => Submodule.inclusion hW (bW q)
  have hli : LinearIndependent E w :=
    bW.linearIndependent.map' _ (Submodule.ker_inclusion W V hW)
  have hs := hli.linearIndepOn_id
  let B := Basis.extend hs
  let ι' := ↥(hs.extend (Set.subset_univ _))
  let _ : Fintype ι' := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card ι' = t := by rw [ht, Module.finrank_eq_card_basis B]
  let σ : ι' ≃ Fin t := Fintype.equivFinOfCardEq hcard
  have hB (x : ι') : (B x : V) = x := by rw [Basis.coe_extend]
  let xq : Fin (finrank E W) → ι' := fun q => ⟨w q, hs.subset_extend _ ⟨q, rfl⟩⟩
  have hgV (l : Fin t) : g l ∈ V := hspan ▸ Submodule.subset_span ⟨l, rfl⟩
  -- the change of basis `C` and its right inverse `C'`
  have hcoef (x : ι') : ∃ c : Fin t → E, ∑ l, c l • g l = ((B x : V) : E[X]) := by
    have hx : ((B x : V) : E[X]) ∈ Submodule.span E (Set.range g) := hspan ▸ (B x).2
    exact (Submodule.mem_span_range_iff_exists_fun E).mp hx
  let C : Matrix (Fin t) (Fin t) E := fun i l => Classical.choose (hcoef (σ.symm i)) l
  have hC (i : Fin t) : ∑ l, C i l • g l = ((B (σ.symm i) : V) : E[X]) :=
    Classical.choose_spec (hcoef (σ.symm i))
  let C' : Matrix (Fin t) (Fin t) E := fun l i => B.repr ⟨g l, hgV l⟩ (σ.symm i)
  have hCC : C * C' = 1 := by
    ext i i'
    have hv : B (σ.symm i) = ∑ l, C i l • (⟨g l, hgV l⟩ : V) := by
      apply Subtype.ext
      rw [← hC i, Submodule.coe_sum]
      rfl
    have h := congrArg (fun v => B.repr v (σ.symm i')) hv
    simp only [Basis.repr_self, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      _root_.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h, Finsupp.single_apply]
    simp only [σ.symm.injective.eq_iff]
    exact if_congr eq_comm rfl rfl
  -- `det Ĉ` is a unit
  have hunit : IsUnit (rectDivHat k (C.map Polynomial.C)).det := by
    have h1 : rectDivHat k (C.map Polynomial.C) * rectDivHat k (C'.map Polynomial.C) = 1 := by
      rw [← rectDivHat_mul, ← Matrix.map_mul, hCC, Matrix.map_one _ (map_zero _) (map_one _),
        rectDivHat_one]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  -- the rows of `Ĉ M̂` coming from `W` vanish at `α`
  let P : Finset (Fin t × Fin (finrank k E)) :=
    (Finset.univ.image fun q => σ (xq q)) ×ˢ Finset.univ
  have hxq : Function.Injective fun q => σ (xq q) := by
    intro q q' h
    have h' := congrArg Subtype.val (σ.injective h)
    exact hli.injective h'
  have hPcard : P.card = finrank k E * finrank E W := by
    rw [Finset.card_product, Finset.card_image_of_injective _ hxq, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hrows : ∀ p ∈ P, ∀ q, (rectDivHat k (C.map Polynomial.C * rectDivFolded γ g) p q).eval α
      = 0 := by
    rintro ⟨i, a⟩ hp ⟨j, b⟩
    obtain ⟨hi, -⟩ := Finset.mem_product.mp hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hi
    rw [rectDivHat_apply, rectDivHatPoly_eval, rectDivFolded_window, hC, Equiv.symm_apply_apply,
      hB]
    have hx : ((xq q : V) : E[X]) = (bW q : E[X]) := rfl
    rw [hx, hvan _ (bW q).2 j, map_zero, Matrix.zero_apply]
  have hdvd := rectDiv_rows_dvd_det _ P α hrows
  rw [hPcard, rectDivHat_mul, Matrix.det_mul] at hdvd
  exact (hunit.dvd_mul_left).mp hdvd

/-- The bound of Lemma 7.8 with truncated subtraction: a stretch of length `n < t` contributes
`(n + 1 - t) dim V_S = 0`. -/
theorem rectDiv_vanishing_trunc {ι : Type*} [Fintype ι] (γ : k) {d : ℕ}
    (hγ0 : γ ≠ 0) (hγ : orderOf γ = 0 ∨ d ≤ orderOf γ) (start len : ι → ℕ)
    (hdist : Function.Injective fun w : (i : ι) × Fin (len i) => γ ^ (start w.1 + w.2.val))
    (V : Submodule E E[X]) (hV : V ≤ degreeLT E d) :
    ∑ i, (len i + 1 - finrank E V) *
        finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i))) ≤
      finrank E V * (d - 1) := by
  classical
  obtain ⟨t, g, deg, ht, hspan, hinj, hdeg, hupper, hlead⟩ := rectDiv_echelon V hV
  have hVfin : FiniteDimensional E V := hspan ▸ Module.Finite.span_of_finite E (Set.finite_range g)
  rw [← ht]
  let D : ι → ℕ := fun i => finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i)))
  have hDle (i : ι) : D i ≤ t := ht ▸ Submodule.finrank_mono inf_le_left
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hz (i : ι) : D i = 0 := Nat.eq_zero_of_le_zero (ht0 ▸ hDle i)
    simp only [D] at hz
    simp [hz, ht0]
  -- the folded determinant
  have hdistDeg : Function.Injective fun i => γ ^ deg i := by
    intro i j hij
    rcases hγ with h0 | hγ
    · have hu : orderOf (Units.mk0 γ hγ0) = 0 := by rw [← orderOf_units]; exact h0
      refine hinj ((pow_inj_iff_of_orderOf_eq_zero hu).1 (Units.ext ?_))
      simpa using hij
    · exact hinj (pow_injOn_Iio_orderOf ((hdeg i).trans_le hγ) ((hdeg j).trans_le hγ) hij)
  obtain ⟨hdet, hnat, hbound⟩ := rectDivFolded_det γ g deg hdeg hupper hlead hdistDeg
  -- the starting points of the windows
  let α : ((i : ι) × Fin (len i + 1 - t)) → k := fun w => γ ^ (start w.1 + w.2.val)
  have hα : Function.Injective α := by
    rintro ⟨i, m⟩ ⟨i', m'⟩ h
    have hm := m.isLt
    have hm' := m'.isLt
    have h' := @hdist ⟨i, ⟨m.val, by omega⟩⟩ ⟨i', ⟨m'.val, by omega⟩⟩ h
    obtain ⟨hii, hmm⟩ := Sigma.mk.inj_iff.mp h'
    subst hii
    have := congrArg Fin.val (eq_of_heq hmm)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
  have hwin (w : (i : ι) × Fin (len i + 1 - t)) :
      (X - C (α w)) ^ (finrank k E * D w.1) ∣ (rectDivHat k (rectDivFolded γ g)).det := by
    refine rectDiv_window_dvd γ g V _ hspan ht inf_le_left (α w) fun f hf j => ?_
    have hm := w.2.isLt
    have hj := j.isLt
    have h0 := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2)
      ⟨w.2.val + j.val, by omega⟩
    have he : γ ^ (j : ℕ) * α w =
        foldedNodes γ (start w.1) (len w.1) ⟨w.2.val + j.val, by omega⟩ := by
      simp only [α, foldedNodes, ← pow_add]
      congr 1
      omega
    rw [he]
    exact h0
  have hsum := rectDiv_sum_mult_le _ hdet α hα _ hwin
  rw [hnat] at hsum
  have hr : 0 < finrank k E := Module.finrank_pos
  have hsum' : finrank k E * ∑ i, (len i + 1 - t) * D i ≤ finrank k E * (t * (d - 1)) := by
    refine le_trans ?_ (hsum.trans hbound)
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  exact Nat.le_of_mul_le_mul_left hsum' hr

/-- **Lemma 7.8** ((7.9)). Let `E` be finite-dimensional over the field `k` of central scalars,
`γ ≠ 0` of multiplicative order at least `d` (infinite order, `ord γ = 0`, is allowed), and let the
stretches `S_i = (γ^{aᵢ}, …, γ^{aᵢ+nᵢ-1})` have pairwise distinct entries. For a `t`-dimensional
left subspace `V ⊆ E[x]` of polynomials of degree below `d`,
`∑_{nᵢ ≥ t} (nᵢ - t + 1) dim V_{Sᵢ} ≤ t (d - 1)`. -/
theorem rectDiv_polynomial_vanishing {ι : Type*} [Fintype ι] (γ : k) {d : ℕ}
    (hγ0 : γ ≠ 0) (hγ : orderOf γ = 0 ∨ d ≤ orderOf γ) (start len : ι → ℕ)
    (hdist : Function.Injective fun w : (i : ι) × Fin (len i) => γ ^ (start w.1 + w.2.val))
    (V : Submodule E E[X]) (hV : V ≤ degreeLT E d) :
    ∑ i ∈ Finset.univ.filter (fun i => finrank E V ≤ len i), (len i - finrank E V + 1) *
        finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i))) ≤
      finrank E V * (d - 1) := by
  classical
  refine le_trans (le_of_eq ?_) (rectDiv_vanishing_trunc γ hγ0 hγ start len hdist V hV)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · congr 1
    omega
  · rw [show len i + 1 - finrank E V = 0 by omega, zero_mul]

/-- Lemma 7.8 over the integers, summed over all stretches: a stretch of length `n < t`
contributes the nonpositive term `(n - t + 1) dim V_S`. -/
theorem rectDiv_vanishing_int {ι : Type*} [Fintype ι] (γ : k) {d : ℕ} (hd : 0 < d)
    (hγ0 : γ ≠ 0) (hγ : orderOf γ = 0 ∨ d ≤ orderOf γ) (start len : ι → ℕ)
    (hdist : Function.Injective fun w : (i : ι) × Fin (len i) => γ ^ (start w.1 + w.2.val))
    (V : Submodule E E[X]) (hV : V ≤ degreeLT E d) :
    ∑ i, ((len i : ℤ) - finrank E V + 1) *
        finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i))) ≤
      finrank E V * ((d : ℤ) - 1) := by
  have hnatb := rectDiv_vanishing_trunc γ hγ0 hγ start len hdist V hV
  calc ∑ i, ((len i : ℤ) - finrank E V + 1) *
          (finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i))) : ℤ) ≤
        ∑ i, (((len i + 1 - finrank E V) *
          finrank E (rectPolyVanish V (foldedNodes γ (start i) (len i))) : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ ≤ ((finrank E V * (d - 1) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hnatb
    _ = finrank E V * ((d : ℤ) - 1) := by
        push_cast [Nat.cast_sub (show 1 ≤ d from hd)]
        ring
