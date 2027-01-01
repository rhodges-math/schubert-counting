module

public import SchubertCounting.Paper.CountingRectDivOutput
public import SchubertCounting.Paper.CountingRectDivVanishing
public import SchubertCounting.Paper.CountingRectSubstitution

/-! # The rectangular test

Proposition 7.16. Let `e = 2m²s` (`rectGap m s`), `br > s e`, `bc = br - e`, and let `γ` have
multiplicative order greater than `(m+1) br + bc`. For the tuple `H` of Construction 7.6 at the
stretches `rectDivStd m bc br` and a pencil `A₀, …, A_{m-1} ∈ Mat_a(E)` of size `a ≤ s`,
`A_rect(H)` is injective if and only if `A₀, …, A_{m-1}` admit no shrunk subspace in `E^a`.
Here `E` plays the role of `𝔅_F`: a division ring, finite-dimensional over its center, with
the field `F = k` mapping into its center; a basis of `𝔅` over its center spans `𝔅_F` over
`Cent(𝔅_F)` (`rectDiv_center_finiteDimensional`).

The forward implication is Lemma 7.2. For the converse, a nonzero kernel matrix `U` gives the
space `V` of the proof; (7.19), (7.20), (7.22) and (7.23) contradict Lemma 7.8 applied to `V`
with `d = bc + br`.
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite Polynomial SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {m a bc br s : ℕ}

/-- A basis of `𝔅` over its center spans `𝔅_F` over `Cent(𝔅_F)`: if `E` is spanned by the
products `φ(b) f` of the image of a ring map `φ : B → E` preserving centers and central
scalars `f ∈ k`, and `B` is finite-dimensional over its center, then so is `E`. -/
theorem rectDiv_center_finiteDimensional {B : Type*} [DivisionRing B]
    [FiniteDimensional (Subring.center B) B] (φ : B →+* E)
    (hφ : ∀ c ∈ Subring.center B, φ c ∈ Subring.center E)
    (hspan : ∀ e : E, ∃ (n : ℕ) (b : Fin n → B) (f : Fin n → k),
      e = ∑ i, φ (b i) * algebraMap k E (f i)) :
    FiniteDimensional (Subring.center E) E := by
  classical
  let β := Module.finBasis (Subring.center B) B
  refine ⟨⟨Finset.univ.image (fun l => φ (β l)), ?_⟩⟩
  refine eq_top_iff.mpr fun e _ => ?_
  obtain ⟨n, b, f, rfl⟩ := hspan e
  refine Submodule.sum_mem _ fun i _ => ?_
  have hb : b i = ∑ l, (β.repr (b i) l : B) * β l := by
    conv_lhs => rw [← β.sum_repr (b i)]
    rfl
  rw [hb, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun l _ => ?_
  have hc : φ (β.repr (b i) l) * algebraMap k E (f i) ∈ Subring.center E :=
    Subring.mul_mem _ (hφ _ (β.repr (b i) l).2)
      (Subring.mem_center_iff.mpr fun g => (Algebra.commutes (f i) g).symm)
  have he : φ ((β.repr (b i) l : B) * β l) * algebraMap k E (f i) =
      (⟨_, hc⟩ : Subring.center E) • φ (β l) := by
    rw [Algebra.smul_def, map_mul, mul_assoc, ← Algebra.commutes (f i) (φ (β l)), ← mul_assoc]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The stretches of `rectDivStd m bc br` satisfy the row bound (7.4) when `br > s e` and
`bc = br - e`. -/
theorem rectDivStd_rowBound (hs : 0 < s) (hbr : s * rectGap m s < br)
    (hbc : bc = br - rectGap m s) : rectRowBound s br bc := by
  have h := rectGap_width (l := m) hs hbr
  rw [← hbc] at h
  obtain ⟨hw, hle⟩ := h
  refine ⟨hle, ?_⟩
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have he : (1 - 1 / (s : ℚ)) * br = br - br / s := by ring
  rw [he] at hw
  linarith

/-- **(7.23).** If `t ≤ m u` and `u ≤ s`, then `2t² ≤ 2m²u² ≤ 2m²su = e u`. -/
theorem rectDiv_dimension_bound {t u : ℕ} (htu : t ≤ m * u) (hus : u ≤ s) :
    2 * t ^ 2 ≤ 2 * m ^ 2 * u ^ 2 ∧ 2 * m ^ 2 * u ^ 2 ≤ 2 * m ^ 2 * s * u ∧
      2 * m ^ 2 * s * u = rectGap m s * u := by
  refine ⟨?_, ?_, by unfold rectGap; ring⟩
  · have h := Nat.pow_le_pow_left htu 2
    rw [mul_pow] at h
    calc 2 * t ^ 2 ≤ 2 * (m ^ 2 * u ^ 2) := Nat.mul_le_mul_left 2 h
      _ = 2 * m ^ 2 * u ^ 2 := by ring
  · have h : u ^ 2 ≤ s * u := by
      rw [sq]
      exact Nat.mul_le_mul_right u hus
    calc 2 * m ^ 2 * u ^ 2 ≤ 2 * m ^ 2 * (s * u) := Nat.mul_le_mul_left _ h
      _ = 2 * m ^ 2 * s * u := by ring

/-- A sum over the stretches of Construction 7.6. -/
theorem RectSlot.sum_eq {M : Type*} [AddCommMonoid M] (f : RectSlot m → M) :
    ∑ S, f S = f .input + (f .output + ∑ i, f (.priv i)) := by
  rw [← Fintype.sum_equiv RectSlot.equiv.symm (fun o => f (RectSlot.equiv.symm o)) f
    (fun _ => rfl), Fintype.sum_option, Fintype.sum_option]
  rfl

/-- The element `γ` of `k` as an element of the center of `E`. -/
def rectDivCentral (γ : k) : Subring.center E :=
  ⟨algebraMap k E γ, Subring.mem_center_iff.mpr fun g => (Algebra.commutes γ g).symm⟩

private theorem rectDivCentral_val (γ : k) :
    algebraMap (Subring.center E) E (rectDivCentral γ) = algebraMap k E γ := rfl

private theorem rectDivCentral_pow (γ : k) (n : ℕ) :
    ((rectDivCentral (E := E) γ ^ n : Subring.center E) : E) = algebraMap k E (γ ^ n) := by
  rw [map_pow]
  rfl

private theorem rectDivCentral_vanish (γ : k) (V : Submodule E E[X]) (b n : ℕ) :
    rectPolyVanish V (foldedNodes (rectDivCentral (E := E) γ) b n) =
      rectPolyVanish V (foldedNodes γ b n) := by
  ext f
  simp only [rectPolyVanish, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> funext j <;> have := congrFun h j <;>
    simpa [rectPolyEval, foldedNodes, rectDivCentral_val] using this

private theorem rectDivCentral_finrank (γ : k) (V : Submodule E E[X]) (b n : ℕ) :
    finrank E (rectPolyVanish V (foldedNodes (rectDivCentral (E := E) γ) b n)) =
      finrank E (rectPolyVanish V (foldedNodes γ b n)) := by
  rw [rectDivCentral_vanish]

private theorem rectDivCentral_orderOf (γ : k) :
    orderOf (rectDivCentral (E := E) γ) = orderOf γ := by
  have h1 := orderOf_injective (Subring.center E).subtype.toMonoidHom Subtype.val_injective
    (rectDivCentral (E := E) γ)
  have h2 := orderOf_injective (algebraMap k E).toMonoidHom (algebraMap k E).injective γ
  exact h1.symm.trans h2

private theorem rect_rank_pos' (U : Matrix (Fin a) (Fin bc) E) (hU : U ≠ 0) :
    0 < rightRank U := by
  classical
  by_contra! hz
  have hr : LinearMap.range (mulVecRight U) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  apply hU
  ext i j
  have hj : mulVecRight U (Pi.single j 1) ∈ LinearMap.range (mulVecRight U) :=
    LinearMap.mem_range_self _ _
  rw [hr, Submodule.mem_bot] at hj
  simpa [mulVecRight_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hj i

/-- The converse direction of Proposition 7.16: without shrunk subspaces, `A_rect(H)` is
injective. -/
theorem rectDiv_injective_of_noLoss [FiniteDimensional (Subring.center E) E] (γ : k)
    (hm : 0 < m) (hs : 0 < s) (hbr : s * rectGap m s < br) (hbc : bc = br - rectGap m s)
    (hγ : (m + 1) * br + bc < orderOf γ) (A : Fin m → Matrix (Fin a) (Fin a) E) (ha : a ≤ s)
    (hU : ∀ W : Submodule Eᵐᵒᵖ (Fin a → E), finrank Eᵐᵒᵖ W ≤ finrank Eᵐᵒᵖ (imgSum A W)) :
    Function.Injective (mulVecRight (foldedTensor A (rectDivSubst (rectDivStd m bc br) γ))) := by
  set L := rectDivStd m bc br with hLdef
  have hL : L.Distinct γ := rectDivStd_distinct γ hγ
  have hgap : br = bc + rectGap m s := by
    have h := rectGap_add (l := m) hs hbr
    rw [← hbc] at h
    unfold rectGap
    exact h
  have hms : m * s < br := by
    have h1 : 1 ≤ 2 * m * s := Nat.mul_pos (Nat.mul_pos two_pos hm) hs
    have : m * s ≤ s * rectGap m s := by
      calc m * s = m * s * 1 := (mul_one _).symm
        _ ≤ m * s * (2 * m * s) := Nat.mul_le_mul_left _ h1
        _ = s * rectGap m s := by unfold rectGap; ring
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hv0
  -- the kernel matrix `U` and (7.18)
  let u : Fin L.bc → Fin a → E := (rectGroup a L.bc).symm v
  have hvu : rectGroup a L.bc u = v := (rectGroup a L.bc).apply_symm_apply v
  let U : Matrix (Fin a) (Fin L.bc) E := Matrix.of fun q r => u r q
  have hk : ∑ i, A i * U * ((rectDivSubst L γ i).map (algebraMap k E))ᵀ = 0 :=
    rectDiv_kernel_eq A (rectDivSubst L γ) u (by rw [hvu]; exact hv)
  have hU0 : U ≠ 0 := by
    intro h
    apply hv0
    rw [← hvu]
    funext ⟨q, r⟩
    exact congrFun (congrFun h q) r
  have hu1 : 0 < rightRank U := rect_rank_pos' U hU0
  have hua : rightRank U ≤ a :=
    (Submodule.finrank_le _).trans_eq (finrank_columns.trans (Fintype.card_fin a))
  -- (7.19), (7.20), (7.22), (7.23)
  obtain ⟨hut, htm⟩ := rectDiv_interpolant_dims hm hL U
  have hin := rectDiv_input_stretch hm hL U
  have hlong := rectDiv_long_stretches hm hL A U hU hk
  obtain ⟨h23a, h23b, h23c⟩ := rectDiv_dimension_bound htm (hua.trans ha)
  -- Lemma 7.8 for `V` over the center, with `d = bc + br`
  have hdeg : rectDivSpace L γ U ≤ degreeLT E (bc + br) :=
    rectDivSpace_degree hL U (n := br) fun _ => le_rfl
  have hd : 0 < bc + br := by omega
  have hord : bc + br ≤ orderOf (rectDivCentral (E := E) γ) := by
    rw [rectDivCentral_orderOf]
    have : br ≤ (m + 1) * br := Nat.le_mul_of_pos_left br (Nat.succ_pos m)
    omega
  have hdistc : Function.Injective fun w : (S : RectSlot m) × Fin (L.len S) =>
      rectDivCentral (E := E) γ ^ (L.start w.1 + w.2.val) := by
    intro w w' h
    apply hL
    have h' := congrArg (fun x : Subring.center E => (x : E)) h
    simp only [rectDivCentral_pow] at h'
    exact (algebraMap k E).injective h'
  have hγ0 : rectDivCentral (E := E) γ ≠ 0 := fun h =>
    not_isUnit_zero (h ▸ (orderOf_pos_iff.1 (by omega : 0 < orderOf
      (rectDivCentral (E := E) γ))).isUnit)
  have h78 := rectDiv_vanishing_int (rectDivCentral (E := E) γ) hd hγ0 (Or.inr hord) L.start
    L.len hdistc (rectDivSpace L γ U) hdeg
  simp only [rectDivCentral_finrank] at h78
  rw [RectSlot.sum_eq] at h78
  set t := finrank E (rectDivSpace L γ U)
  set uu := rightRank U
  set Xin := finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivIn L γ))
  set Xout := finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivOut L γ))
  set Xp := fun i => finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivPriv L γ i))
  have h78' : ((bc : ℤ) - t + 1) * Xin + (((br : ℤ) - t + 1) * Xout +
      ∑ i, ((br : ℤ) - t + 1) * Xp i) ≤ t * (((bc + br : ℕ) : ℤ) - 1) := h78
  rw [← Finset.mul_sum] at h78'
  have hXin : (Xin : ℤ) = t - uu := by
    rw [hin, Nat.cast_sub hut]
  have hX : (t : ℤ) + uu ≤ Xout + ∑ i, (Xp i : ℤ) := by exact_mod_cast hlong
  have htbr : (t : ℤ) < br := by
    have : t ≤ m * s := htm.trans (Nat.mul_le_mul_left m (hua.trans ha))
    exact_mod_cast (show t < br by omega)
  have h1 : ((br : ℤ) - t + 1) * (t + uu) ≤ ((br : ℤ) - t + 1) * (Xout + ∑ i, (Xp i : ℤ)) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have h23 : (2 : ℤ) * t ^ 2 ≤ ((br : ℤ) - bc) * uu := by
    have h := h23a.trans (h23b.trans h23c.le)
    have hge : ((rectGap m s : ℕ) : ℤ) = (br : ℤ) - bc := by
      rw [hgap]
      push_cast
      ring
    calc (2 : ℤ) * t ^ 2 ≤ ((rectGap m s * uu : ℕ) : ℤ) := by exact_mod_cast h
      _ = ((br : ℤ) - bc) * uu := by rw [Nat.cast_mul, hge]
  rw [hXin] at h78'
  push_cast at h78'
  have hu1' : (1 : ℤ) ≤ uu := by exact_mod_cast hu1
  have hut' : (uu : ℤ) ≤ t := by exact_mod_cast hut
  nlinarith

/-- **Proposition 7.16** (rectangular test). Let `e = 2m²s`, `br > s e`, `bc = br - e`, and let
`γ ∈ k` have multiplicative order greater than `(m+1) br + bc`; let `E` (the ring `𝔅_F`) be
finite-dimensional over its center. For the tuple `H` of Construction 7.6 at the stretches
`rectDivStd m bc br` and `A₀, …, A_{m-1} ∈ Mat_a(E)` with `a ≤ s`, `A_rect(H)` is injective
if and only if `A₀, …, A_{m-1}` admit no shrunk subspace in `E^a`. -/
theorem rectDiv_test [FiniteDimensional (Subring.center E) E] (γ : k) (hm : 0 < m)
    (hs : 0 < s) (hbr : s * rectGap m s < br) (hbc : bc = br - rectGap m s)
    (hγ : (m + 1) * br + bc < orderOf γ) (A : Fin m → Matrix (Fin a) (Fin a) E) (ha : a ≤ s) :
    Function.Injective (mulVecRight (foldedTensor A (rectDivSubst (rectDivStd m bc br) γ))) ↔
      ∀ U : Submodule Eᵐᵒᵖ (Fin a → E), ¬ rectShrunk A U := by
  constructor
  · intro hinj
    exact rectDiv_obstruction A _ ha (rectDivStd_rowBound hs hbr hbc) hinj
  · intro hU
    exact rectDiv_injective_of_noLoss γ hm hs hbr hbc hγ A ha fun W => not_lt.mp (hU W)

end Counting
