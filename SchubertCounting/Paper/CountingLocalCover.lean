module

public import SchubertCounting.Paper.CountingLocalCoverPos
public import SchubertCounting.Paper.CountingLocalChartInj

/-!
# The chart covers the tangent space of `R_{a,z}`

The chart (2.25) is a parametrization of a neighbourhood in `R_{a,z}`, so its differential
maps onto the tangent space of `R_{a,z}` at `F = X P_z`: every upper orbit tangent `N gA` that is
also a lower orbit tangent (both modulo `gA 𝔟⁺`) is a chart variation
(`chartTangentCover_chart`, and `chartTangentCover` for the interface `ChartTangentCover`).
The proof counts dimensions: the chart variations form a space of dimension
`ℓ(a) - ℓ(z) + dim 𝒮⁺` in the upper matrices (`chartDiff_upper`, injectivity
`chartDiff_eq_zero_of_upper`), and they lie in `𝔟⁺ ∩ (𝔟⁻ + gA 𝔟⁺ gA⁻¹)`, whose dimension is at
most the same number by transversality (`finrank_upper_inf_sup`, `𝔟⁺ + 𝔟⁻ = 𝔤𝔩_n`).
-/

@[expose] public section

namespace Counting

open Matrix Module BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n h : ℕ}

/-- The chart differential `ξ ↦ δ(X P_z)` as a linear map of the chart directions. -/
def chartLin (a z : Equiv.Perm (Fin n)) (q : ℕ → Matrix (Fin h) (Fin h) K) :
    (Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun ξ := chartDiff (insertionWord a) (scanChoices a z) q (extendZero ξ)
  map_add' ξ ξ' := by
    have e := extendZero_lincomb (1 : K) ξ ξ'
    simp only [one_smul] at e
    rw [e]
    have c := chartDiff_lincomb (insertionWord a) (scanChoices a z) q (extendZero ξ)
      (extendZero ξ') (1 : K)
    simp only [one_smul] at c
    exact c
  map_smul' t ξ := by
    have e := extendZero_lincomb t ξ 0
    simp only [add_zero] at e
    have z0 : extendZero (0 : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) = fun _ => 0 :=
      funext fun k => by unfold extendZero; split_ifs <;> rfl
    rw [z0] at e
    simp only [add_zero] at e
    rw [e, RingHom.id_apply]
    have c := chartDiff_lincomb (insertionWord a) (scanChoices a z) q (extendZero ξ)
      (fun _ => 0) t
    simp only [add_zero, chartDiff_zero] at c
    exact c

/-- Left and right multiplication by fixed block matrices, composed with a linear map. -/
def sandwich {V : Type*} [AddCommGroup V] [Module K V]
    (A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K))
    (f : V →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    V →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun v := A * f v * B
  map_add' v w := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t v := by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `sandwich A B f` is injective if `A`, `B` have left and right inverses and `f` is. -/
theorem sandwich_injective {V : Type*} [AddCommGroup V] [Module K V]
    {A Ai B Bi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hA : Ai * A = 1) (hB : B * Bi = 1)
    {f : V →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hf : Function.Injective f) : Function.Injective (sandwich A B f) := fun v w e => by
  apply hf
  have e' := congrArg (fun M => Ai * M * Bi) e
  simp only [sandwich, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc, hB, Matrix.mul_one]
    at e'
  simpa only [← Matrix.mul_assoc Ai A, hA, Matrix.one_mul] using e'

/-- `2 N = n² + n`. -/
theorem two_mul_numLower (n : ℕ) : 2 * numLower n = n * n + n := by
  have h1 : numLower n = n * (n + 1) / 2 :=
    (Fintype.card_congr (Equiv.refl _)).trans (card_lowerIdx n)
  rw [h1, mul_comm, Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd]
  ring

/-- **The chart covers the tangent space** for the chart (2.25) of `R_{a,z}` at invertible
parameters: every `N gA` with `N` upper that is also `N' gA` modulo `gA 𝔟⁺` with `N'` lower is a
chart variation modulo `gA 𝔟⁺`. -/
theorem chartTangentCover_chart {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q : ℕ → Matrix (Fin h) (Fin h) K}
    (hq : ∀ k, IsUnit (q k)) {N N' β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hN : IsUpper N) (hN' : IsLowerTri N') (hβ : IsUpper β)
    (e : N * chartMatrix a z q = N' * chartMatrix a z q + chartMatrix a z q * β) :
    ∃ (ξ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K)
      (β' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)), IsUpper β' ∧
      chartDiff (insertionWord a) (scanChoices a z) q (extendZero ξ) =
        N * chartMatrix a z q + chartMatrix a z q * β' := by
  set G := chartMatrix a z q
  set X := shearX a z q
  set Xi := shearXInv a z q
  have hX := isLowerUni_shearX (Q := Matrix (Fin h) (Fin h) K) hz q
  have hXi := isLowerUni_shearXInv (Q := Matrix (Fin h) (Fin h) K) hz q
  have hXl : Xi * X = 1 := shearXInv_mul_shearX a z q
  have hXr : X * Xi = 1 := shearX_mul_shearXInv a z q
  have hG : G = X * permBlock z := chartMatrix_eq hz q
  have hP : (permBlock z⁻¹ * permBlock z : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 1
    := by rw [permBlock_mul, inv_mul_cancel, permBlock_one]
  have hP' : (permBlock z * permBlock z⁻¹ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 1
    := by rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  set Gi := permBlock z⁻¹ * Xi
  have hl : Gi * G = 1 := by
    rw [hG, Matrix.mul_assoc, ← Matrix.mul_assoc Xi, hXl, Matrix.one_mul, hP]
  have hr : G * Gi = 1 := by
    rw [hG, Matrix.mul_assoc, ← Matrix.mul_assoc (permBlock z), hP', Matrix.one_mul, hXr]
  obtain ⟨b₁, b₂, hb₁, hb₂, hGb⟩ := inUpperOrbit_chartMatrix a z hq
  obtain ⟨b₁i, hb₁i, hl₁, hr₁⟩ := hb₁.exists_inv
  obtain ⟨b₂i, hb₂i, hl₂, hr₂⟩ := hb₂.exists_inv
  have hPa : (permBlock a * permBlock a⁻¹ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 1
    := by rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  -- the chart variations, paired with their upper parts
  let S : Submodule K ((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :=
    { carrier := {s | IsUpper s.2 ∧ ∃ β', IsUpper β' ∧ chartLin a z q s.1 = s.2 * G + G * β'}
      add_mem' := by
        rintro s t ⟨hs, β₁, h₁, e₁⟩ ⟨ht, β₂, h₂, e₂⟩
        refine ⟨fun r c hrc => by rw [Prod.snd_add, Matrix.add_apply, hs r c hrc, ht r c hrc,
          add_zero], β₁ + β₂, fun r c hrc => by rw [Matrix.add_apply, h₁ r c hrc, h₂ r c hrc,
          add_zero], ?_⟩
        simp only [Prod.fst_add, Prod.snd_add, map_add, e₁, e₂, Matrix.add_mul, Matrix.mul_add]
        abel
      zero_mem' := ⟨fun r c _ => rfl, 0, fun r c _ => rfl, by simp⟩
      smul_mem' := by
        rintro t s ⟨hs, β₁, h₁, e₁⟩
        refine ⟨fun r c hrc => by rw [Prod.smul_snd, Matrix.smul_apply, hs r c hrc, smul_zero],
          t • β₁, fun r c hrc => by rw [Matrix.smul_apply, h₁ r c hrc, smul_zero], ?_⟩
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, e₁, Matrix.smul_mul,
          Matrix.mul_smul, smul_add] }
  let π₁ := (LinearMap.fst K _ _).comp S.subtype
  let π₂ := (LinearMap.snd K _ _).comp S.subtype
  have hπ₁ : Function.Surjective π₁ := fun ξ => by
    obtain ⟨N₀, β₀, hN₀, hβ₀, e₀⟩ := chartDiff_upper a z hq (extendZero ξ)
    exact ⟨⟨(ξ, N₀), hN₀, β₀, hβ₀, e₀⟩, rfl⟩
  have hπ₂ : Function.Injective π₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨ξ, N₀⟩, hN₀, β₀, hβ₀, e₀⟩ h0
    change N₀ = 0 at h0
    rw [h0, Matrix.zero_mul, zero_add] at e₀
    have hξ : ξ = 0 := funext fun j => by
      have := chartDiff_eq_zero_of_upper hz hq hβ₀ e₀ j.1 j.2
      simpa [extendZero, j.2] using this
    subst hξ h0
    rfl
  -- the upper stabilizer `b₁ 𝒮⁺ b₁⁻¹` inside the kernel of `π₁`
  let κ := sandwich b₁ b₁i (upperAllowedEmb (K := K) (h := h) a)
  have hκS : ∀ f, ((0 : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K), κ f) ∈ S := fun f => by
    set E := upperAllowedEmb (K := K) (h := h) a f
    refine ⟨(hb₁.1.mul (isUpper_upperAllowedEmb a f)).mul hb₁i.1,
      -(b₂i * (permBlock a⁻¹ * E * permBlock a) * b₂), fun r c hrc => by
        rw [Matrix.neg_apply, ((hb₂i.1.mul (isUpper_conj_upperAllowedEmb a f)).mul hb₂.1) r c hrc,
          neg_zero], ?_⟩
    rw [map_zero]
    change 0 = b₁ * E * b₁i * G + G * -(b₂i * (permBlock a⁻¹ * E * permBlock a) * b₂)
    rw [show G = b₁ * permBlock a * b₂ from hGb, Matrix.mul_neg, ← sub_eq_add_neg, eq_comm,
      sub_eq_zero]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b₁i b₁, hl₁, Matrix.one_mul, ← Matrix.mul_assoc b₂ b₂i, hr₂,
      Matrix.one_mul, ← Matrix.mul_assoc (permBlock a) (permBlock a⁻¹), hPa, Matrix.one_mul]
  let κ' : (UpperAllowed a → Matrix (Fin h) (Fin h) K) →ₗ[K] S :=
    LinearMap.codRestrict S ((LinearMap.inr K _ _).comp κ) fun f => hκS f
  have hκ' : Function.Injective κ' := fun f g e' => by
    have := congrArg (fun s : S => s.1.2) e'
    exact sandwich_injective (A := b₁) (B := b₁i) hl₁ hl₁ (upperAllowedEmb_injective a) this
  have hκker : LinearMap.range κ' ≤ LinearMap.ker π₁ := by
    rintro _ ⟨f, rfl⟩
    rfl
  -- dimension of the chart variations
  have hS : Fintype.card (Fin (paramCount a z)) * (h * h) +
      Fintype.card (UpperAllowed a) * (h * h) ≤ finrank K S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π₁
    rw [LinearMap.range_eq_top.2 hπ₁, finrank_top, finrank_fun_blocks] at h1
    have h2 := Submodule.finrank_mono hκker
    rw [LinearMap.finrank_range_of_inj hκ', finrank_fun_blocks] at h2
    omega
  -- the chart variations lie in `𝔟⁺ ∩ (𝔟⁻ + G 𝔟⁺ G⁻¹)`
  set I' := LinearMap.range (upperEmb n h K) ⊓
    (LinearMap.range (lowerEmb n h K) ⊔ LinearMap.range (conjEmb G Gi))
  have hmemI : ∀ N₀ N₁ β₀ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K), IsUpper N₀ →
      IsLowerTri N₁ → IsUpper β₀ → N₀ * G = N₁ * G + G * β₀ → N₀ ∈ I' := by
    intro N₀ N₁ β₀ hN₀ hN₁ hβ₀ e₀
    refine ⟨mem_range_upperEmb.2 hN₀, Submodule.mem_sup.2 ⟨N₁, mem_range_lowerEmb.2 hN₁,
      G * β₀ * Gi, ⟨upperEntries β₀, by
        simp only [conjEmb, LinearMap.coe_mk, AddHom.coe_mk, upperEmb_upperEntries hβ₀]⟩, ?_⟩⟩
    calc N₁ + G * β₀ * Gi = (N₁ * G + G * β₀) * Gi := by
          rw [Matrix.add_mul, Matrix.mul_assoc N₁, hr, Matrix.mul_one]
      _ = N₀ := by rw [← e₀, Matrix.mul_assoc, hr, Matrix.mul_one]
  have hJ : LinearMap.range π₂ ≤ I' := by
    rintro _ ⟨⟨⟨ξ, N₀⟩, hN₀, β₀, hβ₀, e₀⟩, rfl⟩
    obtain ⟨δX, hδX, eX⟩ := chartDiff_lower hz q (extendZero ξ)
    refine hmemI N₀ (δX * Xi) (-β₀) hN₀ ((hδX.isLowerTri').mul hXi.1) (fun r c hrc => by
      rw [Matrix.neg_apply, hβ₀ r c hrc, neg_zero]) ?_
    change chartDiff _ _ q (extendZero ξ) = N₀ * G + G * β₀ at e₀
    rw [Matrix.mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← e₀, eX, hG, Matrix.mul_assoc δX,
      ← Matrix.mul_assoc Xi, hXl, Matrix.one_mul]
  -- the stabilizer `X 𝒮 X⁻¹` in `𝔟⁻ ∩ G 𝔟⁺ G⁻¹`
  let ι := sandwich X Xi (allowedEmb (K := K) (h := h) z)
  have hι : LinearMap.range ι ≤
      LinearMap.range (lowerEmb n h K) ⊓ LinearMap.range (conjEmb G Gi) := by
    rintro _ ⟨f, rfl⟩
    refine ⟨mem_range_lowerEmb.2
      (IsLowerTri.mul (IsLowerTri.mul hX.1 (isLowerTri_allowedEmb z f)) hXi.1), ?_⟩
    refine ⟨upperEntries (permBlock z⁻¹ * allowedEmb z f * permBlock z), ?_⟩
    change G * upperEmb n h K (upperEntries (permBlock z⁻¹ * allowedEmb z f * permBlock z)) * Gi =
      X * allowedEmb z f * Xi
    rw [upperEmb_upperEntries (isUpper_conj_allowedEmb z f), hG]
    simp only [Gi, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permBlock z) (permBlock z⁻¹), hP', Matrix.one_mul,
      ← Matrix.mul_assoc (permBlock z) (permBlock z⁻¹), hP', Matrix.one_mul]
  have hLW := Submodule.finrank_mono hι
  rw [LinearMap.finrank_range_of_inj (sandwich_injective hXl hXl (allowedEmb_injective z)),
    finrank_fun_blocks] at hLW
  have hcount := finrank_upper_inf_sup (K := K) (n := n) (h := h) hl
  change finrank K I' + _ + _ = _ at hcount
  -- the count of (2.10)
  have hc1 := card_allowedPos z
  have hc2 := card_upperAllowed_add a
  have hc3 := paramCount_eq hz
  have hc4 := two_mul_numLower n
  have hfin : finrank K I' ≤ finrank K (LinearMap.range π₂) := by
    rw [LinearMap.finrank_range_of_inj hπ₂]
    rw [Fintype.card_fin] at hS
    have k0 : 3 * numLower n ≤ n * n + Fintype.card (AllowedPos z) + paramCount a z +
        Fintype.card (UpperAllowed a) := by omega
    have k1 := Nat.mul_le_mul_right (h * h) k0
    simp only [Nat.add_mul, Nat.mul_assoc] at k1 hcount hLW hS ⊢
    omega
  have hEq := Submodule.eq_of_le_of_finrank_le hJ hfin
  have hNI : N ∈ I' := hmemI N N' β hN hN' hβ e
  rw [← hEq] at hNI
  obtain ⟨⟨⟨ξ, N₀⟩, hN₀, β₀, hβ₀, e₀⟩, he⟩ := hNI
  change N₀ = N at he
  subst he
  exact ⟨ξ, β₀, hβ₀, e₀⟩

/-- **The chart covers the tangent space at a chart point** (the interface
`ChartTangentCover`). -/
theorem chartTangentCover {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint K n h a a' z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) : ChartTangentCover p :=
  fun _ _ _ hN hN' hβ e => chartTangentCover_chart hz p.unit_x hN hN' hβ e

end Counting
