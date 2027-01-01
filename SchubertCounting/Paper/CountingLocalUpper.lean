module

public import SchubertCounting.Paper.CountingLocalUpperKer

/-!
# The upper analogue of the tangent map is an isomorphism

`UpperTangentIso`: for every upper `N` there is exactly one pair `(ξ_x, ξ_ζ)` with
`δgA(ξ_x) - U δgC(ξ_ζ) c ≡ N gA` modulo `gA 𝔟⁺`. Both sides have the same dimension and the
kernel is the tangent space of the finite intersection. Here (`upperTangentIso_of_pair`): the
kernel is zero (`upperKernel_eq_zero`); the solutions `(ξ, N)` form a space of dimension at least
`ℓ(a) - ℓ(z) + ℓ(a) - ℓ(v) + dim 𝒮⁺ = N`, because the map
`(ξ, N, β) ↦ δgA - U δgC c - N gA - gA β` takes values in the tangent space `𝔟⁺ gA + gA 𝔟⁺` of the
upper orbit (`chartDiff_upper`), of dimension `2N - dim 𝒮⁺`; so the projection to `N` is
bijective.
-/

@[expose] public section

namespace Counting

open Matrix Module BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n h : ℕ}

/-- **The chart form of the upper analogue of the tangent map**
`(ξ_x, ξ_ζ) ↦ δgA(ξ_x) - U δgC(ξ_ζ) c`. -/
def upperMap (a a' z : Equiv.Perm (Fin n)) (x ζ : ℕ → Matrix (Fin h) (Fin h) K)
    (U c : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    ((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
      (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) K)) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun ξ := chartLin a z x ξ.1 - U * chartLin a (Fin.revPerm * a') ζ ξ.2 * c
  map_add' ξ ξ' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' t ξ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply, smul_sub]

/-- Right multiplication of the upper matrix with entries `ν` by a fixed matrix. -/
def upperMulRight (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)
    := sandwich 1 M (upperEmb n h K)

/-- Left multiplication of the upper matrix with entries `ν` by a fixed matrix. -/
def upperMulLeft (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)
    := sandwich M 1 (upperEmb n h K)

/-- **The upper analogue of the tangent map is an isomorphism**, given the tangent isomorphism
for the pair, at a chart point with `z ≤ a`, `z ≤ a'`, `w₀ a' ≤ a` and the count
`ℓ(a) - ℓ(z) + ℓ(a) - ℓ(v) + dim 𝒮⁺ = N`. -/
theorem upperTangentIso_of_pair {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint K n h a a' z)
    (hpair : PairTangentIso p) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hv : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a)
    (hdim : paramCount a z + paramCount a (Fin.revPerm * a') + Fintype.card (UpperAllowed a) =
      numLower n) : UpperTangentIso p := by
  set G := p.gA
  set Φ := upperMap a a' z p.x p.ζ p.U p.c
  set X := shearX a z p.x
  set Xi := shearXInv a z p.x
  have hG : G = X * permBlock z := chartMatrix_eq hz p.x
  set Gi := permBlock z⁻¹ * Xi
  have hl : Gi * G = 1 := by
    rw [hG, Matrix.mul_assoc, ← Matrix.mul_assoc Xi, shearXInv_mul_shearX, Matrix.one_mul,
      permBlock_mul, inv_mul_cancel, permBlock_one]
  have hr : G * Gi = 1 := by
    rw [hG, Matrix.mul_assoc, ← Matrix.mul_assoc (permBlock z), permBlock_mul, mul_inv_cancel,
      permBlock_one, Matrix.one_mul, shearX_mul_shearXInv]
  -- the solutions `(ξ, ν)` with `Φ ξ = N(ν) G + G β`
  let S : Submodule K (((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
      (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) K)) ×
      (LowerIdx n → Matrix (Fin h) (Fin h) K)) :=
    { carrier := {s | ∃ β, IsUpper β ∧ Φ s.1 = upperEmb n h K s.2 * G + G * β}
      add_mem' := by
        rintro s t ⟨β₁, h₁, e₁⟩ ⟨β₂, h₂, e₂⟩
        refine ⟨β₁ + β₂, fun r c hrc => by rw [Matrix.add_apply, h₁ r c hrc, h₂ r c hrc,
          add_zero], ?_⟩
        simp only [Prod.fst_add, Prod.snd_add, map_add, e₁, e₂, Matrix.add_mul, Matrix.mul_add]
        abel
      zero_mem' := ⟨0, fun r c _ => rfl, by simp⟩
      smul_mem' := by
        rintro t s ⟨β₁, h₁, e₁⟩
        refine ⟨t • β₁, fun r c hrc => by rw [Matrix.smul_apply, h₁ r c hrc, smul_zero], ?_⟩
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, e₁, Matrix.smul_mul,
          Matrix.mul_smul, smul_add] }
  let π := (LinearMap.snd K _ _).comp S.subtype
  have hπ : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨ξ, ν⟩, β, hβ, e⟩ h0
    change ν = 0 at h0
    subst h0
    rw [map_zero, Matrix.zero_mul, zero_add] at e
    obtain ⟨h1, h2⟩ := upperKernel_eq_zero p hpair hz hz' hv hβ e
    have h3 : ξ = 0 := Prod.ext h1 h2
    subst h3
    rfl
  -- the target `𝔟⁺ G + G 𝔟⁺` and its dimension
  set R1 := LinearMap.range (upperMulRight (K := K) (n := n) (h := h) G)
  set R2 := LinearMap.range (upperMulLeft (K := K) (n := n) (h := h) G)
  have hR1 : finrank K R1 = numLower n * (h * h) :=
    (LinearMap.finrank_range_of_inj (f := upperMulRight G)
      (sandwich_injective (Matrix.mul_one 1) hr upperEmb_injective)).trans finrank_lowerIdx
  have hR2 : finrank K R2 = numLower n * (h * h) :=
    (LinearMap.finrank_range_of_inj (f := upperMulLeft G)
      (sandwich_injective hl (Matrix.mul_one 1) upperEmb_injective)).trans finrank_lowerIdx
  obtain ⟨b₁, b₂, hb₁, hb₂, hGb⟩ := inUpperOrbit_chartMatrix a z p.unit_x
  obtain ⟨b₁i, hb₁i, hl₁, -⟩ := hb₁.exists_inv
  obtain ⟨b₂i, hb₂i, -, hr₂⟩ := hb₂.exists_inv
  have hPa : (permBlock a * permBlock a⁻¹ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 1
    := by rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  let κ := sandwich b₁ (b₁i * G) (upperAllowedEmb (K := K) (h := h) a)
  have hκ : LinearMap.range κ ≤ R1 ⊓ R2 := by
    rintro _ ⟨f, rfl⟩
    set E := upperAllowedEmb (K := K) (h := h) a f
    have hE : IsUpper (b₁ * E * b₁i) :=
      (hb₁.1.mul (isUpper_upperAllowedEmb a f)).mul hb₁i.1
    refine ⟨⟨upperEntries (b₁ * E * b₁i), ?_⟩, ⟨upperEntries (b₂i * (permBlock a⁻¹ * E *
      permBlock a) * b₂), ?_⟩⟩
    · change 1 * upperEmb n h K (upperEntries (b₁ * E * b₁i)) * G = b₁ * E * (b₁i * G)
      rw [upperEmb_upperEntries hE, Matrix.one_mul, Matrix.mul_assoc]
    · change G * upperEmb n h K (upperEntries (b₂i * (permBlock a⁻¹ * E * permBlock a) * b₂)) *
        1 = b₁ * E * (b₁i * G)
      rw [upperEmb_upperEntries ((hb₂i.1.mul (isUpper_conj_upperAllowedEmb a f)).mul hb₂.1),
        Matrix.mul_one, show G = b₁ * permBlock a * b₂ from hGb]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc b₂ b₂i, hr₂, Matrix.one_mul, ← Matrix.mul_assoc (permBlock a)
        (permBlock a⁻¹), hPa, Matrix.one_mul, ← Matrix.mul_assoc b₁i b₁, hl₁, Matrix.one_mul]
  have hκi : Function.Injective κ := sandwich_injective (Bi := Gi * b₁) hl₁
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G Gi, hr, Matrix.one_mul, hl₁])
    (upperAllowedEmb_injective a)
  have hinf := Submodule.finrank_mono hκ
  rw [LinearMap.finrank_range_of_inj hκi, finrank_fun_blocks] at hinf
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R1 R2
  -- the linearized equation with `β` as a variable
  let Ψ : ((((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
      (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) K)) ×
      (LowerIdx n → Matrix (Fin h) (Fin h) K)) × (LowerIdx n → Matrix (Fin h) (Fin h) K)) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) :=
    Φ.comp ((LinearMap.fst K _ _).comp (LinearMap.fst K _ _)) -
      (upperMulRight G).comp ((LinearMap.snd K _ _).comp (LinearMap.fst K _ _)) -
      (upperMulLeft G).comp (LinearMap.snd K _ _)
  have hΨ : ∀ t, Ψ t = Φ t.1.1 - upperEmb n h K t.1.2 * G - G * upperEmb n h K t.2 := fun t => by
    simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, upperMulRight, upperMulLeft, sandwich, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.one_mul, Matrix.mul_one]
  have hΦ : ∀ ξ, Φ ξ ∈ R1 ⊔ R2 := fun ξ => by
    obtain ⟨N₁, β₁, hN₁, hβ₁, e₁⟩ := chartDiff_upper a z p.unit_x (extendZero ξ.1)
    obtain ⟨N₂, β₂, hN₂, hβ₂, e₂⟩ :=
      chartDiff_upper a (Fin.revPerm * a') p.unit_ζ (extendZero ξ.2)
    obtain ⟨Ui, hUi, hUl, hUr⟩ := p.upper_U.inUpperBorel.exists_inv
    obtain ⟨ci, hci, hcl, hcr⟩ := p.borel_c.exists_inv
    have h3 : G = p.U * p.gC * p.c := p.third
    have eΦ : Φ ξ = (N₁ - p.U * N₂ * Ui) * G + G * (β₁ - ci * β₂ * p.c) := by
      change chartDiff _ _ p.x (extendZero ξ.1) -
        p.U * chartDiff _ _ p.ζ (extendZero ξ.2) * p.c = _
      rw [e₁, e₂]
      conv_rhs => rw [Matrix.sub_mul, Matrix.mul_sub]
      conv_rhs => rw [show p.U * N₂ * Ui * G = p.U * (N₂ * p.gC) * p.c by
        rw [h3]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ui p.U, hUl,
          Matrix.one_mul]]
      conv_rhs => rw [show G * (ci * β₂ * p.c) = p.U * (p.gC * β₂) * p.c by
        rw [h3]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc p.c ci, hcr,
          Matrix.one_mul]]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    rw [eΦ]
    refine Submodule.add_mem_sup ⟨upperEntries (N₁ - p.U * N₂ * Ui), ?_⟩
      ⟨upperEntries (β₁ - ci * β₂ * p.c), ?_⟩
    · change 1 * upperEmb n h K _ * G = _
      rw [upperEmb_upperEntries (fun r c hrc => by
        rw [Matrix.sub_apply, hN₁ r c hrc, ((p.upper_U.1.mul hN₂).mul hUi.1) r c hrc,
          sub_zero]), Matrix.one_mul]
    · change G * upperEmb n h K _ * 1 = _
      rw [upperEmb_upperEntries (fun r c hrc => by
        rw [Matrix.sub_apply, hβ₁ r c hrc, ((hci.1.mul hβ₂).mul p.borel_c.1) r c hrc,
          sub_zero]), Matrix.mul_one]
  have hrange : LinearMap.range Ψ ≤ R1 ⊔ R2 := by
    rintro _ ⟨t, rfl⟩
    rw [hΨ]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (hΦ _) (Submodule.mem_sup_left
      ⟨t.1.2, ?_⟩)) (Submodule.mem_sup_right ⟨t.2, ?_⟩)
    · change 1 * _ * G = _; rw [Matrix.one_mul]
    · change G * _ * 1 = _; rw [Matrix.mul_one]
  -- the kernel of `Ψ` embeds into the solutions
  let ρ : LinearMap.ker Ψ →ₗ[K] S :=
    LinearMap.codRestrict S ((LinearMap.fst K _ _).comp (LinearMap.ker Ψ).subtype) fun t =>
      ⟨upperEmb n h K t.1.2, isUpper_upperEmb _, by
        have := t.2
        rw [LinearMap.mem_ker, hΨ, sub_sub, sub_eq_zero] at this
        exact this⟩
  have hρ : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨⟨ξ, ν⟩, μ⟩, ht⟩ h0
    have h0' : (ξ, ν) = 0 := congrArg Subtype.val h0
    rw [LinearMap.mem_ker, hΨ] at ht
    have hξ : ξ = 0 := congrArg Prod.fst h0'
    have hν : ν = 0 := congrArg Prod.snd h0'
    subst hξ hν
    simp only [map_zero, Matrix.zero_mul, sub_zero, zero_sub, neg_eq_zero] at ht
    have hμ : upperEmb n h K μ = 0 := by
      rw [← Matrix.one_mul (upperEmb n h K μ), ← hl, Matrix.mul_assoc, ht, Matrix.mul_zero]
    have := upperEmb_injective (K := K) (hμ.trans (map_zero _).symm)
    subst this
    rfl
  have hker := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrk := Submodule.finrank_mono hrange
  have hρle := LinearMap.finrank_le_finrank_of_injective hρ
  have hcl : Fintype.card (LowerIdx n) = numLower n := Fintype.card_congr (Equiv.refl _)
  simp only [finrank_prod, finrank_fun_blocks, Fintype.card_fin, hcl] at hker
  -- the projection to `ν` is onto
  have hS : finrank K (LowerIdx n → Matrix (Fin h) (Fin h) K) ≤ finrank K S := by
    rw [finrank_lowerIdx]
    have k1 := congrArg (· * (h * h)) hdim
    simp only [Nat.add_mul] at k1
    omega
  have hπs : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _)
      (hS.trans (LinearMap.finrank_range_of_inj hπ).symm.le)
  intro N hN
  obtain ⟨⟨⟨ξ, ν⟩, β, hβ, e⟩, hν⟩ := hπs (upperEntries N)
  change ν = upperEntries N at hν
  subst hν
  rw [upperEmb_upperEntries hN] at e
  refine ⟨ξ, ⟨β, hβ, e⟩, fun ξ' ⟨β', hβ', e'⟩ => ?_⟩
  have hmem : ((ξ', upperEntries N) : _) ∈ S := ⟨β', hβ', by
    rw [upperEmb_upperEntries hN]; exact e'⟩
  have := hπ (a₁ := ⟨(ξ', upperEntries N), hmem⟩) (a₂ := ⟨(ξ, upperEntries N), β, hβ, by
    rw [upperEmb_upperEntries hN]; exact e⟩) rfl
  exact congrArg (fun s : S => s.1.1) this

end Counting
