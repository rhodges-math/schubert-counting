module

public import SchubertCounting.Paper.CountingPerturbTracePair

/-! # The third flag along the family lies on the third chart

Along `g(b)` with `g(b) G = F β`, `β ∈ B⁺`, the representative `𝓗 = U⁻¹ F` of the third flag is
`P_{w₀} τ V G β⁻¹`, so it lies in `B⁻ F_{w₀a'}`; it lies in `B⁺ F_a` with `F`
(`inRichardson_reprH`). Its observations are readable since their constant terms are those of the
repeated center, so `𝓗 = Z(ζ) P_v c` over the blocks of power series: the
representative of the third flag used in the comparison of representatives.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Ring

variable {Q : Type*} [Ring Q]

/-- **A lower triangular matrix with invertible diagonal lies in `B⁻`**: `M P_z b ∈ B⁻ P_z B⁺`
for `b ∈ B⁺`, over any ring. -/
theorem inLowerOrbit_of_lower_unit {M b : Matrix (Fin n) (Fin n) Q}
    (hM : ∀ r c : Fin n, r < c → M r c = 0) (hd : ∀ k, IsUnit (M k k)) (z : Equiv.Perm (Fin n))
    (hb : InUpperBorel b) : InLowerOrbit z (M * permBlock z * b) := by
  let Dinv : Matrix (Fin n) (Fin n) Q := diagonal fun k => ↑(hd k).unit⁻¹
  let D : Matrix (Fin n) (Fin n) Q := diagonal fun k => M k k
  let D' : Matrix (Fin n) (Fin n) Q := diagonal fun k => M (z k) (z k)
  have hDD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact (hd k).val_inv_mul
  have hX : IsLowerUni (M * Dinv) := by
    refine ⟨fun r c hrc => ?_, fun k => ?_⟩
    · rw [mul_diagonal, hM r c hrc, zero_mul]
    · rw [mul_diagonal]
      exact (hd k).mul_val_inv
  have hP : D * permBlock z = permBlock z * D' := by
    ext r c
    rw [mul_permBlock_apply, permBlock_mul_apply]
    simp only [D, D', diagonal_apply]
    by_cases h : r = z c
    · subst h
      simp
    · have h' : z.symm r ≠ c := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
      simp only [h, h', ↓reduceIte]
  have hD' : InUpperBorel D' :=
    ⟨fun r c hcr => by simp only [D']; exact diagonal_apply_ne _ (ne_of_gt hcr), fun k => by
      simp only [D', diagonal_apply_eq]; exact hd (z k)⟩
  refine ⟨M * Dinv, D' * b, hX, hD'.mul hb, ?_⟩
  calc M * permBlock z * b = M * Dinv * (D * permBlock z) * b := by
        rw [Matrix.mul_assoc M Dinv, ← Matrix.mul_assoc Dinv, hDD, Matrix.one_mul]
    _ = _ := by rw [hP]; simp only [Matrix.mul_assoc]

/-- **`P_{w₀} B⁺ F_{a'} = B⁻ F_{w₀a'}`.** -/
theorem inLowerOrbit_rev_mul {a' : Equiv.Perm (Fin n)} {g : Matrix (Fin n) (Fin n) Q}
    (hg : InUpperOrbit a' g) :
    InLowerOrbit (Fin.revPerm * a') (permBlock Fin.revPerm * g) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hg
  have e : permBlock Fin.revPerm * (b₁ * permBlock a' * b₂) =
      permBlock Fin.revPerm * b₁ * permBlock Fin.revPerm * permBlock (Fin.revPerm * a') * b₂ := by
    rw [← permBlock_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permBlock Fin.revPerm) (permBlock Fin.revPerm),
      permBlock_rev_mul_self, Matrix.one_mul]
  rw [e]
  refine inLowerOrbit_of_lower_unit (fun r c hrc => ?_) (fun k => ?_) _ hb₂
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.revPerm_apply]
    exact hb₁.1 _ _ (Fin.rev_lt_rev.2 hrc)
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    exact hb₁.2 _

/-- **The third flag lies in the Richardson variety of its chart**: for `g = U P_{w₀} τ V` with
`g G = F β`, `β ∈ B⁺`, `F ∈ B⁺ F_a` and `G ∈ B⁺ F_{a'}`, `𝓗 = U⁻¹ F ∈ R_{a, w₀a'}`. -/
theorem inRichardson_reprH {a a' : Equiv.Perm (Fin n)} {G U τ V X Y β : Matrix (Fin n) (Fin n) Q}
    (hf : IsFactor G U τ V) (hX : InUpperOrbit a X) (hY : InUpperOrbit a' Y)
    (hβ : InUpperBorel β) (hpair : G * Y = X * β) :
    InRichardson a (Fin.revPerm * a') (reprH G X) := by
  obtain ⟨hU, hτ, hV, hG⟩ := hf
  obtain ⟨hUi, hUiU, -⟩ := hU.ringInverse
  rw [reprH_eq ⟨hU, hτ, hV, hG⟩]
  refine ⟨?_, ?_⟩
  · obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hX
    exact ⟨Ring.inverse U * b₁, b₂, hUi.inUpperBorel.mul hb₁, hb₂, by
      simp only [Matrix.mul_assoc]⟩
  · obtain ⟨β', hβ', hβ'β, hββ'⟩ := hβ.exists_inv
    have hXe : X = G * Y * β' := by
      rw [hpair, Matrix.mul_assoc, hββ', Matrix.mul_one]
    have e : Ring.inverse U * X = permBlock Fin.revPerm * (τ * V * Y * β') := by
      rw [hXe, hG]
      simp only [← Matrix.mul_assoc]
      rw [hUiU, Matrix.one_mul]
    rw [e]
    refine inLowerOrbit_rev_mul ?_
    obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hY
    exact ⟨τ * V * c₁, c₂ * β', (hτ.inUpperBorel.mul hV.inUpperBorel).mul hc₁, hc₂.mul hβ', by
      simp only [Matrix.mul_assoc]⟩

end Ring

section Series

variable {K σ : Type*} [Field K] {h : ℕ}

local notation "Blk" => Matrix (Fin h) (Fin h) (MvPowerSeries σ K)

/-- The constant term of the scalar block `x I_h` is `x I_h`. -/
theorem ccMat_scalarBlk (x : K) :
    ccMat K h σ (scalarBlk x) = Matrix.scalar (Fin h) x := by
  ext i j
  simp only [scalarBlk, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Repeating an upper triangular invertible matrix in scalar blocks keeps it in the Borel
subgroup. -/
theorem inUpperBorel_map_scalarBlk {c : Matrix (Fin n) (Fin n) K} (hc : InUpperBorel c) :
    InUpperBorel (c.map (scalarBlk (h := h) (σ := σ))) := by
  refine ⟨fun r k hkr => ?_, fun k => ?_⟩
  · rw [Matrix.map_apply, hc.1 r k hkr, ← scalarBlkHom_apply, map_zero]
  · rw [Matrix.map_apply, ← scalarBlkHom_apply]
    exact (hc.2 k).map _

end Series

end Counting
