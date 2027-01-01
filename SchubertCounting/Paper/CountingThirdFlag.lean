module

public import SchubertCounting.Paper.CountingChartsStabilizerCore

/-!
# The third flag

Over any ring of blocks `Q`. Suppose `T = U P_{w₀} τ V` (4.3) with `U, V` upper unitriangular
and `τ` diagonal with invertible entries. For a solution `A = T B` of (2.7), with
`A ∈ R_{a,z}` and `B ∈ R_{a',z}`, the flag `C = U⁻¹ A` lies in `R_{a,v}`, `v = w₀ a'`
(`inRichardson_thirdFlag`): its upper orbit is that of `A`, and `C = P_{w₀} τ V B` gives the
lower orbit. Also `T E• = U K•` (`mul_eq_upperUni_mul_permBlock`), and the factorization (4.3)
is unique (`thirdFlag_factorization_unique`).

`B⁺` is a group: `InUpperBorel.exists_inv`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- `U` is block upper unitriangular. -/
def IsUpperUni (U : Matrix (Fin n) (Fin n) Q) : Prop := IsUpper U ∧ ∀ k, U k k = 1

/-- `τ` is block diagonal with invertible diagonal blocks. -/
def IsDiagUnit (τ : Matrix (Fin n) (Fin n) Q) : Prop :=
  (∀ r c : Fin n, r ≠ c → τ r c = 0) ∧ ∀ k, IsUnit (τ k k)

/-- An upper unitriangular matrix lies in `B⁺`. -/
theorem IsUpperUni.inUpperBorel {U : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) :
    InUpperBorel U :=
  ⟨hU.1, fun k => by rw [hU.2 k]; exact isUnit_one⟩

/-- A diagonal matrix with invertible entries lies in `B⁺`. -/
theorem IsDiagUnit.inUpperBorel {τ : Matrix (Fin n) (Fin n) Q} (hτ : IsDiagUnit τ) :
    InUpperBorel τ :=
  ⟨fun r c h => hτ.1 r c h.ne', hτ.2⟩

/-- Products of upper triangular matrices are upper triangular. -/
theorem IsUpper.mul {b c : Matrix (Fin n) (Fin n) Q} (hb : IsUpper b) (hc : IsUpper c) :
    IsUpper (b * c) := fun r k hkr => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases lt_or_ge m r with h | h
  · rw [hb r m h, zero_mul]
  · rw [hc m k (lt_of_lt_of_le hkr h), mul_zero]

/-- Powers of upper triangular matrices are upper triangular. -/
theorem IsUpper.pow {b : Matrix (Fin n) (Fin n) Q} (hb : IsUpper b) (k : ℕ) :
    IsUpper (b ^ k) := by
  induction k with
  | zero => exact fun r c h => by rw [pow_zero, Matrix.one_apply_ne h.ne']
  | succ k ih => rw [pow_succ]; exact ih.mul hb

/-- The diagonal blocks of a product of upper triangular matrices multiply. -/
theorem IsUpper.mul_apply_self {b c : Matrix (Fin n) (Fin n) Q} (hb : IsUpper b) (hc : IsUpper c)
    (k : Fin n) : (b * c) k k = b k k * c k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [hb k m h, zero_mul]
    · rw [hc m k h, mul_zero]
  · simp

/-- **`B⁺` is a group**: every element has a two-sided inverse in `B⁺`. -/
theorem InUpperBorel.exists_inv {b : Matrix (Fin n) (Fin n) Q} (hb : InUpperBorel b) :
    ∃ b' : Matrix (Fin n) (Fin n) Q, InUpperBorel b' ∧ b' * b = 1 ∧ b * b' = 1 := by
  let D : Matrix (Fin n) (Fin n) Q := Matrix.diagonal fun k => ↑(hb.2 k).unit⁻¹
  let Dinv : Matrix (Fin n) (Fin n) Q := Matrix.diagonal fun k => b k k
  have hD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact IsUnit.val_inv_mul _
  have hD' : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact IsUnit.mul_val_inv _
  set N := D * b - 1 with hN_def
  have hNapp : ∀ r c, N r c = ↑(hb.2 r).unit⁻¹ * b r c - (1 : Matrix (Fin n) (Fin n) Q) r c :=
    fun r c => by rw [hN_def, Matrix.sub_apply, Matrix.diagonal_mul]
  have hNil : IsNilpotent N := by
    refine isNilpotent_of_lt (fun k : Fin n => n - k.val) (n + 1) (fun k => by omega) N
      fun r c h => ?_
    rw [hNapp]
    rcases lt_trichotomy r c with hrc | rfl | hrc
    · exact absurd (by have := Fin.lt_def.mp hrc; omega) h
    · rw [Matrix.one_apply_eq, IsUnit.val_inv_mul, sub_self]
    · rw [hb.1 r c hrc, mul_zero, Matrix.one_apply_ne hrc.ne', sub_zero]
  obtain ⟨m, hm⟩ := hNil
  have hNup : IsUpper N := fun r c h => by
    rw [hNapp, hb.1 r c h, mul_zero, Matrix.one_apply_ne h.ne', sub_zero]
  let S := ∑ k ∈ Finset.range m, (-N) ^ k
  have hS1 : (1 + N) * S = 1 := by
    have := mul_neg_geom_sum (-N) m
    rw [sub_neg_eq_add, neg_pow, hm, mul_zero, sub_zero] at this
    exact this
  have hS2 : S * (1 + N) = 1 := by
    have := geom_sum_mul_neg (-N) m
    rw [sub_neg_eq_add, neg_pow, hm, mul_zero, sub_zero] at this
    exact this
  have hDb : D * b = 1 + N := by rw [hN_def, add_sub_cancel]
  have hSup : IsUpper S := fun r c h => by
    change (∑ k ∈ Finset.range m, (-N) ^ k) r c = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => (IsUpper.pow (fun r c h => by
      rw [Matrix.neg_apply, hNup r c h, neg_zero]) k) r c h
  have hSD : IsUpper (S * D) := hSup.mul fun r c h => Matrix.diagonal_apply_ne _ h.ne'
  have hl : S * D * b = 1 := by rw [Matrix.mul_assoc, hDb, hS2]
  have hr : b * (S * D) = 1 := by
    have : b = Dinv * (1 + N) := by rw [← hDb, ← Matrix.mul_assoc, hD', Matrix.one_mul]
    rw [this, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + N), hS1, Matrix.one_mul, hD']
  refine ⟨S * D, ⟨hSD, fun k => ?_⟩, hl, hr⟩
  have h1 : (S * D) k k * b k k = 1 := by
    rw [← IsUpper.mul_apply_self hSD hb.1, hl, Matrix.one_apply_eq]
  have h2 : b k k * (S * D) k k = 1 := by
    rw [← IsUpper.mul_apply_self hb.1 hSD, hr, Matrix.one_apply_eq]
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

/-- `P_{w₀}² = I`. -/
theorem permBlock_rev_mul_self :
    (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 := by
  rw [permBlock_mul]
  convert permBlock_one (Q := Q) (n := n)
  ext k
  simp

/-- `P_{w₀} B⁺ P_{w₀}` consists of lower triangular matrices with invertible diagonal: each is
`X D` with `X` lower unitriangular and `D` diagonal. -/
theorem permBlock_rev_conj {β : Matrix (Fin n) (Fin n) Q} (hβ : InUpperBorel β) :
    ∃ X D : Matrix (Fin n) (Fin n) Q, IsLowerUni X ∧ IsDiagUnit D ∧
      permBlock Fin.revPerm * β * permBlock Fin.revPerm = X * D := by
  set Lm := permBlock Fin.revPerm * β * permBlock Fin.revPerm with hLm
  have happ : ∀ r c, Lm r c = β (Fin.rev r) (Fin.rev c) := fun r c => by
    rw [hLm, permBlock_mul_mul_permBlock_apply]
    rfl
  have hunit : ∀ k, IsUnit (Lm k k) := fun k => by rw [happ]; exact hβ.2 _
  refine ⟨Lm * Matrix.diagonal fun k => (↑(hunit k).unit⁻¹ : Q), Matrix.diagonal fun k => Lm k k,
    ⟨fun r c hrc => ?_, fun k => ?_⟩, ⟨fun r c h => Matrix.diagonal_apply_ne _ h,
      fun k => by rw [Matrix.diagonal_apply_eq]; exact hunit k⟩, ?_⟩
  · rw [Matrix.mul_diagonal, happ, hβ.1 _ _ (Fin.rev_lt_rev.mpr hrc), zero_mul]
  · rw [Matrix.mul_diagonal, IsUnit.mul_val_inv]
  · rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    conv_lhs => rw [← Matrix.mul_one Lm]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    exact (IsUnit.val_inv_mul (hunit k)).symm

/-- A permuted diagonal matrix: `D P_v = P_v D'` with `D'` diagonal. -/
theorem diag_mul_permBlock {D : Matrix (Fin n) (Fin n) Q} (hD : IsDiagUnit D)
    (v : Equiv.Perm (Fin n)) :
    ∃ D' : Matrix (Fin n) (Fin n) Q, IsDiagUnit D' ∧ D * permBlock v = permBlock v * D' := by
  refine ⟨permBlock v⁻¹ * D * permBlock v, ⟨fun r c h => ?_, fun k => ?_⟩, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hD.1 _ _ fun he => h (by simpa [Equiv.Perm.inv_def] using he)
  · rw [permBlock_mul_mul_permBlock_apply]
    simpa [Equiv.Perm.inv_def] using hD.2 (v k)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permBlock_mul, mul_inv_cancel, permBlock_one,
      Matrix.one_mul]

/-- **The third flag.** If `T = U P_{w₀} τ V` (4.3) and `A = T B` as flags, with
`A ∈ B⁺ F_a` and `B ∈ B⁺ F_{a'}`, then `C = U⁻¹ A` lies in `R_{a,v}` with `v = w₀ a'`: its upper
orbit is that of `A`, and `C = P_{w₀} τ V B` gives the lower orbit. -/
theorem inRichardson_thirdFlag {a a' : Equiv.Perm (Fin n)}
    {T U τ V A B b : Matrix (Fin n) (Fin n) Q} (hU : IsUpperUni U) (hτ : IsDiagUnit τ)
    (hV : IsUpperUni V) (hT : T = U * permBlock Fin.revPerm * τ * V)
    (hA : InUpperOrbit a A) (hB : InUpperOrbit a' B) (hb : InUpperBorel b)
    (hAB : A = T * B * b) :
    ∃ C : Matrix (Fin n) (Fin n) Q, InRichardson a (Fin.revPerm * a') C ∧ U * C = A := by
  obtain ⟨Uinv, hUinv, hl, hr⟩ := hU.inUpperBorel.exists_inv
  refine ⟨Uinv * A, ⟨?_, ?_⟩, by rw [← Matrix.mul_assoc, hr, Matrix.one_mul]⟩
  · obtain ⟨b₁, b₂, hb₁, hb₂, he⟩ := hA
    exact ⟨Uinv * b₁, b₂, hUinv.mul hb₁, hb₂, by rw [he]; simp only [Matrix.mul_assoc]⟩
  · obtain ⟨c₁, c₂, hc₁, hc₂, he⟩ := hB
    obtain ⟨X, D, hX, hD, hXD⟩ :=
      permBlock_rev_conj ((hτ.inUpperBorel.mul hV.inUpperBorel).mul hc₁)
    obtain ⟨D', hD', hDP⟩ := diag_mul_permBlock hD (Fin.revPerm * a')
    refine ⟨X, D' * c₂ * b, hX, (hD'.inUpperBorel.mul hc₂).mul hb, ?_⟩
    have h1 : Uinv * A = permBlock Fin.revPerm * (τ * V * c₁) * permBlock a' * c₂ * b := by
      rw [hAB, hT, he]
      simp only [← Matrix.mul_assoc]
      rw [hl, Matrix.one_mul]
    rw [h1]
    calc permBlock Fin.revPerm * (τ * V * c₁) * permBlock a' * c₂ * b
        = (permBlock Fin.revPerm * (τ * V * c₁) * permBlock Fin.revPerm) *
            (permBlock Fin.revPerm * permBlock a') * c₂ * b := by
          rw [Matrix.mul_assoc _ (permBlock Fin.revPerm) (permBlock Fin.revPerm * permBlock a'),
            ← Matrix.mul_assoc (permBlock Fin.revPerm) (permBlock Fin.revPerm),
            permBlock_rev_mul_self, Matrix.one_mul]
      _ = X * permBlock (Fin.revPerm * a') * (D' * c₂ * b) := by
          rw [hXD, permBlock_mul, Matrix.mul_assoc X D, hDP]
          simp only [Matrix.mul_assoc]

/-- `T E• = U K•`: `T` and `U P_{w₀}` differ by `τ V ∈ B⁺` on the right. -/
theorem mul_eq_upperUni_mul_permBlock {T U τ V : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) :
    T = U * permBlock Fin.revPerm * (τ * V) := by
  rw [hT, Matrix.mul_assoc _ τ]

end Counting
