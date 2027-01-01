module

public import SchubertCounting.Paper.CountingCyclicKernel
public import SchubertCounting.Paper.CountingSquareTestDeform

/-! # The cyclic kernel lemma over finite fields (Lemma 7.27)

Let `F` be a finite field, `b_r = m + 1`, `F^{(b_r)} = L = F(α)` and `F^{(d_z)} = M = F(β)` with
`b_r ∣ d_z` and `d_z > s b_r`, and let `Frob_F` act on `𝔅_{F^{(d_z)}} = E` as the Frobenius on
`F^{(d_z)}`, fixing `𝔅_F = E₀`. For a tuple `H` of `b_r × b_c` matrices over `F` with `A_rect(H)`
injective over `𝔅_F`, `a ≤ s` and `0 ≤ b_r - b_c < b_r / s`, the matrix
`A_sq(β) = ∑_i A_i ⊗ Q_i(β)` is invertible over `𝔅_{F^{(d_z)}}` (`cyclic_kernel_frob`), where
`Q_i(z)` is the cyclic deformation (7.26) of `(H_i 0)` of size `b_r`.

This is `cyclic_kernel` for the Frobenius data: `Frob_F^{b_r} = 1` on `F^{(b_r)}`, the `b_r`
conjugates of `α` are distinct, the `a b_r + 1` elements `β^{|F|^i}` (`0 ≤ i ≤ a b_r`) are
distinct since `a b_r < d_z = [F(β) : F]`, and `Frob_F^{d_z} = id` with `d_z = b_r t`.
The equations (7.28), (7.32)–(7.34) of the proof are `cycKernel_bound`, `cycNullity_bound`,
`cycKernel_coordinates` and `cycNullity_dvd`, stated with `b_r = m + 1`; the Kronecker order
`A_i ⊗ Q_i(z)` and `J(z) = Id_a ⊗ J_z` are those of `tensMat` and `foldedRepeatHom` (rows and
columns `(p, r)` with `p` the coefficient index).
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

private theorem cycFrob_iterate {F M : Type*} [Field F] [Fintype F] [Field M] [Finite M]
    [Algebra F M] (n : ℕ) (x : M) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F M).toRingHom : M → M)^[n] x =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F M ^ n) x := by
  rw [AlgEquiv.coe_pow]
  rfl

-- `IsScalarTower F L M` states the inclusion `F^{(b_r)} ⊆ F^{(d_z)}` of Lemma 7.27.
/-- **Lemma 7.27.** Let `F` be finite, `[F^{(b_r)} : F] = b_r = m + 1` with `F^{(b_r)} = F(α)`,
and `[F^{(d_z)} : F] = d_z` with `F^{(d_z)} = F(β)`, `b_r ∣ d_z` and `d_z > s b_r`. Let `ρ` act
on `E = 𝔅_{F^{(d_z)}}` as `x ↦ x^{|F|}` on `F^{(d_z)}`, with `ρ^{d_z} = id`, fixing the image of
`E₀ = 𝔅_F`. If `A_rect(H)` is injective over `𝔅_F` for a tuple `H` of `b_r × b_c` matrices over
`F`, `a ≤ s` and `0 ≤ b_r - b_c < b_r / s`, then `∑_i A_i ⊗ Q_i(β)` is invertible over `E`. -/
@[nolint unusedArguments]
theorem cyclic_kernel_frob {F L M E₀ E : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Field M] [Finite M] [Algebra F L] [Algebra L M] [Algebra F M] [IsScalarTower F L M]
    [DivisionRing E₀] [Algebra F E₀] [DivisionRing E] [Algebra F E] [Algebra L E] [Algebra M E]
    [IsScalarTower F L E] [IsScalarTower L M E] {m l a b s dz : ℕ}
    (hL : finrank F L = m + 1) (hM : finrank F M = dz) (hdvd : m + 1 ∣ dz)
    (hdz : s * (m + 1) < dz) (α : L) (hα : IntermediateField.adjoin F {α} = ⊤) (β : M)
    (hβ : IntermediateField.adjoin F {β} = ⊤) (ρ : E →+* E)
    (hρM : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E (x ^ Fintype.card F))
    (hρ : ρ^[dz] = id) (g : E₀ →+* E) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E x)
    (hρg : ∀ x, ρ (g x) = g x) (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ha : a ≤ s)
    (hb : b ≤ m + 1) (hgap : s * (m + 1 - b) < m + 1)
    (H : Fin l → Matrix (Fin (m + 1)) (Fin b) F)
    (hH : Function.Injective (mulVecRight (foldedTensor A H))) :
    IsUnit (tensMat (fun i => (A i).map g) fun i =>
      (cycDeform (FiniteField.frobeniusAlgEquivOfAlgebraic F L) α (foldedPadded (H i))).map
        (Polynomial.eval₂RingHom (algebraMap L M) β)) := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at hdz
      exact absurd hdz (Nat.not_lt_zero _)
    · exact h0
  have hσ : FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ (m + 1) = 1 := by
    rw [← hL]
    exact frobenius_pow_finrank F L
  have hα' : Function.Injective fun p : Fin (m + 1) =>
      (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ p.val) α := by
    intro i j hij
    have h := frobenius_conjugates_injective (F := F) hα (a₁ := Fin.cast hL.symm i)
      (a₂ := Fin.cast hL.symm j) (by simpa only [Fin.val_cast] using hij)
    exact Fin.ext (by simpa using congrArg Fin.val h)
  let τ : M →+* M := (FiniteField.frobeniusAlgEquivOfAlgebraic F M).toRingHom
  have hβ' : Function.Injective fun j : Fin (a * (m + 1) + 1) => τ^[j] β := by
    have hlt : a * (m + 1) + 1 ≤ finrank F M := by
      have h2 := Nat.mul_le_mul_right (m + 1) ha
      omega
    intro i j hij
    simp only [τ, cycFrob_iterate] at hij
    have h := frobenius_conjugates_injective (F := F) hβ (a₁ := Fin.castLE hlt i)
      (a₂ := Fin.castLE hlt j) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  exact cyclic_kernel (FiniteField.frobeniusAlgEquivOfAlgebraic F L) hσ α hα' τ
    (fun x => by
      change (algebraMap L M x) ^ Fintype.card F = algebraMap L M (x ^ Fintype.card F)
      rw [map_pow]) β hβ' ρ hρM ht hρ g hg A (fun _ _ _ => hρg _) ha hb hgap H hH

end

end Counting
