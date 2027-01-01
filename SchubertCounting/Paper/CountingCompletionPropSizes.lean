module

public import SchubertCounting.Paper.CountingCompletionSizeColumn
public import SchubertCounting.Paper.CountingCompletionNormalUnique

/-!
# The size bounds of the least pair

The size bounds of the least pair with every size explicit, as consumed by the trial range bound
(the systems `L_R⁻¹ B_f L_V`, `L_R⁻¹`, `L_2⁻¹ L_1` of bordered size `r`):

* **New states per entry** (`hankelRank_le_of_affineInv`, `newStates_le_sys`): if each `-W^*_{ik}`
  (regraded by the regrading) is an entry of the inverse of a system over `K₀` affine in the
  letters, of size at most `P₁` (the auxiliary inverse `W^*_{i,I} = -G_{i,I}(G_{I,I})⁻¹`), the
  Hankel rank bound for inverse entries bounds its Hankel rank by `(1 + A) P₁`, and with the error
  bound `ν₀(g(w) - f(w)) ≥ δ - ρ(w)` the number of new states of the completion at `(i, j)` is at
  most `(1 + A) · s · (1 + A) P₁ = newStateBound s A P₁`, `A = |𝒜|`.
* **Exponents** (`PrefixSumBound`, `abs_le_expBound`): `|d_i| ≤ expBound P M = 4 P (1 + M)` once
  every prefix sum `∑_{j ≤ i} d_j` has absolute value at most `2 P M`.

The polynomial `P₁` (size of the systems of the auxiliary inverse) and the prefix bound come from
the generators of the least maximizing pair and the generic matrix substitution (`PrefixSumBound`);
they are hypotheses here.
-/

@[expose] public section

namespace Counting

open SkewFields

/-- **The prefix determinant bound** of the least pair: every prefix sum `∑_{j ≤ i} d_j` of the
exponents of the strictly normalized basis has absolute value at most `2 P M`. It follows from the
generic matrix substitution applied to the bordered systems of size at most `P` of the generators of
the least maximizing pair. -/
def PrefixSumBound {s : ℕ} (dd : Fin s → ℤ) (P M : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ s → |∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i), dd j| ≤ 2 * P * M

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*}
  [Field k] (a : ι → ℤ)

/-- `-W^*_{ik}`, regraded by the regrading, is an entry of the inverse of a system over `K₀` affine
in the letters, of size at most `P₁`. -/
def IsAffineInvEntry (P₁ : ℕ) (x : MNSeries (ExtGroup ι a) k) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (Q Qi : Matrix m m (MNSeries (ExtGroup ι a) k))
    (Q₀ : Matrix m m (Laurent k)) (Qℓ : ι × Bool → Matrix m m (Laurent k)),
    (∀ i j, Q i j = ExtGroup.zEmb k a (Q₀ i j) +
      ∑ ℓ, ExtGroup.zEmb k a (Qℓ ℓ i j) * MNSeries.of ((ExtGroup.proj a).letter ℓ)) ∧
    Q * Qi = 1 ∧ Qi * Q = 1 ∧ Fintype.card m ≤ P₁ ∧ ∃ i' j', x = Qi i' j'

/-- **The Hankel rank bound for inverse entries, for the auxiliary inverse**: an inverse entry of an
affine system of size at most `P₁` has Hankel rank at most `(1 + A) P₁` over `K₀`. -/
theorem hankelRank_le_of_affineInv {P₁ : ℕ} {x : MNSeries (ExtGroup ι a) k}
    (hx : IsAffineInvEntry a P₁ x) :
    hankelRank ((CentralCoeffs.ext k a).wordCoeff x) ≤
      ((1 + Fintype.card (ι × Bool)) * P₁ : ℕ) := by
  obtain ⟨m, _, _, Q, Qi, Q₀, Qℓ, hQ, h₁, h₂, hm, i', j', rfl⟩ := hx
  refine (inverseHankel_ext a hQ h₁ h₂ i' j').trans ?_
  have : (1 + Fintype.card (ι × Bool)) * Fintype.card m ≤ (1 + Fintype.card (ι × Bool)) * P₁ :=
    Nat.mul_le_mul_left _ hm
  exact_mod_cast this

/-- **The number of new states at step `(i, j)`**: with `g = ∑_{k ∈ T} A_k B_k`, every `A_k` an
inverse entry of an affine system of size at most `P₁`, the derivatives of every `B_k` in the old
space and the error bound `ν₀(g(w) - f(w)) ≥ δ - ρ(w)` for `f`, the completion has at most
`(1 + |𝒜|) |T| (1 + |𝒜|) P₁` new states. -/
theorem newStates_le_sys {κ : Type*} (δ : ℤ) (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → Word ι} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (V : Submodule k (Word ι → k)) [FiniteDimensional k V]
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V)
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) (T : Finset κ)
    (A : κ → MNSeries (ExtGroup ι a) k) (B : κ → SeriesField k ι a)
    (hB : ∀ t ∈ T, ∀ v, wordDeriv ((CentralCoeffs.free k a).wordCoeff (B t)) v ∈ V) (P₁ : ℕ)
    (hA : ∀ t ∈ T, IsAffineInvEntry a P₁ (A t))
    (hfg : ∀ w, ∀ j < δ - wordRho a w, coeffL ((CentralCoeffs.ext k a).wordCoeff
      (∑ t ∈ T, A t * constEmb a k (B t)) w -
        MNSeries.C ((CentralCoeffs.free k a).wordCoeff f w)) j = 0) :
    {q | retainedAt a δ f hf V q}.Finite ∧ {q | retainedAt a δ f hf V q}.ncard ≤
      Fintype.card (Option (ι × Bool)) * (T.card * ((1 + Fintype.card (ι × Bool)) * P₁)) :=
  newStates_le a δ f hf V hV hVred hVpart T A B hB _
    (fun t ht => hankelRank_le_of_affineInv a (hA t ht)) hfg

end Counting
