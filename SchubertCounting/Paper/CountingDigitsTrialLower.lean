module

public import SchubertCounting.Paper.CountingDigitsTrialLemma

/-!
# The trial range, lower inclusions, from the systems for the free rational matrices

Fix either side and write `L, D_0` for the old canonical factor and diagonal, and `L', D'` for the
unknown canonical data at `c'`. In the trial coordinates for this reverse step, the basis at `mc`
has matrix `(D')⁻¹ φ_{ma}((L')⁻¹ L) D_0^m`; its entries have orders at least `-2sB₁`. Keeping the
two diagonals fixed, change `ma` to `a'` in the middle factor, a change of at most one in each
component. Since `(L')⁻¹ L` is given by a system affine in the signed letters, the change of weight
lowers each finite order by at most `B`. The result is `(φ_{a'}(L') D')⁻¹ φ_{a'}(L) D_0^m`, which
takes trial coordinates to coordinates in the new canonical basis.

The middle factors `φ_{ma}((L')⁻¹ L)` and `φ_{a'}((L')⁻¹ L)` are given entrywise as the outputs, at
the two cost lists, of common systems affine in the signed letters with bordered squares of order
at most `ρ` (`SysPair`, for the matrices `L_2⁻¹ L_1`; `ρ` is a common bound for the bordered
sizes). With the order bound `|ord φ_{a'}(f) - m ord φ_a(f)| ≤ 2ρ` (`RationalWeightBound`) and
`2ρ ≤ B` the orders drop by at most `B` (`ordDrop_of_sys`), and `trialRange` gives the range
bounds `π^{B₂}𝒪^s ⊆ Ṽ, R̃ ⊆ π^{-B₂}𝒪^s`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r s : ℕ}

/-- The output of a system is unique. -/
theorem IsSysOutL.out_eq {q : ℕ} {a : Fin r → ℤ}
    {Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k}
    {B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k} {x y : Laur (SkewD k r)}
    (hx : IsSysOutL a Q B C x) (hy : IsSysOutL a Q B C y) : x = y := by
  obtain ⟨Qi, h1, -, rfl⟩ := hx
  obtain ⟨Qi', -, h2', rfl⟩ := hy
  have : Qi = Qi' := by
    calc Qi = (Qi' * signedPencilL a Q) * Qi := by rw [h2', Matrix.one_mul]
      _ = Qi' := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [this]

/-- **The entries of `X` and `X'` are the outputs at the costs `a` and `a'` of common systems**
affine in the signed letters, with bordered squares of order at most `ρ`. -/
def SysPair {ι κ : Type*} (a a' : Fin r → ℤ) (ρ : ℕ) (X X' : Matrix ι κ (Laur (SkewD k r))) :
    Prop :=
  ∀ i j, ∃ (q : ℕ) (Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k)
    (B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k),
    q + 1 ≤ ρ ∧ IsSysOutL a Q B C (X i j) ∧ IsSysOutL a' Q B C (X' i j)

/-- **Orders drop by at most `2ρ`** from the costs `a` to the costs `a'` (`|a'_i - a_i| ≤ 1`),
entrywise, by the change of weight with `m = 1`; zero entries stay zero. -/
theorem ordDrop_of_sys (hRW : RationalWeightBound) [Fintype k] {ι κ : Type*} {a a' : Fin r → ℤ}
    (ha : ∀ i, |a' i - a i| ≤ 1) {ρ : ℕ} {X X' : Matrix ι κ (Laur (SkewD k r))}
    (hX : SysPair a a' ρ X X') (i : ι) (j : κ) (hX' : X' i j ≠ 0) :
    X i j ≠ 0 ∧ ordZ (X i j) - 2 * ρ ≤ ordZ (X' i j) := by
  obtain ⟨q, Q, B, C, hq, h1, h2⟩ := hX i j
  have ha' : ∀ i, |a i - 1 * a' i| ≤ 1 := fun i => by rw [one_mul, abs_sub_comm]; exact ha i
  obtain ⟨⟨x, hx⟩, hall⟩ := hRW k r q Q B C a' a 1 (X' i j) (Or.inl rfl) ha' h2 hX'
  obtain rfl := hx.out_eq h1
  obtain ⟨o, o', ho, ho', hb⟩ := hall _ hx
  have hx0 : X i j ≠ 0 := by
    intro h0
    rw [h0] at ho'
    simp [ordL] at ho'
  refine ⟨hx0, ?_⟩
  rw [ordL_of_ne hX', WithTop.coe_eq_coe] at ho
  rw [ordL_of_ne hx0, WithTop.coe_eq_coe] at ho'
  have : (q : ℤ) + 1 ≤ ρ := by exact_mod_cast hq
  rw [one_mul] at hb
  have := abs_le.mp hb
  omega

end Counting
