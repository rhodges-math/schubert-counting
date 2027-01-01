module

public import SchubertCounting.Paper.CountingRectDivSubst
public import SchubertCounting.Paper.CountingCyclicKernelDeform
public import SchubertCounting.Paper.CountingSquareTestUniversal
public import SchubertCounting.Paper.CountingFoldedFields

/-! # The universal square tuple (Construction 7.36)

Fix the size bound `s ≥ 1` and `l` active variables, so `m₀ = l + 1` letters with the
homogenizing letter `Z₀`. Put `e = 2 m₀² s` (`foldedGap`), let `k` be the least power of two
above `s e` (`foldedCycle`), `b_r = k`, `b_c = k - e` (`foldedInputCount`) and
`b_γ = (m₀ + 1) k + b_c` (`foldedStretchLimit`); `d_z` is the least power of two above `s k`
(`foldedOrbitCount`).

`UniSquareData K F L M s l` records the choices of Construction 7.36 over the finite field `K`:
the field `F` of degree `foldedWorkingDegree |K| s m₀` (the degree `2^j` of the shortest tower of
quadratic extensions with `|F^×| > b_γ²`), `γ ∈ F^×` of order `> b_γ`, the extensions
`F^{(k)} = L = F(α)` and `F^{(d_z)} = M = F(β)` and a `K`-basis of `M`.

* `rect`: the rectangular `H_i` of Construction 7.6 on the standard stretches of `γ`;
* `homog`: `Q_i(β)`, the cyclic deformation (7.26) of `(H_i 0)` at `β`;
* `affine`: `T̃_i = Q_i(β) Q_0(β)⁻¹`; `tuple`: `T_i = ρ(T̃_i)` of size `h_* = k d`, `d = [M : K]`.
-/

@[expose] public section

namespace Counting

open Matrix Module

noncomputable section

/-- **Construction 7.36**, the choices: `K ⊆ F ⊆ F^{(k)} = L ⊆ F^{(d_z)} = M` with
`[F : K]` the degree of the shortest quadratic tower with `|F^×| > b_γ²`, `k = m + 1`,
`γ ∈ F^×` of order `> b_γ`, generators `L = F(α)`, `M = F(β)`, and a `K`-basis of `M`. -/
structure UniSquareData (K F L M : Type) [Field K] [Field F] [Field L] [Field M] [Fintype K]
    [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M] (s l : ℕ) where
  /-- `k - 1`, where `k` is the least power of two above `s e`. -/
  m : ℕ
  /-- `k = m + 1`. -/
  m_succ : m + 1 = foldedCycle s (l + 1)
  /-- `[F : K]` is the degree of the shortest quadratic tower with `|F^×| > b_γ²`. -/
  degF : finrank K F = foldedWorkingDegree (Fintype.card K) s (l + 1)
  /-- `[F^{(k)} : F] = k`. -/
  degL : finrank F L = m + 1
  /-- `[F^{(d_z)} : F] = d_z`. -/
  degM : finrank F M = foldedOrbitCount s (l + 1)
  /-- The generator of the stretches. -/
  γ : F
  /-- `γ` has multiplicative order greater than `b_γ`. -/
  γ_order : foldedStretchLimit s (l + 1) < orderOf γ
  /-- The generator of `F^{(k)}`. -/
  α : L
  /-- `F^{(k)} = F(α)`. -/
  α_gen : IntermediateField.adjoin F {α} = ⊤
  /-- The generator of `F^{(d_z)}`. -/
  β : M
  /-- `F^{(d_z)} = F(β)`. -/
  β_gen : IntermediateField.adjoin F {β} = ⊤
  /-- The degree `[F^{(d_z)} : K]`. -/
  d : ℕ
  /-- The `K`-basis of `F^{(d_z)}` of the multiplication representation `ρ`. -/
  basis : Basis (Fin d) K M

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M]
  [Algebra K M] {s l : ℕ} (D : UniSquareData K F L M s l)

/-- The size `h_* = k d` of the universal tuple. -/
abbrev size : ℕ := (D.m + 1) * D.d

/-- The stretches before Proposition 7.16 for `b_c = k - e`, `b_r = k`. -/
abbrev layout : RectLayout (l + 1) :=
  rectDivStd (l + 1) (foldedInputCount s (l + 1)) (D.m + 1)

/-- The rectangular matrices `H_0, …, H_{m₀-1}` of Construction 7.6. -/
def rect : Fin (l + 1) → Matrix (Fin (D.m + 1)) (Fin (foldedInputCount s (l + 1))) F :=
  rectDivSubst D.layout D.γ

/-- The stretches of `γ` have pairwise distinct entries. -/
theorem layout_distinct : D.layout.Distinct D.γ := by
  apply rectDivStd_distinct
  have h := D.γ_order
  unfold foldedStretchLimit at h
  rw [D.m_succ, add_comm]
  exact h

/-- `k` divides `d_z`. -/
theorem cycle_dvd_orbit (hs : 0 < s) : D.m + 1 ∣ foldedOrbitCount s (l + 1) := by
  rw [D.m_succ]
  exact Nat.pow_dvd_pow 2 (foldedOrbitExponent_lt hs).le

/-- The size is `h_* = k d_z [F : K]`. -/
theorem size_eq [IsScalarTower K F M] [FiniteDimensional K F] :
    D.size = foldedCycle s (l + 1) *
      (foldedOrbitCount s (l + 1) * foldedWorkingDegree (Fintype.card K) s (l + 1)) := by
  have hd : D.d = finrank K M := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  have : FiniteDimensional F M :=
    Module.finite_of_finrank_pos (by rw [D.degM]; unfold foldedOrbitCount; positivity)
  rw [size, hd, ← Module.finrank_mul_finrank K F M, D.degF, D.degM, D.m_succ]
  ring

/-- **Lemma 7.37** (size). With `m₀ = l + 1`, `w = [F : K]` and `q = |K|`:
`h_* = k d_z w ≤ 2 s k² w ≤ 32 m₀⁴ s⁵ w`, `w ≤ 2 ⌈log_q (b_γ² + 2)⌉ + 1`,
`k ≤ 4 m₀² s²` and `b_γ ≤ (m₀ + 2) k`, so `h_* = O(m₀⁴ s⁵ (1 + log m₀ + log s))`. -/
theorem size_le [IsScalarTower K F M] [FiniteDimensional K F] (hs : 0 < s) :
    D.size ≤ 2 * s * foldedCycle s (l + 1) ^ 2 * foldedWorkingDegree (Fintype.card K) s (l + 1) ∧
      D.size ≤ 32 * (l + 1) ^ 4 * s ^ 5 * foldedWorkingDegree (Fintype.card K) s (l + 1) ∧
      foldedWorkingDegree (Fintype.card K) s (l + 1) ≤
        2 * Nat.clog (Fintype.card K) (foldedStretchLimit s (l + 1) ^ 2 + 2) + 1 ∧
      foldedCycle s (l + 1) ≤ 4 * (l + 1) ^ 2 * s ^ 2 ∧
      foldedStretchLimit s (l + 1) ≤ (l + 1 + 2) * foldedCycle s (l + 1) := by
  obtain ⟨h1, h2, h3⟩ := universal_square_size (q := Fintype.card K) hs (Nat.succ_pos l)
  have hc := foldedCycle_le (l := l + 1) hs (Nat.succ_pos l)
  refine ⟨D.size_eq ▸ h1, D.size_eq ▸ h1.trans h2, h3, ?_, ?_⟩
  · calc foldedCycle s (l + 1) ≤ 2 * (s * foldedGap s (l + 1)) := hc
      _ = 4 * (l + 1) ^ 2 * s ^ 2 := by unfold foldedGap; ring
  · unfold foldedStretchLimit foldedInputCount
    have := Nat.sub_le (foldedCycle s (l + 1)) (foldedGap s (l + 1))
    nlinarith

/-- The Frobenius `Frob_F` on `F^{(k)}`. -/
abbrev frob (F L : Type) [Field F] [Fintype F] [Field L] [Finite L] [Algebra F L] :
    L ≃ₐ[F] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F L

variable [Fintype F] [Finite L]

/-- The specialized cyclic deformations `Q_i(β)` of (7.26). -/
def homog (i : Fin (l + 1)) : Matrix (Fin (D.m + 1)) (Fin (D.m + 1)) M :=
  (cycDeform (frob F L) D.α (foldedPadded (D.rect i))).map
    (Polynomial.eval₂RingHom (algebraMap L M) D.β)

/-- The normalized matrices `T̃_i = Q_i(β) Q_0(β)⁻¹`, `1 ≤ i < m₀`. -/
def affine (i : Fin l) : Matrix (Fin (D.m + 1)) (Fin (D.m + 1)) M :=
  D.homog i.succ * Ring.inverse (D.homog 0)

/-- **Construction 7.36.** The universal tuple `T_i = ρ(T̃_i) ∈ Mat_{h_*}(K)`. -/
def tuple (i : Fin l) : Matrix (Fin D.size) (Fin D.size) K :=
  regularSubMatrix D.basis (D.affine i)

/-- The Frobenius on `F^{(k)}` has order dividing `k`. -/
theorem frob_pow : frob F L ^ (D.m + 1) = 1 := by
  rw [← D.degL]
  exact frobenius_pow_finrank F L

/-- The `k` conjugates of `α` are pairwise distinct. -/
theorem α_distinct : Function.Injective fun p : Fin (D.m + 1) => (frob F L ^ p.val) D.α := by
  intro i j hij
  have h := frobenius_conjugates_injective (F := F) D.α_gen (a₁ := Fin.cast D.degL.symm i)
    (a₂ := Fin.cast D.degL.symm j) (by simpa only [Fin.val_cast] using hij)
  exact Fin.ext (by simpa using congrArg Fin.val h)

end UniSquareData

/-- **Lemma 7.37** (existence). Over every finite field `K`, the choices of Construction 7.36
exist. -/
theorem exists_uniSquareData (K : Type) [Field K] [Fintype K] (s l : ℕ) (hs : 0 < s) :
    ∃ (F L M : Type) (_ : Field F) (_ : Field L) (_ : Field M) (_ : Fintype F) (_ : Finite L)
      (_ : Finite M) (_ : Algebra K F) (_ : Algebra F L) (_ : Algebra F M) (_ : Algebra L M)
      (_ : IsScalarTower F L M) (_ : Algebra K M) (_ : IsScalarTower K F M),
      Nonempty (UniSquareData K F L M s l) := by
  classical
  let w := foldedWorkingDegree (Fintype.card K) s (l + 1)
  have : NeZero w := ⟨by dsimp [w, foldedWorkingDegree]; positivity⟩
  let F := foldedFieldExtension K w
  let _ : Fintype F := Fintype.ofFinite F
  let ce := foldedCycleExponent s (l + 1)
  let oe := foldedOrbitExponent s (l + 1)
  have hce : ce < oe := foldedOrbitExponent_lt hs
  have : NeZero (2 ^ ce) := ⟨by positivity⟩
  have : NeZero (2 ^ (oe - ce)) := ⟨by positivity⟩
  let L := foldedFieldExtension F (2 ^ ce)
  let M := foldedFieldExtension L (2 ^ (oe - ce))
  let _ : Algebra F M := ((algebraMap L M).comp (algebraMap F L)).toAlgebra
  let _ : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  let _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hL : finrank F L = 2 ^ ce := foldedFieldExtension_degree F (2 ^ ce)
  have hM : finrank F M = 2 ^ oe := by
    rw [← Module.finrank_mul_finrank F L M, hL, foldedFieldExtension_degree, ← pow_add,
      Nat.add_sub_cancel' hce.le]
  have hFK : finrank K F = w := foldedFieldExtension_degree K w
  have : FiniteDimensional K F := Module.finite_of_finrank_pos (by rw [hFK]; exact NeZero.pos w)
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM]; positivity)
  have : FiniteDimensional K M := Module.Finite.trans F M
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F L
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element_of_finite_top F M
  have hcard : foldedStretchLimit s (l + 1) ^ 2 + 2 ≤ Fintype.card F := by
    rw [Fintype.card_eq_nat_card, foldedFieldExtension_card, ← Fintype.card_eq_nat_card]
    exact foldedWorkingDegree_large Fintype.one_lt_card s (l + 1)
  let W : Finset F := Finset.univ.erase 0
  have hW : foldedStretchLimit s (l + 1) * foldedStretchLimit s (l + 1) < W.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [pow_two] at hcard
    omega
  obtain ⟨γ, _, hγ⟩ := exists_foldedOrder_of_large_trials _ W hW (by simp [W])
  have hm : foldedCycle s (l + 1) - 1 + 1 = foldedCycle s (l + 1) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  refine ⟨F, L, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨{
      m := foldedCycle s (l + 1) - 1
      m_succ := hm
      degF := hFK
      degL := hL.trans hm.symm
      degM := hM
      γ := γ
      γ_order := hγ
      α := α
      α_gen := hα
      β := β
      β_gen := hβ
      d := finrank K M
      basis := Module.finBasis K M }⟩⟩

end

end Counting
