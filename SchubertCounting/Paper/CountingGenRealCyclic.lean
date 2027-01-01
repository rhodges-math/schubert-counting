module

public import SchubertCounting.Paper.CountingCyclicTextAlgebra
public import SchubertCounting.Paper.CountingCyclicTextTranscendental

/-! # Lemmas 5.27 and 5.28

The field `K(𝐜, s)` is `CycField k m T` with `c_i = aVar i`, `s = bVar` and `h = m + 1`; the
automorphism `σ` is `cycAut`, the fixed field `F` is `CycFixed`, `diag_σ(f)` is `diagD f` and
`J_s` is `shiftS`. The algebra `𝒟` is `cycText`.

* `mem_cycText_iff_sum`: `𝒟` is the set of sums `∑_{j<h} diag_σ(f_j) J_s^j`, `f_j ∈ K(𝐜, s)`.
* `cyclic_division`: **Lemma 5.27**.
* `cyclicSplitRight`: the isomorphism `𝒟 ⊗_F K(𝐜, s) ≅ Mat_h(K(𝐜, s))` of `K(𝐜, s)`-algebras.
* `transcendental_extension`: **Lemma 5.28** for `𝒟`, with splitting field `F_spl(T)`.
-/

@[expose] public section

namespace Counting.CyclicText

open Matrix TensorProduct

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "F" => CycFixed k m T
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "𝒟" => cycText k m T
local notation "Idx" => Fin (m + 1) × Fin (m + 1)

/-- `diag_σ` is additive over finite sums. -/
theorem diagD_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    diagD k m T (∑ i ∈ s, f i) = ∑ i ∈ s, diagD k m T (f i) := by
  ext p q
  rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq
    simp [diagD, map_sum]
  · simp [diagD, Matrix.diagonal_apply_ne _ hpq]

/-- For `c` fixed by `σ`, `c · diag_σ(v) = diag_σ(c v)`. -/
theorem smul_diagD_of_fixed (c : F) (v : K) :
    (c : K) • diagD k m T v = diagD k m T ((c : K) * v) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [diagD, map_mul, pow_apply_fixed]
  · simp [diagD, Matrix.diagonal_apply_ne _ hpq]

/-- `𝒟` is the `F`-space of the sums `∑_{j=0}^{h-1} diag_σ(f_j) J_s^j` with
`f_j ∈ K(𝐜, s)`. -/
theorem mem_cycText_iff_sum (X : Mat) : X ∈ cycText k m T ↔
    ∃ f : Fin (m + 1) → K, X = ∑ j, diagD k m T (f j) * shiftS k m T ^ (j : ℕ) := by
  constructor
  · intro hX
    set b := textMatrixBasis k m T
    have hfix (r : Idx) : b.repr X r ∈ CycFixed k m T :=
      (mem_cycFixed_iff k m T _).mpr (textCoord_fixed k m T hX r)
    let c : Idx → F := fun r => ⟨b.repr X r, hfix r⟩
    refine ⟨fun j => ∑ i, (c (i, j) : K) * aVar k m T 0 ^ (i : ℕ), ?_⟩
    have hsum : X = ∑ r, (c r : K) • textBasis k m T r := by
      have h := b.sum_repr X
      simp only [b, textMatrixBasis_apply] at h
      exact h.symm
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagD_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [textBasis, ← smul_mul_assoc, smul_diagD_of_fixed]
  · rintro ⟨f, rfl⟩
    exact Subalgebra.sum_mem _ fun j _ =>
      mul_mem (diagD_mem k m T (f j)) (pow_mem (shiftS_mem k m T) _)

/-- The isomorphism `𝒟 ⊗_F K(𝐜, s) → Mat_h(K(𝐜, s))`, `A ⊗ d ↦ dA`, of `K(𝐜, s)`-algebras,
with `K(𝐜, s)` acting on the right factor. -/
noncomputable def cyclicSplitRight :
    letI := Algebra.TensorProduct.rightAlgebra (R := F) (A := 𝒟) (B := K)
    𝒟 ⊗[F] K ≃ₐ[K] Mat :=
  let e : 𝒟 ⊗[F] K ≃+* Mat := (cyclicSplit k m T).toRingEquiv
  letI := Algebra.TensorProduct.rightAlgebra (R := F) (A := 𝒟) (B := K)
  AlgEquiv.ofCommutes e fun r => by
    change cyclicSplit k m T ((1 : 𝒟) ⊗ₜ r) = algebraMap K Mat r
    rw [cyclicSplit_tmul, Algebra.algebraMap_eq_smul_one]
    rfl

/-- The splitting map `𝒟 ⊗_F K(𝐜, s) → Mat_h(K(𝐜, s))` sends `A ⊗ d` to `dA`. -/
theorem cyclicSplitRight_tmul (A : 𝒟) (d : K) :
    letI := Algebra.TensorProduct.rightAlgebra (R := F) (A := 𝒟) (B := K)
    cyclicSplitRight k m T (A ⊗ₜ d) = d • (A : Mat) :=
  cyclicSplit_tmul k m T A d

/-- **Lemma 5.27.** `𝒟` (the set of sums `∑_j diag_σ(f_j) J_s^j`, `mem_cycText_iff_sum`; its
division ring structure is `cycText.instDivisionRing`) is a central division algebra of degree
`h` over `F = K(𝐜, s)^σ`. The matrices `diag_σ(c₁^i) J_s^j`, `0 ≤ i, j < h`, form an `F`-basis
of `𝒟` (`cycTextBasis`) and a `K(𝐜, s)`-basis of `Mat_h(K(𝐜, s))` (`textMatrixBasis`), and
`𝒟 ⊗_F K(𝐜, s) → Mat_h(K(𝐜, s))`, `A ⊗ d ↦ dA`, is an isomorphism of `K(𝐜, s)`-algebras
(`cyclicSplitRight`). -/
theorem cyclic_division :
    (∀ X : Mat, X ∈ cycText k m T ↔
      ∃ f : Fin (m + 1) → K, X = ∑ j, diagD k m T (f j) * shiftS k m T ^ (j : ℕ)) ∧
    Algebra.IsCentral F 𝒟 ∧ Module.finrank F 𝒟 = (m + 1) ^ 2 ∧
    (∀ ij : Idx, (cycTextBasis k m T ij : Mat) =
      diagD k m T (aVar k m T 0 ^ (ij.1 : ℕ)) * shiftS k m T ^ (ij.2 : ℕ)) ∧
    (∀ ij : Idx, textMatrixBasis k m T ij =
      diagD k m T (aVar k m T 0 ^ (ij.1 : ℕ)) * shiftS k m T ^ (ij.2 : ℕ)) ∧
    (letI := Algebra.TensorProduct.rightAlgebra (R := F) (A := 𝒟) (B := K)
      ∀ (A : 𝒟) (d : K), cyclicSplitRight k m T (A ⊗ₜ d) = d • (A : Mat)) :=
  ⟨mem_cycText_iff_sum k m T, cycText_isCentral k m T, finrank_cycText k m T,
    cycTextBasis_apply k m T, fun ij => (textMatrixBasis_apply k m T ij).trans rfl,
    cyclicSplitRight_tmul k m T⟩

section Transcendental

variable [Fintype T]

local notation "F₀" => CycFixed k m Empty

attribute [local instance low] fixedAlgebra textAlgebraF textTower

/-- **Lemma 5.28** for the cyclic division algebra `𝒟` of Lemma 5.27 (splitting field
`F_spl = K(𝐜, s)`) and a finite set `T` of central indeterminates: `𝒟_T = cycText k m T` is a
central division algebra of degree `h` over `F(T)` with splitting field `F_spl(T)`
(`K(T) ⊗_{F(T)} 𝒟_T ≅ Mat_h(K(T))`), it is `𝒟 ⊗_F F(T)` and the division ring of fractions of
`𝒟[T]`, and every element is `P/f` with `P ∈ 𝒟[T]` and `0 ≠ f ∈ F[T]`. -/
theorem transcendental_extension :
    Function.Injective (evalK k m T) ∧ Algebra.IsCentral F 𝒟 ∧
      Module.finrank F 𝒟 = (m + 1) ^ 2 ∧
      (letI := (evalF k m T).toAlgebra; IsFractionRing (MvPolynomial T F₀) F) ∧
      Function.Bijective (baseChangeHom (S := F) (inclDAlg k m T)) ∧
      Function.Bijective (cyclicSplitHom k m T) ∧
      Function.Bijective (textFracHom k m T) ∧
      ∀ X : 𝒟, IsPolyFrac k m T X :=
  ⟨evalK_injective k m T, cycText_isCentral k m T, finrank_cycText k m T,
    isFractionRing_evalF k m T, textTensor_bijective k m T, cyclicSplitHom_bijective k m T,
    textFracHom_bijective k m T, exists_evalD_div k m T⟩

end Transcendental

end Counting.CyclicText
