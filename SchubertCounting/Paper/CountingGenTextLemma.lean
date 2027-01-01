module

public import SchubertCounting.Paper.CountingGenTextSplit
public import SchubertCounting.Paper.CountingCyclicTextAlgebra

/-! # Lemma 5.28 for an arbitrary central division algebra

Let `D` be a central division algebra of degree `h` over `F`, split by `F_spl` through
`e : F_spl ⊗_F D ≅ Mat_h(F_spl)`, and let `T` be a finite set of central indeterminates. In
`𝒟_T = F(T) ⊗_F D`:

* `transcendental_extension_gen`: **Lemma 5.28**.
* `transcendental_extension_cyc`: the case of the cyclic algebra `𝒟` of Lemma 5.27, split by
  `K(𝐜, s)` (`Counting.CyclicText.cyclicSplitLeft`).
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar

noncomputable section

variable {F D Fs : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field Fs] [Algebra F Fs]
variable (T : Type*) [Fintype T] {h : ℕ}

local notation "FT" => FractionRing (MvPolynomial T F)
local notation "FsT" => FractionRing (MvPolynomial T Fs)
local notation "DT" => FT ⊗[F] D

/-- **Lemma 5.28.** Let `D` be a central division algebra over `F` with splitting field `F_spl`,
given by `e : F_spl ⊗_F D ≅ Mat_h(F_spl)`, and let `T` be a finite set of indeterminates,
central over `D`. Then `𝒟_T = F(T) ⊗_F D` is a division algebra with center
`F(T)` and `dim_{F(T)} 𝒟_T = h²`; `F_spl(T)` splits it: `F_spl(T) ⊗_{F(T)} 𝒟_T → Mat_h(F_spl(T))`
(`splitHomT`, extending `e`) is an isomorphism; `𝒟_T` is the division ring of fractions of
`D[T]` (`Frac(D[T]) → 𝒟_T`, extending `D[T] → 𝒟_T`, is bijective); and every element of `𝒟_T`
is `P/f` with `P ∈ D[T]` and `0 ≠ f ∈ F[T]`. -/
theorem transcendental_extension_gen [Algebra.IsCentral F D] [FiniteDimensional F D]
    (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    letI := fracAlgebraT F T Fs
    (Nontrivial DT ∧ ∀ X : DT, IsUnit X ∨ X = 0) ∧ Algebra.IsCentral FT DT ∧
      Module.finrank FT DT = h ^ 2 ∧ Function.Bijective (splitHomT T e) ∧
      (∀ d : D, splitHomT T e (1 ⊗ₜ (1 ⊗ₜ d)) = (e (1 ⊗ₜ d)).map (algebraMap Fs FsT)) ∧
      Function.Bijective (fracT (F := F) (D := D) (T := T)) ∧
      (∀ P : Polys D T, fracT (F := F) (ofPoly P) = evalT F D T P) ∧
      ∀ X : DT, IsPolyFracT X :=
  ⟨⟨nontrivial_T, isUnit_or_eq_zero_T⟩, isCentral_T, finrank_T.trans (finrank_of_split e),
    splitHomT_bijective T e, splitHomT_one_tmul T e, fracT_bijective, fracT_ofPoly,
    exists_evalT_div⟩

end

section Cyclic

open CyclicText

variable (k : Type) [Field k] (m : ℕ) (T : Type) [Fintype T]

local notation "F₀" => CycFixed k m Empty
local notation "K₀" => CycField k m Empty
local notation "𝒟₀" => cycText k m Empty

/-- **Lemma 5.28** for the cyclic division algebra `𝒟` of Lemma 5.27 over `F = K(𝐜, s)^σ`, split
by `K(𝐜, s)` through `cyclicSplitLeft`: the case `D = 𝒟` of `transcendental_extension_gen`.
(`Counting.CyclicText.transcendental_extension` realizes the same `𝒟_T` inside
`Mat_h(K(𝐜, s, T))`, through `F(T) ⊗_F 𝒟 ≅ cycText k m T`.) -/
theorem transcendental_extension_cyc :
    letI := fracAlgebraT F₀ T K₀
    letI : Algebra.IsCentral F₀ 𝒟₀ := cycText_isCentral k m Empty
    let DT := FractionRing (MvPolynomial T F₀) ⊗[F₀] 𝒟₀
    (Nontrivial DT ∧ ∀ X : DT, IsUnit X ∨ X = 0) ∧
      Algebra.IsCentral (FractionRing (MvPolynomial T F₀)) DT ∧
      Module.finrank (FractionRing (MvPolynomial T F₀)) DT = (m + 1) ^ 2 ∧
      Function.Bijective (splitHomT T (cyclicSplitLeft k m Empty)) ∧
      Function.Bijective (fracT (F := F₀) (D := 𝒟₀) (T := T)) ∧
      ∀ X : DT, IsPolyFracT X :=
  letI : Algebra.IsCentral F₀ 𝒟₀ := cycText_isCentral k m Empty
  have h := transcendental_extension_gen T (cyclicSplitLeft k m Empty)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Cyclic

end Counting.GenText
