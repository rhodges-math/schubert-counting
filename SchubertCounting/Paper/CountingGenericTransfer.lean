module

public import SchubertCounting.Paper.CountingGenericCharts

/-!
# From `ℂ` to `𝔽` (the general count (2.31))

The count (2.31) at a general target over `ℂ` is moved to `𝔽` through an isomorphism
`𝔽 ≅ ℂ` over the countable field `k₀` of coefficients. The conditions of (2.7)
are ring conditions on representatives, so they are transported by every ring isomorphism
(`IsPairSolution.map`, `SameFlagPair.map`, `solutionClasses_map`).

* `ComplexGeneralCount a a' z c`: over `ℂ`, there is a countable subfield `k₀` such that (2.7)
  has exactly `c` solutions at every lower target whose lower entries are algebraically
  independent over `k₀`.
* `generalCount_of_complex`: this gives `GeneralCount a a' z c`. A valued target with
  `ℚ`-independent values is moved by `IterPuiseux.transfer` to such a target over `ℂ`; the chart
  part holds over `𝔽` directly (`pairSolution_mem_charts`), since the lower entries of a valued
  target are algebraically independent over `ℂ` (`IterPuiseux.algebraicIndependent_of_valVec`).
-/

@[expose] public section

namespace Counting

open Matrix SeriesFields BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Map

variable {K K' : Type*} [Field K] [Field K'] (f : K →+* K')

/-- Ring homomorphisms preserve upper triangular matrices. -/
theorem IsUpper.map {b : Matrix (Fin n) (Fin n) K} (hb : IsUpper b) : IsUpper (b.map f) :=
  fun r c h => by simp [hb r c h]

/-- Ring homomorphisms preserve `B⁺`. -/
theorem InUpperBorel.map {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b) :
    InUpperBorel (b.map f) :=
  ⟨hb.1.map f, fun k => (hb.2 k).map f⟩

/-- Ring homomorphisms preserve lower unitriangular matrices. -/
theorem IsLowerUni.map {X : Matrix (Fin n) (Fin n) K} (hX : IsLowerUni X) :
    IsLowerUni (X.map f) :=
  ⟨fun r c h => by simp [hX.1 r c h], fun k => by simp [hX.2 k]⟩

/-- Ring homomorphisms preserve the open Richardson variety on representatives. -/
theorem InRichardson.map {a z : Equiv.Perm (Fin n)} {g : Matrix (Fin n) (Fin n) K}
    (hg : InRichardson a z g) : InRichardson a z (g.map f) := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, rfl⟩, ⟨X, b, hX, hb, he⟩⟩ := hg
  refine ⟨⟨b₁.map f, b₂.map f, hb₁.map f, hb₂.map f, ?_⟩, ⟨X.map f, b.map f, hX.map f,
    hb.map f, ?_⟩⟩
  · rw [Matrix.map_mul, Matrix.map_mul, permBlock_map]
  · rw [he, Matrix.map_mul, Matrix.map_mul, permBlock_map]

/-- Ring homomorphisms preserve the solutions of (2.7). -/
theorem IsPairSolution.map {a a' z : Equiv.Perm (Fin n)} {T F G : Matrix (Fin n) (Fin n) K}
    (h : IsPairSolution a a' z T F G) : IsPairSolution a a' z (T.map f) (F.map f) (G.map f) := by
  obtain ⟨hF, hG, b, hb, he⟩ := h
  exact ⟨hF.map f, hG.map f, b.map f, hb.map f, by rw [he, Matrix.map_mul, Matrix.map_mul]⟩

/-- Ring homomorphisms preserve equality of pairs of flags. -/
theorem SameFlagPair.map {p p' : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K}
    (h : SameFlagPair p p') : SameFlagPair (p.1.map f, p.2.map f) (p'.1.map f, p'.2.map f) := by
  obtain ⟨⟨b, hb, e⟩, ⟨b', hb', e'⟩⟩ := h
  exact ⟨⟨b.map f, hb.map f, by rw [e, Matrix.map_mul]⟩,
    ⟨b'.map f, hb'.map f, by rw [e', Matrix.map_mul]⟩⟩

end Map

section Classes

variable {K K' : Type*} [Field K] [Field K']

/-- **(2.7) at `g` has exactly `c` points**: representatives of `c` distinct pairs of flags
that exhaust the solutions (the first half of `PairCount`). -/
def SolutionClasses (a a' z : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K) (c : ℕ) :
    Prop :=
  ∃ sol : Fin c → Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
    (∀ i, IsPairSolution a a' z T (sol i).1 (sol i).2) ∧
    (∀ i j, SameFlagPair (sol i) (sol j) → i = j) ∧
    ∀ F G, IsPairSolution a a' z T F G → ∃ i, SameFlagPair (sol i) (F, G)

/-- Mapping by `φ` and then by `φ⁻¹` is the identity on matrices. -/
theorem map_symm_map (φ : K ≃+* K') (M : Matrix (Fin n) (Fin n) K) :
    (M.map φ).map φ.symm = M := by
  ext r c; simp

/-- Mapping by `φ⁻¹` and then by `φ` is the identity on matrices. -/
theorem map_map_symm (φ : K ≃+* K') (M : Matrix (Fin n) (Fin n) K') :
    (M.map φ.symm).map φ = M := by
  ext r c; simp

/-- **The count is transported by ring isomorphisms.** -/
theorem solutionClasses_map {a a' z : Equiv.Perm (Fin n)} {T : Matrix (Fin n) (Fin n) K}
    {c : ℕ} (φ : K ≃+* K') (h : SolutionClasses a a' z T c) :
    SolutionClasses a a' z (T.map φ) c := by
  obtain ⟨sol, hs, hd, hc⟩ := h
  refine ⟨fun i => ((sol i).1.map φ, (sol i).2.map φ), fun i => (hs i).map (φ : K →+* K'),
    fun i j hij => hd i j ?_, fun F G hFG => ?_⟩
  · have := hij.map (φ.symm : K' →+* K)
    simpa only [RingHom.coe_coe, map_symm_map] using this
  · have h' := hFG.map (φ.symm : K' →+* K)
    simp only [RingHom.coe_coe, map_symm_map] at h'
    obtain ⟨i, hi⟩ := hc _ _ h'
    refine ⟨i, ?_⟩
    have := hi.map (φ : K →+* K')
    simpa only [RingHom.coe_coe, map_map_symm] using this

end Classes

/-- **The general count over `ℂ`** ((2.31)): for some countable subfield
`k₀ ⊆ ℂ`, (2.7) has exactly `c` points at every lower target whose lower entries are
algebraically independent over `k₀`. -/
def ComplexGeneralCount (a a' z : Equiv.Perm (Fin n)) (c : ℕ) : Prop :=
  ∃ k₀ : Subfield ℂ, Countable k₀ ∧ ∀ T : Matrix (Fin n) (Fin n) ℂ,
    (∀ r c : Fin n, r < c → T r c = 0) →
      AlgebraicIndependent k₀ (fun e : LowerPos n => T e.row e.col) → SolutionClasses a a' z T c

/-- **The general point count at valued targets** ((2.31)): the count
over `ℂ` at targets in general position over a countable field gives `GeneralCount`. -/
theorem generalCount_of_complex {a a' z : Equiv.Perm (Fin n)} {c : ℕ}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hC : ComplexGeneralCount a a' z c) : GeneralCount a a' z c := by
  obtain ⟨k₀, hk₀, hcount⟩ := hC
  intro ω hω _ T hT
  have hne : ∀ e : LowerPos n, T e.row e.col ≠ 0 := fun e => (hT.2 e).1
  have hlin : LinearIndependent ℚ fun e : LowerPos n =>
      IterPuiseux.valVec (numLower n) (T e.row e.col) := by
    convert hω using 1
    funext e
    exact (hT.2 e).2
  refine ⟨?_, fun F G hs => pairSolution_mem_charts (k := ℂ) hz hz' hdim hT.1
    (IterPuiseux.algebraicIndependent_of_valVec _ _ hne hlin) hs⟩
  obtain ⟨φ, -, hP⟩ := IterPuiseux.transfer (numLower n) k₀ hk₀ _ hne hlin
  have hind : AlgebraicIndependent k₀ fun e : LowerPos n => (T.map φ) e.row e.col := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hne0
    exact hP P hne0 hP0
  have hlow : ∀ r c : Fin n, r < c → (T.map φ) r c = 0 := fun r c h => by
    simp [hT.1 r c h]
  have h := solutionClasses_map φ.symm (hcount _ hlow hind)
  rwa [map_symm_map] at h

end Counting
