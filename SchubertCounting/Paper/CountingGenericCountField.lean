module

public import SchubertCounting.Paper.CountingGenericCountPoly
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The countable field of a general target

For a nonzero polynomial `p` in the entries of a pair `(g, h)`, fix `k, b₁, b₂` from
`exists_pair_normal`. Then `T ↦ p(k T b₁, k P_{w₀} b₂)` is a nonzero polynomial `p'` in the lower
entries of `T`. Its coefficients generate a countable subfield `k₀ ⊆ ℂ`, and `p'` does not vanish
at a lower `T` whose lower entries are algebraically independent over `k₀`
(`exists_countable_generic`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial Cardinal

variable {n : ℕ}

/-- The generic lower triangular matrix, with a variable at each lower position. -/
noncomputable def genLower : Matrix (Fin n) (Fin n) (MvPolynomial (LowerPos n) ℂ) :=
  fun r c => if h : c ≤ r then X ⟨(r, c), h⟩ else 0

/-- Evaluating the generic lower matrix at the lower entries of a lower `T` gives `T`. -/
theorem genLower_map {T : Matrix (Fin n) (Fin n) ℂ} (hT : ∀ r c : Fin n, r < c → T r c = 0) :
    genLower.map (aeval fun e : LowerPos n => T e.row e.col) = T := by
  ext r c
  by_cases h : c ≤ r
  · rw [Matrix.map_apply]
    simp only [genLower, h, dite_true]
    exact MvPolynomial.aeval_X (R := ℂ) (fun e : LowerPos n => T e.row e.col) _
  · simp [genLower, h, hT r c (not_le.1 h)]

/-- **The countable field of a general target.** For a nonzero polynomial `p` in the entries
of a pair, there are `k` upper unitriangular, `b₁, b₂ ∈ B⁺` and a countable subfield `k₀ ⊆ ℂ`
with `p(k T b₁, k P_{w₀} b₂) ≠ 0` at every lower `T` whose lower entries are algebraically
independent over `k₀`. -/
theorem exists_countable_generic {p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ}
    (hp : p ≠ 0) :
    ∃ k b₁ b₂ : Matrix (Fin n) (Fin n) ℂ, IsUpperUni k ∧ InUpperBorel b₁ ∧ InUpperBorel b₂ ∧
      ∃ k₀ : Subfield ℂ, Countable k₀ ∧ ∀ T : Matrix (Fin n) (Fin n) ℂ,
        (∀ r c : Fin n, r < c → T r c = 0) →
        AlgebraicIndependent k₀ (fun e : LowerPos n => T e.row e.col) →
        aeval (pairEntries (k * T * b₁, k * permBlock Fin.revPerm * b₂)) p ≠ 0 := by
  obtain ⟨k, b₁, b₂, T₀, hk, hb₁, hb₂, hT₀, hp₀⟩ := exists_pair_normal hp
  set kC := k.map (C : ℂ →+* MvPolynomial (LowerPos n) ℂ)
  set p' : MvPolynomial (LowerPos n) ℂ := aeval (pairEntries
    (kC * genLower * b₁.map C, kC * permBlock Fin.revPerm * b₂.map C)) p
  have heval : ∀ T : Matrix (Fin n) (Fin n) ℂ, (∀ r c : Fin n, r < c → T r c = 0) →
      aeval (fun e : LowerPos n => T e.row e.col) p' =
        aeval (pairEntries (k * T * b₁, k * permBlock Fin.revPerm * b₂)) p := by
    intro T hT
    simp only [p']
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    set f := (aeval (R := ℂ) fun e : LowerPos n => T e.row e.col).toRingHom
    have hmap : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial (LowerPos n) ℂ), ∀ r c,
        aeval (fun e : LowerPos n => T e.row e.col) (M r c) = M.map f r c := fun _ _ _ => rfl
    have hc : ∀ M : Matrix (Fin n) (Fin n) ℂ, (M.map C).map f = M := fun M => by
      ext r c; simp [f]
    have hT' : genLower.map f = T := genLower_map hT
    rcases i with ⟨r, c⟩ | ⟨r, c⟩
    · simp only [pairEntries, Sum.elim_inl]
      rw [hmap, Matrix.map_mul, Matrix.map_mul, hc, hc, hT']
    · simp only [pairEntries, Sum.elim_inr]
      rw [hmap, Matrix.map_mul, Matrix.map_mul, hc, hc, permBlock_map]
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp₀
    rw [← heval T₀ hT₀, h0, map_zero]
  set k₀ := Subfield.closure (p'.coeffs : Set ℂ)
  have hk₀ : Countable k₀ := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 (Set.Finite.countable (Finset.finite_toSet _))
  obtain ⟨p'', hp''⟩ : p' ∈ Set.range (MvPolynomial.map k₀.subtype) :=
    mem_range_map_iff_coeffs_subset.2 fun x hx => ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨k, b₁, b₂, hk, hb₁, hb₂, k₀, hk₀, fun T hT hind => ?_⟩
  rw [← heval T hT, ← hp'']
  have hne : p'' ≠ 0 := by rintro rfl; exact hp' (by rw [← hp'', map_zero])
  have := aeval_map_algebraMap (R := k₀) (A := ℂ) (fun e : LowerPos n => T e.row e.col) p''
  rw [show MvPolynomial.map k₀.subtype p'' = MvPolynomial.map (algebraMap k₀ ℂ) p'' from rfl,
    this]
  intro h0
  exact hne (hind (by rw [h0, map_zero]))

end Counting
