module

public import SchubertCounting.Paper.CountingOpCoeffField
public import SchubertCounting.Paper.CountingOpTransfer

/-! # Proposition 5.36: the operator transfer criterion

Let `h ≥ 1` and `P = 𝓜` at the generic `q, 𝐗, 𝐘` of `K(𝐗, 𝐘)(q)`, with the Gauss valuation `ν`
trivial on `K(𝐗, 𝐘)` and `[ν(q_i)]_i = Q_{ω,L}`. A label `L` is consistent over `K` exactly when
`P_𝒜` is invertible and (5.37) holds:
`min_{a ∈ 𝒜} {min_{i,j} ν([(P P_𝒜⁻¹)_{p,a}]_{ij}) + ω_a} = ω_p` at every lower triangular
position `p`.

The left side of (5.37) is `min_{i,j} ν((G_p)_{ij})` for the solution `G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)`
with generic anchors `T_a` of value `ω_a`: by (5.35) each entry of `G_p` is a linear form in the
entries of the `T_a` with coefficients the entries of the blocks `(P P_𝒜⁻¹)_{p,a}`
(`coeffMin_eq_psi`). The proof is that of §5.4 (`transfer`): if `P_𝒜` is singular, `L` is
inconsistent; otherwise consistency is `𝐝(τ) = ω^δ` for large `τ` ((5.38)), the equalities
(5.37) are `𝐝(0) = ω^δ` ((5.39)), and `𝐝(τ) = μ_τ(g_p)` for one solution `g` over the division
algebra `D` of Proposition 5.31 ((5.41)), so Lemma 5.9 makes `𝐝` constant on `[0, ∞)`.

* `coeffMin`: the left side of (5.37).
* `coeffMin_eq_psi`: it is the least valuation of an entry of `Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)_p`.
* `coeffMin_anchor`: at an anchor, (5.37) holds.
* `operator_generic_blocks`: **(5.39)**.
* `transfer_blocks`: **Proposition 5.36**.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText Incidence Finset AnchorColumn
open BruhatIntervals.TypeA

noncomputable section

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ

/-- **The left side of (5.37)** at a lower position `p`:
`min_{a ∈ 𝒜} {min_{i,j} ν([(P P_𝒜⁻¹)_{p,a}]_{ij}) + ω_a}`, the inner minimum over the entries of
the `h² × h²` block `(P P_𝒜⁻¹)_{p,a}`. -/
def coeffMin (ω : LowerPos n → Fin b → ℚ) (L : Label n d) (p : LowerPos n) :
    WithTop (Lex (Fin b → ℚ)) :=
  univ.inf fun a : AllowedPos ζ =>
    (univ.inf fun ij : (Fin h × Fin h) × (Fin h × Fin h) =>
      coeffGauss u v w K h ω L (opCoeff u v w K h L (p, ij.1) (a, ij.2))) +
    ↑(toLex (ω (anchorRows ζ L a)))

omit [Field K] in
/-- Merging the minimum over the anchors with the minima over the entries of the blocks. -/
private theorem inf_inf_prod {A B C Λ : Type*} [Fintype A] [Fintype B] [Fintype C]
    [LinearOrder Λ] [OrderTop Λ] (F : A → B → C → Λ) :
    (univ.inf fun a => univ.inf fun bc : B × C => F a bc.1 bc.2) =
      univ.inf fun t : B × (A × C) => F t.2.1 t.1 t.2.2 :=
  le_antisymm
    (Finset.le_inf fun t _ => (Finset.inf_le (mem_univ t.2.1)).trans
      (Finset.inf_le (f := fun bc : B × C => F t.2.1 bc.1 bc.2) (mem_univ (t.1, t.2.2))))
    (Finset.le_inf fun a _ => Finset.le_inf fun bc _ =>
      Finset.inf_le (f := fun t : B × (A × C) => F t.2.1 t.1 t.2.2) (mem_univ (bc.1, (a, bc.2))))

/-- When `P_𝒜` is invertible, the left side of (5.37) is `min_a {ν_min(C_{p,a}) + ω_a}` for
`C = 𝓜 (𝓜_𝒜)⁻¹` over `K(q, 𝐗, 𝐘)`. -/
theorem coeffMin_eq_colMin (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (p : LowerPos n) :
    coeffMin u v w K h ω L p =
      colMin u v w K h (baseGauss u v w K h ω L) (fun f => toLex (ω (anchorRows ζ L f))) L p := by
  simp only [coeffMin, coeffGauss_opCoeff u v w K h ω L hU]
  have hadd (a : AllowedPos ζ) :
      (univ.inf fun ij : (Fin h × Fin h) × (Fin h × Fin h) =>
        baseGauss u v w K h ω L (baseC u v w K h L (p, ij.1) (a, ij.2))) +
          ↑(toLex (ω (anchorRows ζ L a))) =
      univ.inf fun ij : (Fin h × Fin h) × (Fin h × Fin h) =>
        baseGauss u v w K h ω L (baseC u v w K h L (p, ij.1) (a, ij.2)) +
          ↑(toLex (ω (anchorRows ζ L a))) := by
    rw [add_comm, add_inf_withTop]
    exact Finset.inf_congr rfl fun ij _ => add_comm _ _
  rw [Finset.inf_congr rfl fun a _ => hadd a, colMin]
  exact inf_inf_prod fun a x y =>
    baseGauss u v w K h ω L (baseC u v w K h L (p, x) (a, y)) + ↑(toLex (ω (anchorRows ζ L a)))

/-- **The left side of (5.37) is the least valuation of an entry of `G_p`** for the solution
`G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)` with generic anchors `T_a` of value `ω_a`, when `P_𝒜` is
invertible. -/
theorem coeffMin_eq_psi (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (p : LowerPos n) :
    coeffMin u v w K h ω L p =
      univ.inf fun ij : Fin h × Fin h => lexGauss (opCosts u v w h ω L)
        (opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K) (genT u v w h K) p
          ij.1 ij.2) := by
  rw [coeffMin_eq_colMin u v w K h ω L hU, opPsi_value]

/-- `ν(x) = c_x` for an indeterminate `x` of `K(q, 𝐗, 𝐘, T)`. -/
private theorem lexGauss_opVar (c : OpVar u v w h → Fin b → ℚ) (x : OpVar u v w h) :
    lexGauss c (opVar u v w h K x) = ↑(toLex (c x)) := by
  rw [opVar, lexGauss, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply,
    weightedGaussVal_X]
  rfl

/-- **At an anchor `a`, (5.37) holds**: `G_a = T_a`, whose entries have value `ω_a`. -/
theorem coeffMin_anchor (hh : 0 < h) (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (f : AllowedPos ζ) :
    coeffMin u v w K h ω L (anchorRows ζ L f) = ↑(toLex (ω (anchorRows ζ L f))) := by
  rw [coeffMin_eq_psi u v w K h ω L hU,
    opPsi_anchor α α′ ζ L _ _ _ _ ((isUnit_coeffAnchor_iff u v w K h L).1 hU) f]
  have hc (ij : Fin h × Fin h) : lexGauss (opCosts u v w h ω L) (genT u v w h K f ij.1 ij.2) =
      ↑(toLex (ω (anchorRows ζ L f))) := lexGauss_opVar u v w K h _ _
  rw [Finset.inf_congr rfl fun ij _ => hc ij]
  exact Finset.inf_const ⟨(⟨0, hh⟩, ⟨0, hh⟩), Finset.mem_univ _⟩ _

/-- **(5.39).** When `P_𝒜` is invertible, there is `ε₂ > 0` such that for every transcendental
`δ ∈ (0, ε₂)`, `ω^δ` is strictly Monge and the equalities in (5.37) hold if and only if
`𝐝(0) = ω^δ`. -/
theorem operator_generic_blocks (m : ℕ) (L : Label n d) (ω : LowerPos n → Fin b → ℚ)
    (hm : IsStrictMonge ω) (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K (m + 1))
      (coeffX u v w K (m + 1)) (coeffY u v w K (m + 1)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      IsStrictMongeValue (realPriority δ b ∘ ω) ∧
      ((∀ p : LowerPos n, coeffMin u v w K (m + 1) ω L p = ↑(toLex (ω p))) ↔
        ∀ p, opMin u v w m K L ω δ 0 p = ↑(realPriority δ b (ω p))) := by
  obtain ⟨ε, hε, hg⟩ := operator_generic u v w m K L ω hm
  refine ⟨ε, hε, fun δ h0 hδ ht => ⟨(hg δ h0 hδ ht).1, ?_⟩⟩
  simp only [coeffMin_eq_psi u v w K (m + 1) ω L hU]
  exact (hg δ h0 hδ ht).2

end

section Transfer

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w

/-- **Proposition 5.36.** Let `h ≥ 1`, let `ω` be a strictly Monge basis of `ℚ^N`, and put
`P = 𝓜` at the generic `q, 𝐗, 𝐘` of `K(𝐗, 𝐘)(q)`. A label `L` is consistent over `K` if and
only if `P_𝒜` is invertible over `K(𝐗, 𝐘)(q)` and (5.37)
`min_{a ∈ 𝒜} {min_{i,j} ν([(P P_𝒜⁻¹)_{p,a}]_{ij}) + ω_a} = ω_p` holds at every lower triangular
position `p`, for the Gauss valuation `ν` trivial on `K(𝐗, 𝐘)` with `[ν(q_i)]_i = Q_{ω,L}`. -/
theorem transfer_blocks {h : ℕ} (hh : 0 < h)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE ζ α)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ α′)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (L : Label n (numParams α α′ ζ)) (hL : L.IsLabel ζ) :
    IsConsistentOver u v w K ω L ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) ∧
      ∀ p : LowerPos n, coeffMin u v w K h ω L p = ↑(toLex (ω p)) := by
  rw [transfer u v w K hh hbal ha ha' ω hω hm L hL, isUnit_coeffAnchor_iff]
  refine and_congr_right fun hU => forall_congr' fun p => ?_
  rw [coeffMin_eq_psi u v w K h ω L ((isUnit_coeffAnchor_iff u v w K h L).2 hU)]

end Transfer

end Counting.OpTransfer
