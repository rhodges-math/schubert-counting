module

public import SchubertCounting.Paper.CountingOpTransferOutput
public import SchubertCounting.Paper.CountingSpecConstantOutput

/-! # Proposition 5.36: the operator transfer criterion

Let `h ≥ 1`. A label `L` is consistent over `K` exactly when `𝓜_𝒜` is invertible and, for
`G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)` over `K(q, 𝐗, 𝐘, T)` and the Gauss valuation `ν` trivial on
`K(𝐗, 𝐘)` with `ν(q) = Val_ω(L)` and `ν((T_a)_{ij}) = ω_a`, `min_{i,j} ν((G_p)_{ij}) = ω_p` at
every lower triangular position `p` ((5.37)).

If `𝓜_𝒜` is singular, `L` is inconsistent (`det_ne_zero_of_consistent`). Otherwise both
conditions are read off the path `𝐝(τ)` of (5.16) for one transcendental `δ`: consistency is
`𝐝(τ) = ω^δ` for all large `τ` ((5.38)), and (5.37) is `𝐝(0) = ω^δ` ((5.39)). By (5.41),
`d_p(τ) = μ_τ(g_p)` for one solution `g` of (2.10) over the division algebra `D` of
Proposition 5.31, so Lemma 5.9 makes `𝐝` constant on `[0, ∞)`.

* `transfer`: **Proposition 5.36**.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText Incidence Finset
open BruhatIntervals.TypeA

noncomputable section

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w

/-- **Proposition 5.36.** Let `h ≥ 1` and let `ω` be a strictly Monge basis of `ℚ^N`. A label
`L` is consistent over `K` if and only if `𝓜_𝒜` is invertible and
`min_{i,j} ν((G_p)_{ij}) = ω_p` for every lower triangular position `p`, where
`G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)` and `ν` is the Gauss valuation on `K(q, 𝐗, 𝐘, T)` trivial on
`K(𝐗, 𝐘)` with `ν(q) = Val_ω(L)` and `ν((T_a)_{ij}) = ω_a` ((5.37)). -/
theorem transfer {h : ℕ} (hh : 0 < h)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE ζ α)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ α′)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (L : Label n (numParams α α′ ζ)) (hL : L.IsLabel ζ) :
    IsConsistentOver u v w K ω L ↔
      IsUnit (opAnchor α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K)) ∧
      ∀ p : LowerPos n, (Finset.univ.inf fun ij : Fin h × Fin h =>
        lexGauss (opCosts u v w h ω L)
          (opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K)
            (genT u v w h K) p ij.1 ij.2)) = ↑(toLex (ω p)) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, (Nat.succ_pred_eq_of_pos hh).symm⟩
  by_cases hU : IsUnit (opAnchor α α′ ζ L (genQ u v w (m + 1) K) (genX u v w (m + 1) K)
    (genY u v w (m + 1) K))
  swap
  · exact iff_of_false (fun hc => hU ((opAnchor_isUnit_iff u v w m K L).mpr
      (det_ne_zero_of_consistent u v w m K L ω hc))) fun h => hU h.1
  obtain ⟨ε₁, hε₁, h539⟩ := operator_ordinary u v w m K ha ha' L ω
    ((opAnchor_isUnit_iff u v w m K L).mp hU)
  obtain ⟨ε₂, hε₂, h541⟩ := operator_generic u v w m K L ω hm
  obtain ⟨δ, h0, hδ, ht⟩ := exists_transcendental_real_lt (lt_min hε₁ hε₂)
  rw [h539 δ h0 (hδ.trans_le (min_le_left _ _)) ht, and_iff_right hU]
  obtain ⟨hmδ, h2⟩ := h541 δ h0 (hδ.trans_le (min_le_right _ _)) ht
  rw [h2]
  let f := realPriority δ b
  have hind : LinearIndependent ℚ (f ∘ ω) :=
    hω.map' f (LinearMap.ker_eq_bot.mpr (realPriority_injective ht b))
  have hE := (isUnit_opAnchor_stat_iff u v w m K L).mp hU
  obtain ⟨S, hS⟩ := exists_sol u v w m K L hE
  choose μ hμ using fun τ => exists_mu u v w m K L ω δ τ
  have hpath (τ : ℝ) (hτ : 0 ≤ τ) (e : LowerPos n) :
      μ τ (solMat u v w m K S e.row e.col) = opMin u v w m K L ω δ τ e :=
    transfer_output u v w m K L ω δ hτ (μ τ) (hμ τ) hE S hS e
  have key : (∃ τ₀, 0 ≤ τ₀ ∧ ∀ p, opMin u v w m K L ω δ τ₀ p = ↑(f (ω p))) →
      ∀ τ ≥ 0, ∀ p, opMin u v w m K L ω δ τ p = ↑(f (ω p)) := by
    rintro ⟨τ₀, hτ₀0, hτ₀⟩ τ hτ p
    have hg0 (e : LowerPos n) : solMat u v w m K S e.row e.col ≠ 0 := by
      intro h
      have he := hpath τ₀ hτ₀0 e
      rw [h, AddValuation.map_zero, hτ₀ e] at he
      exact WithTop.top_ne_coe he
    have hc := constant_output hbal ha ha' L hL ω hind hmδ (xD u v w m K) (yD u v w m K) S
      (solMat u v w m K S) rfl hg0 Set.ordConnected_Ici μ
      (fun τ hτ i => mu_xD u v w m K L ω δ hτ (μ τ) (hμ τ) i)
      (fun τ hτ j => mu_yD u v w m K L ω δ hτ (μ τ) (hμ τ) j)
      (fun τ _ j => by rw [hS]; exact mu_zD u v w m K L ω δ τ (μ τ) (hμ τ) j)
      (mu_piecewise u v w m K L ω δ μ hμ hE S hS hg0) (Set.mem_Ici.mpr hτ₀0)
      (funext fun e => by
        change val0 (μ τ₀) (solMat u v w m K S e.row e.col) = f (ω e)
        rw [val0, hpath τ₀ hτ₀0 e, hτ₀ e]
        rfl) τ hτ
    rw [← hpath τ hτ p, ← coe_val0 _ (hg0 p)]
    exact congrArg _ (congrFun hc p)
  constructor
  · rintro ⟨τ₀, hτ₀⟩
    exact key ⟨max τ₀ 0, le_max_right _ _, hτ₀ _ (le_max_left _ _)⟩ 0 le_rfl
  · intro h
    exact ⟨0, fun τ hτ => key ⟨0, le_rfl, h⟩ τ hτ⟩

end

end Counting.OpTransfer
