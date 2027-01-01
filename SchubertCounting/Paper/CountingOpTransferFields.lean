module

public import SchubertCounting.Paper.CountingOpTransferPath
public import SchubertCounting.Paper.CountingOpTransferMap
public import SchubertCounting.Paper.CountingGenRealValuation
public import SchubertCounting.Paper.CountingGaussTransferNestedWeights
public import SchubertCounting.Paper.CountingGaussTransferMarkedEndpoint

/-! # The field `K(q, H, T)` of Proposition 5.31 in the proof of Proposition 5.36

Apply Proposition 5.31 with the scalars `q` and the matrices `Z = (H_i)_i ∪ (T_a)_a`
(`ZIdx = Fin ℓ(w) ⊕ 𝒜`); its field `K(q, Z)` is `EField`. Two fields map into it:

* `pathEmb : K(H)(q, T) → K(q, H, T)`; `pathEmb_val`: for `τ ≥ 0` it carries the Gauss valuation
  of Proposition 5.31(ii) with `ν(q) = Val_{ω^δ}(L)`, `τ` on the entries of `H` and `ω_a^δ` on the
  entries of `T_a` to `ν_τ` (`pathVal`) — since `ord₀` is the least total degree in `H`.
* `statEmb : K(q, 𝐗, 𝐘, T) → K(q, H, T)`, `𝐗_i ↦ Id + H_i`, `𝐘_j ↦ (Id + H_{ℓ(v)+j})ᵀ`;
  `statEmb_val`: it carries the valuation at `τ = 0` to the Gauss valuation `ν^δ` trivial on
  `K(𝐗, 𝐘)` of Corollary 5.8.
* `pathEmb_psi`, `statEmb_psi`: both carry `Ψ^(h)_𝒜` to the same `Ψ^(h)_𝒜` over `K(q, H, T)`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "Idx" => Fin (m + 1) × Fin (m + 1)

/-- The indices of the matrices `Z`: `H_i` (`inl i`) and `T_a` (`inr a`). -/
abbrev ZIdx := Fin (numParams α α′ ζ) ⊕ AllowedPos ζ

/-- The field `K(q, H, T)` of Proposition 5.31. -/
abbrev EField := genField K m (Fin (numParams α α′ ζ)) (ZIdx u v w)

local notation "GV" => GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w)

/-- The indeterminates of `K(H)(q, T)`, flattened, are those of `K(q, H, T)`. -/
def flatEquiv : (Fin d ⊕ AVar w (m + 1)) ⊕ HVar u v w (m + 1) ≃ GV where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr x) => Sum.inr (Sum.inr x.1, blockEquiv (m + 1) x.2)
    | Sum.inr x => Sum.inr (Sum.inl x.1, x.2)
  invFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl i, bc) => Sum.inr (i, bc)
    | Sum.inr (Sum.inr a, bc) => Sum.inl (Sum.inr (a, (blockEquiv (m + 1)).symm bc))
  left_inv x := by
    rcases x with (i | ⟨a, k⟩) | ⟨i, bc⟩ <;> simp
  right_inv x := by
    rcases x with i | ⟨i | a, bc⟩ <;> simp

/-- The weights of Proposition 5.31(ii): `Val_{ω^δ}(L)` on `q`, `τ` on `H`, `ω_a^δ` on `T_a`. -/
def eWeights {b : ℕ} (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) : GV → ℝ :=
  realWeights m (Fin d) (ZIdx u v w) (realPriority δ b ∘ L.values ω)
    (Sum.elim (fun _ => τ) fun a => realPriority δ b (ω (anchorRows ζ L a)))

/-- `K(H)(q, T) → K(q, H, T)`. -/
def pathEmb : pathField u v w (m + 1) K →+* EField u v w m K :=
  (renameFraction (F := K) (flatEquiv u v w m) (flatEquiv u v w m).injective).comp nestedToFlat

omit [Field K] in
/-- The cost of a renamed monomial is the cost with the composed weights. -/
theorem gaussCosts_mapDomain {σ τ : Type*} (f : σ → τ) (c : τ → ℝ) (x : σ →₀ ℕ) :
    gaussCosts c (x.mapDomain f) = gaussCosts (c ∘ f) x := by
  classical
  have h : (gaussCosts c).comp (Finsupp.mapDomain.addMonoidHom f) = gaussCosts (c ∘ f) := by
    apply Finsupp.addHom_ext
    intro i k
    simp [Finsupp.mapDomain_single, gaussCosts_single]
  exact congrArg (fun g : (σ →₀ ℕ) →+ ℝ => g x) h

variable {b : ℕ}

/-- **The valuation `ν_τ` on `K(H)(q, T)` is the Gauss valuation in `q, H, T` over `K`** with the
values `Val_{ω^δ}(L)`, `τ` and `ω_a^δ`. -/
theorem pathEmb_val (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : pathField u v w (m + 1) K) :
    Counting.weightedGaussFrac zeroConstantValuation (gaussCosts (eWeights u v w m L ω δ τ))
        (pathEmb u v w m K x) = pathVal u v w (m + 1) K L ω δ τ x := by
  rw [pathVal, scaledValuation_ordZero K _ hτ, ← weightedGaussFrac_nestedToFlat_combine,
    combineGaussCosts_gaussCosts, pathEmb, RingHom.comp_apply,
    weightedGaussFrac_rename_of_costs]
  intro x
  rw [gaussCosts_mapDomain]
  congr 2
  funext y
  rcases y with (i | ⟨a, k⟩) | ⟨i, bc⟩ <;> rfl

/-- `pathEmb` sends `q_i` to `q_i`. -/
theorem pathEmb_q (i : Fin d) :
    pathEmb u v w m K (pathHom u v w (m + 1) K (X i)) = genQv K m (Fin d) (ZIdx u v w) i := by
  simp [pathEmb, pathHom, genFracH, genFrac, inlFrac_algebraMap, nestedPolynomialToFlat,
    flatEquiv, genQv]

/-- `pathEmb` sends the entries of the matrix variables `H` to entries of the `Z_i`. -/
theorem pathEmb_H (x : HVar u v w (m + 1)) :
    pathEmb u v w m K (pathHom u v w (m + 1) K (C (X x))) =
      genZ K m (Fin d) (ZIdx u v w) (Sum.inl x.1) x.2.1 x.2.2 := by
  simp [pathEmb, pathHom, genFracH, genFrac, inlFrac_algebraMap, nestedPolynomialToFlat,
    flatEquiv, genZ, renameFraction_algebraMap]

/-- `pathEmb` sends the anchor variables to the entries of the anchor matrices. -/
theorem pathEmb_T (a : AllowedPos ζ) (k : Fin ((m + 1) * (m + 1))) :
    pathEmb u v w m K (anchorVar (K := FractionRing (HRing u v w (m + 1) K)) (σ := Fin d) (a, k)) =
      genZ K m (Fin d) (ZIdx u v w) (Sum.inr a) (blockEquiv (m + 1) k).1
        (blockEquiv (m + 1) k).2 := by
  simp [pathEmb, anchorVar, nestedPolynomialToFlat, flatEquiv, genZ]

end

end Counting.OpTransfer
