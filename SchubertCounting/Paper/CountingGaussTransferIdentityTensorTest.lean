module

public import SchubertCounting.Paper.CountingGaussTransferIdentityTensorValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Comparing the scalar and identity-tensor anchor tests. -/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial
open scoped Kronecker

variable {F σ τ a j r : Type*} [Field F] [Fintype σ] [Fintype τ] [Fintype a] [DecidableEq a]
variable [Fintype j] [DecidableEq j] [Nonempty j] [Fintype r]

local notation "PF" s => (MvPolynomial s F)
local notation "RF" s => (FractionRing (MvPolynomial s F))

/-- The scalar graph test in terms of the minima of the coefficient values
plus the anchor values. -/
def ScalarMinGraphTest (ν : AddValuation (RF σ) (WithTop ℝ)) (A : Matrix r a (RF σ))
    (obs : a → r) (β : a → ℝ) (ω : r → ℝ) : Prop :=
  ∃ U : (Matrix a a (RF σ))ˣ, (U : Matrix a a (RF σ)) = A.submatrix obs id ∧
    ∀ p, (Finset.univ.inf fun q => ν ((A * (↑U⁻¹ : Matrix a a (RF σ))) p q) + ↑(β q)) = ↑(ω p)

omit [Fintype σ] [Fintype τ] in
private theorem isUnit_map_anchor_iff (e : (RF σ) →+* (RF τ)) (A : Matrix a a (RF σ)) :
    IsUnit (A.map e) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero]
  change (e.mapMatrix A).det ≠ 0 ↔ _
  rw [← e.map_det]
  exact map_ne_zero_iff e e.injective

omit [Fintype r] in
/-- An independent split anchor vector preserves the scalar graph criterion
when the incidence is tensored with the identity. -/
theorem identityTensor_blockGraph_iff (ν₀ : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (f : σ → τ) (g : a × j → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f)
    (A : Matrix r a (RF σ)) (obs : a → r) (t : a → RF σ) (Q : (Matrix j j (RF σ))ˣ)
    (β : a → ℝ) (ω : r → ℝ)
    (ht : ∀ p, weightedGaussFrac ν₀ w (renameFraction f hf (t p)) = ↑(β p))
    (hQ : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((Q : Matrix j j (RF σ)) i k)))
    (hQi : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((↑Q⁻¹ : Matrix j j (RF σ)) i k)))
    (hX : ∀ p, weightedGaussFrac ν₀ w (algebraMap (PF τ) (RF τ) (X (g p))) = 0) :
    let ν := weightedGaussFrac ν₀ w
    let e := renameFraction (F := F) f hf
    let X₀ (q : a × j) := algebraMap (PF τ) (RF τ) (X (g q))
    BlockGraphTest ν (A.map e ⊗ₖ (1 : Matrix j j (RF τ))) (fun q => (obs q.1, q.2))
      (splitAnchorVector e t (Q : Matrix j j (RF σ)) X₀) ω ↔
      ScalarMinGraphTest (weightedGaussFrac ν₀ (w.comp (Finsupp.mapDomain.addMonoidHom f)))
          A obs β ω := by
  let ν := weightedGaussFrac ν₀ w
  let v := weightedGaussFrac ν₀ (w.comp (Finsupp.mapDomain.addMonoidHom f))
  let e : (RF σ) →+* (RF τ) := renameFraction f hf
  let X₀ (q : a × j) := algebraMap (PF τ) (RF τ) (X (g q))
  let A₁ := A.map e ⊗ₖ (1 : Matrix j j (RF τ))
  let t₁ := splitAnchorVector e t (Q : Matrix j j (RF σ)) X₀
  let obs₁ (q : a × j) := (obs q.1, q.2)
  let pack : (Matrix a a (RF σ))ˣ → (Matrix (a × j) (a × j) (RF τ))ˣ :=
    Units.map ((tensorIdentityHom (F := RF τ)).comp e.mapMatrix).toMonoidHom
  have hpack (U : (Matrix a a (RF σ))ˣ)
      (hU : (U : Matrix a a (RF σ)) = A.submatrix obs id) :
      (pack U : Matrix (a × j) (a × j) (RF τ)) = A₁.submatrix obs₁ id := by
    change (↑U : Matrix a a (RF σ)).map e ⊗ₖ (1 : Matrix j j (RF τ)) = _
    rw [hU]
    rfl
  have hvalue (U : (Matrix a a (RF σ))ˣ) (p : r) :
      blockMin ν (fun k : j => solveBlockGraph A₁ (pack U) t₁ (p, k)) =
        Finset.univ.inf fun q => v ((A * (↑U⁻¹ : Matrix a a (RF σ))) p q) + ↑(β q) := by
    let G := A * (↑U⁻¹ : Matrix a a (RF σ))
    have hmul : A₁ * (↑(pack U)⁻¹ : Matrix (a × j) (a × j) (RF τ)) = G.map e ⊗ₖ
        (1 : Matrix j j (RF τ)) := by
      change (A.map e ⊗ₖ (1 : Matrix j j (RF τ))) *
        ((↑U⁻¹ : Matrix a a (RF σ)).map e ⊗ₖ (1 : Matrix j j (RF τ))) = _
      rw [← mul_kronecker_mul, one_mul, ← Matrix.map_mul]
    have hentry (k : j) : ν (solveBlockGraph A₁ (pack U) t₁ (p, k)) =
        Finset.univ.inf fun q => v (G p q) + ↑(β q) := by
      rw [solveBlockGraph, hmul]
      have heq := value_identityTensor_mulVec ν₀ w f g hfg hf G t Q β ht hQ hQi hX p k
      change ν (((G.map e ⊗ₖ (1 : Matrix j j (RF τ))) *ᵥ t₁) (p, k)) =
        Finset.univ.inf (fun q => ν (e (G p q)) + ↑(β q)) at heq
      have hv (x : RF σ) : ν (e x) = v x := weightedGaussFrac_rename_of_costs f hf ν₀ w _
        (fun _ => rfl) x
      simpa only [hv] using heq
    rw [blockMin]
    simp only [hentry, Finset.inf_const, Finset.univ_nonempty, G]
  constructor
  · rintro ⟨W, hW, hvals⟩
    have hunit : IsUnit ((A.submatrix obs id).map e ⊗ₖ (1 : Matrix j j (RF τ))) := by
      change IsUnit (A₁.submatrix obs₁ id)
      exact ⟨W, hW⟩
    have hscalar := (isUnit_map_anchor_iff e (A.submatrix obs id)).mp
      ((isUnit_tensorIdentity_iff ((A.submatrix obs id).map e)).mp hunit)
    obtain ⟨U, hU⟩ := hscalar
    have hWU : W = pack U := Units.ext (hW.trans (hpack U hU).symm)
    exact ⟨U, hU, fun p => (hvalue U p).symm.trans (hWU ▸ hvals p)⟩
  · rintro ⟨U, hU, hv⟩
    exact ⟨pack U, hpack U hU, fun p => (hvalue U p).trans (hv p)⟩

end Counting.GaussSeries
