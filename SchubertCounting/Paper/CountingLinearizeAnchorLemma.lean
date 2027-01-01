module

public import SchubertCounting.Paper.CountingLinearizeAnchor
public import SchubertCounting.Paper.CountingOpCoeffAnchors

/-! # Lemma 6.10 and (6.11) for the pencil of `Lin(Σ)`

For `𝔄 = Mat_h(K(𝐗, 𝐘)(q))` and the ordered factorizations of `L_F^#`, `L_G^#`, the matrix
`P_𝒜` represents `Inc^𝔄_𝒜` in the basis of matrix units (Definition 2.15), and `A(qZ)` represents
`Lin(Σ)` (`qSquare_linCoeffs_mulVec`). Lemma 6.6 then gives Lemma 6.10 and (6.11).

* `isUnit_opAnchor_iff_bijective`: `P_𝒜` is invertible exactly when `Inc^𝔄_𝒜` is an isomorphism.
* `isUnit_linSquare_iff_existsUnique`: `A(qZ)` is invertible exactly when `Lin(Σ)` has a unique
  solution for every `T`.
* `isUnit_linSquare_iff`: `A(qZ)` is invertible exactly when `P_𝒜` is.
* `lin_anchor_input`: **(6.11)**.
* `lin_anchor_pencil`: **Lemma 6.10**.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence IncMap OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn Linearize

noncomputable section

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {K : Type} [Field K] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "F" => CoeffField u v w K h
local notation "𝔄" => Matrix (Fin h) (Fin h) F
local notation "Ixl" => ((Fin (linSize u v w) × Fin h) × Fin h)
local notation "Lbl" => Label n d
local notation "ΛF" => facProd (chartFac α ζ) (linX u v w K h)
local notation "ΛG" => facProd (chartFac α′ ζ) (linY u v w K h)

/-- `P_𝒜` represents `Inc^𝔄_𝒜` in the basis of matrix units. -/
theorem opAnchor_mulVec_vecBlocks (L : Lbl) (s : AllowedPos ζ → 𝔄) :
    opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) *ᵥ vecBlocks s =
      vecBlocks (incAOn F 𝔄 ζ ΛF ΛG (anchorRows ζ L) s) := by
  have e1 := opAnchor_eq_incRows (K := F) α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h)
    (coeffY u v w K h)
  have e2 := incRows_mulVec (matUnits F h)
    (LF := opLeft α ζ (coeffQ u v w K h) (coeffX u v w K h))
    (LG := opRight α α′ ζ (coeffQ u v w K h) (coeffY u v w K h)) (anchorRows ζ L) s
  rw [coordB_matUnits, coordB_matUnits] at e2
  rw [facProd_linX, facProd_linY]
  exact (congrArg (· *ᵥ vecBlocks s) e1).trans e2

/-- `P` represents `Inc^𝔄` in the basis of matrix units. -/
theorem opIncidence_mulVec_vecBlocks (s : AllowedPos ζ → 𝔄) :
    opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) *ᵥ
        vecBlocks s = vecBlocks (incA F 𝔄 ζ ΛF ΛG s) := by
  have e1 := opIncidence_eq_incMatrix (K := F) α α′ ζ (coeffQ u v w K h) (coeffX u v w K h)
    (coeffY u v w K h)
  have e2 := incMatrix_mulVec (matUnits F h) (z := ζ)
    (LF := opLeft α ζ (coeffQ u v w K h) (coeffX u v w K h))
    (LG := opRight α α′ ζ (coeffQ u v w K h) (coeffY u v w K h)) s
  rw [coordB_matUnits, coordB_matUnits] at e2
  rw [facProd_linX, facProd_linY]
  exact (congrArg (· *ᵥ vecBlocks s) e1).trans e2

/-- Over `K(𝐗, 𝐘)(q)`, a square matrix with injective `mulVec` is invertible. -/
private theorem isUnit_of_mulVec_injective {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) (hA : Function.Injective A.mulVec) : IsUnit A := by
  refine (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hx (hA (hx0.trans (Matrix.mulVec_zero A).symm))

private theorem vecBlocks_injective {ι : Type*} :
    Function.Injective (vecBlocks : (ι → 𝔄) → ι × (Fin h × Fin h) → F) := by
  intro s t hst
  rw [← coordB_matUnits, ← coordB_matUnits] at hst
  exact (coordB (matUnits F h) ι).injective hst

private theorem vecBlocks_surjective {ι : Type*} :
    Function.Surjective (vecBlocks : (ι → 𝔄) → ι × (Fin h × Fin h) → F) := by
  intro x
  refine ⟨(coordB (matUnits F h) ι).symm x, ?_⟩
  rw [← coordB_matUnits, LinearEquiv.apply_symm_apply]

/-- **`P_𝒜` is invertible exactly when `Inc^𝔄_𝒜` is an isomorphism** (Definition 2.15). -/
theorem isUnit_opAnchor_iff_bijective (L : Lbl) :
    IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) ↔
      Function.Bijective (incAOn F 𝔄 ζ ΛF ΛG (anchorRows ζ L)) := by
  constructor
  · intro hA'
    have hA : Function.Injective (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h)
        (coeffY u v w K h)).mulVec := Matrix.mulVec_injective_of_isUnit hA'
    have hI : Function.Injective (incAOn F 𝔄 ζ ΛF ΛG (anchorRows ζ L)) := fun s t hst =>
      vecBlocks_injective (hA (by rw [opAnchor_mulVec_vecBlocks, opAnchor_mulVec_vecBlocks, hst]))
    exact ⟨hI, LinearMap.injective_iff_surjective.1 hI⟩
  · intro hB
    refine isUnit_of_mulVec_injective _ fun x y hxy => ?_
    obtain ⟨s, rfl⟩ := vecBlocks_surjective (h := h) x
    obtain ⟨t, rfl⟩ := vecBlocks_surjective (h := h) y
    rw [opAnchor_mulVec_vecBlocks, opAnchor_mulVec_vecBlocks] at hxy
    rw [hB.1 (vecBlocks_injective hxy)]

private theorem rhs_zero {mF mG : ℕ} (U : List (Upd n mF mG)) :
    rhs U (0 : AllowedPos ζ → 𝔄) = 0 := by
  funext e
  rcases e with (f | k) | p <;> rfl

/-- **`A(qZ)` is invertible exactly when `Lin(Σ)` has a unique solution for every `T`.** -/
theorem isUnit_linSquare_iff_existsUnique (L : Lbl) :
    IsUnit (qSquare K h (blkVar u v w) (linCoeffs u v w K L)) ↔
      ∀ T : AllowedPos ζ → 𝔄, ∃! V,
        IsSol (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) T V := by
  have hQ := qSquare_linCoeffs_mulVec (u := u) (v := v) (w := w) (K := K) (h := h) L
  constructor
  · intro hU T
    have hs : Function.Surjective (qSquare K h (blkVar u v w) (linCoeffs u v w K L)).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.2 hU
    have hi : Function.Injective (qSquare K h (blkVar u v w) (linCoeffs u v w K L)).mulVec :=
      Matrix.mulVec_injective_of_isUnit hU
    obtain ⟨x, hx⟩ := hs (flatE u v w K h (rhs (linUpds u v w) T))
    have hsol : IsSol (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) T
        (unflatU u v w K h x) := flatE_injective (by rw [← hQ, flatU_unflatU, hx])
    refine ⟨_, hsol, fun V hV => flatU_injective (hi ?_)⟩
    rw [hQ, hQ]
    exact congrArg _ (hV.trans hsol.symm)
  · intro hu
    refine isUnit_of_mulVec_injective _ fun x y hxy => ?_
    have h1 : lhs (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w)
        (unflatU u v w K h x) = lhs (linX u v w K h) (linY u v w K h) (anchorRows ζ L)
          (linUpds u v w) (unflatU u v w K h y) :=
      flatE_injective (by rw [← hQ, ← hQ, flatU_unflatU, flatU_unflatU, hxy])
    have h0 : IsSol (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) 0
        (unflatU u v w K h x - unflatU u v w K h y) := by
      rw [IsSol, rhs_zero]
      change lhsLin F (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w)
        (unflatU u v w K h x - unflatU u v w K h y) = 0
      rw [map_sub]
      exact sub_eq_zero.2 h1
    have h00 : IsSol (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) 0 0 := by
      rw [IsSol, rhs_zero]
      exact map_zero (lhsLin F (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w))
    obtain ⟨V, -, hVu⟩ := hu 0
    have he := (hVu _ h0).trans (hVu _ h00).symm
    rw [← flatU_unflatU x, ← flatU_unflatU y, sub_eq_zero.1 he]

/-- **Lemma 6.10, invertibility.** `A(qZ)` is invertible exactly when `P_𝒜` is invertible. -/
theorem isUnit_linSquare_iff (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    IsUnit (qSquare K h (blkVar u v w) (linCoeffs u v w K L)) ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) := by
  rw [isUnit_linSquare_iff_existsUnique, isUnit_opAnchor_iff_bijective,
    bijective_iff_existsUnique (chartFac_lt hz) (chartFac_lt hz')]
  exact Iff.rfl

end

end Counting.AnchorBlock
