module

public import SchubertCounting.Paper.CountingLinearizeVec
public import SchubertCounting.Paper.CountingLinearizeChart
public import SchubertCounting.Paper.CountingLinearizeNumber

/-! # The pencil of `Lin(Σ)` over `Mat_h(K(𝐗, 𝐘)(q))`

Take `𝔄 = Mat_h(F)`, `F = K(𝐗, 𝐘)(q)`, and the ordered factorizations of `L_F^#` and `L_G^#`
given by the charts (Construction 2.26, (2.25), (5.33)): the factor `i` of `L_F^#` is
`Id + xᵢ 𝐗ᵢ E_{cᵢ pᵢ}` and the factor `j` of `L_G^#` is `Id + yⱼ 𝐘ⱼᵀ E_{cⱼ pⱼ}`. Construction 6.4
gives `Lin(Σ)` and its affine linear pencil `A` over `K`, of size `t`. Listing the unknowns and
the equations as `0, …, t - 1`, the evaluation `A(qZ)` is `qSquare` of `A`.

* `linUpds`, `linSize`, `linUnk`, `linEqn`: the updates, the size `t` and the numbering of the
  unknowns and equations.
* `linCoeffs`: **the pencil `A`**.
* `linSize_le`: `t ≤ M + n ℓ(w)`.
* `flatU`, `flatE`: the coordinates of values of the unknowns and of the equations.
* `qSquare_linCoeffs_mulVec`: `A(qZ)` is the matrix of the left-hand sides of (6.5).
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence IncMap OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn Linearize
open scoped Kronecker

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)

/-- The updates of `Lin(Σ)` for the ordered factorizations of `L_F^#` and `L_G^#`. -/
def linUpds : List (Upd n g r) := upds (chartFac α ζ) (chartFac α′ ζ)

/-- **The size `t` of `Lin(Σ)`**: the `N` original unknowns and one for each update. -/
abbrev linSize : ℕ := numLower n + (linUpds u v w).length

/-- The unknowns of `Lin(Σ)`, listed as `0, …, t - 1` (`unkFin`). -/
def linUnk : Fin (linSize u v w) ≃ Unk (linUpds u v w) :=
  (unkFin _).symm

/-- The equations of `Lin(Σ)`, listed as `0, …, t - 1` (`eqnFin`). -/
def linEqn : Fin (linSize u v w) ≃ Eqn ζ (linUpds u v w) :=
  (eqnFin ζ _).symm

/-- **The affine linear pencil `A` of `Lin(Σ)`** over `K`, in the variables `Zᵢ` (`inl i`) and
`Z_{m_F+j}` (`inr j`), with rows the equations and columns the unknowns. -/
def linCoeffs (K : Type) [Field K] (L : Label n d) (l : Option (Fin g ⊕ Fin r)) :
    Matrix (Fin (linSize u v w)) (Fin (linSize u v w)) K :=
  (coeffs K (anchorRows ζ L) (linUpds u v w) l).submatrix (linEqn u v w) (linUnk u v w)

/-- **The size bound of Lemma 6.10**: `t ≤ N + (n - 1) ℓ(w) = M + n ℓ(w)`. -/
theorem linSize_le (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) :
    linSize u v w ≤ M + n * d := by
  have hN := card_allowedPos_add_numParams u v w hbal hz hz'
  have hU := length_upds_le (chartFac α ζ) (chartFac α′ ζ)
  change numLower n + (linUpds u v w).length ≤ _
  change (linUpds u v w).length ≤ (n - 1) * d at hU
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have h00 : numLower n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun p => absurd p.row.2 (by omega)⟩
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.mul_zero] at hU
    omega
  · have h1 : (n - 1) * d = n * d - d := Nat.sub_one_mul n d
    have h2 : d ≤ n * d := Nat.le_mul_of_pos_left d hpos
    generalize (n - 1) * d = k1 at *
    generalize n * d = k2 at *
    omega

variable (K : Type) [Field K] (h : ℕ)

local notation "TF" => TensorGenField K (Fin g) (Fin r) h h
local notation "F" => CoeffField u v w K h
local notation "𝔄" => Matrix (Fin h) (Fin h) F
local notation "Ixl" => ((Fin (linSize u v w) × Fin h) × Fin h)

/-- The parameters `xᵢ 𝐗ᵢ` of the factors of `L_F^#`. -/
def linX : Fin g → 𝔄 := fun i => leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) i

/-- The parameters `yⱼ 𝐘ⱼᵀ` of the factors of `L_G^#`. -/
def linY : Fin r → 𝔄 := fun j => rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j

/-- The ordered factorization of `L_F^#`. -/
theorem facProd_linX :
    facProd (chartFac α ζ) (linX u v w K h) = opLeft α ζ (coeffQ u v w K h) (coeffX u v w K h) :=
  facProd_chartFac α ζ _

/-- The ordered factorization of `L_G^#`. -/
theorem facProd_linY :
    facProd (chartFac α′ ζ) (linY u v w K h) =
      opRight α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) :=
  facProd_chartFac α′ ζ _

/-- The coordinates `vec` of values of the unknowns, in the order of `A(qZ)`. -/
def flatU (V : Unk (linUpds u v w) → 𝔄) : Ixl → F :=
  fun x => vecC (V (linUnk u v w x.1.1)) (x.1.2, x.2)

/-- The coordinates `vec` of values of the equations, in the order of `A(qZ)`. -/
def flatE (E : Eqn ζ (linUpds u v w) → 𝔄) : Ixl → F :=
  fun x => vecC (E (linEqn u v w x.1.1)) (x.1.2, x.2)

/-- The values of the unknowns with given coordinates. -/
def unflatU (x : Ixl → F) : Unk (linUpds u v w) → 𝔄 :=
  fun e => Matrix.of fun b a => x (((linUnk u v w).symm e, a), b)

variable {u v w K h}

/-- `unflatU` inverts `flatU`. -/
theorem flatU_unflatU (x : Ixl → F) : flatU u v w K h (unflatU u v w K h x) = x := by
  funext ⟨⟨i, a⟩, b⟩
  simp [flatU, unflatU, vecC]

/-- The coordinates of the unknowns determine their values. -/
theorem flatU_injective : Function.Injective (flatU u v w K h) := by
  intro V V' hV
  funext e
  ext b a
  have := congrFun hV (((linUnk u v w).symm e, a), b)
  simpa [flatU, vecC] using this

/-- The coordinates of the equations determine their values. -/
theorem flatE_injective : Function.Injective (flatE u v w K h) := by
  intro E E' hE
  funext e
  ext b a
  have := congrFun hE (((linEqn u v w).symm e, a), b)
  simpa [flatE, vecC] using this

/-- A scalar block acts by the scalar. -/
private theorem blockConst_mulVec (c : K) (x : Fin h × Fin h → F) :
    blockConst K h c *ᵥ x = constantFraction (ι := Fin d) (algebraMap K TF c) • x := by
  rw [blockConst, RingHom.comp_apply, scalar_apply]
  funext e
  rw [mulVec_diagonal]
  rfl

/-- A scalar block times a block acts by the scalar. -/
private theorem blockConst_mul_mulVec (c : K) (B : Matrix (Fin h × Fin h) (Fin h × Fin h) F)
    (x : Fin h × Fin h → F) :
    (blockConst K h c * B) *ᵥ x =
      constantFraction (ι := Fin d) (algebraMap K TF c) • (B *ᵥ x) := by
  rw [← mulVec_mulVec, blockConst_mulVec]

/-- The letter `qₗ Zₗ` represents the endomorphism `Zₗ` of (6.7). -/
theorem qLetter_mulVec_vecC (l : Fin g ⊕ Fin r) (s : 𝔄) :
    qLetter K h (blkVar u v w) l *ᵥ vecC s =
      vecC (endZ F (linX u v w K h) (linY u v w K h) l s) := by
  rcases l with i | j
  · exact xOp_mulVec_vecC u v w K h i s
  · exact yOp_mulVec_vecC u v w K h j s

/-- A block of `A(qZ)` represents the corresponding entry of `A(Z)` at the endomorphisms
(6.7). -/
theorem qPencil_mulVec_vecC (C : Option (Fin g ⊕ Fin r) → K) (s : 𝔄) :
    (blockConst K h (C none) +
        ∑ l, blockConst K h (C (some l)) * qLetter K h (blkVar u v w) l) *ᵥ vecC s =
      vecC (constantFraction (ι := Fin d) (algebraMap K TF (C none)) • s +
        ∑ l, constantFraction (ι := Fin d) (algebraMap K TF (C (some l))) •
          endZ F (linX u v w K h) (linY u v w K h) l s) := by
  rw [add_mulVec, sum_mulVec, vecC_add, vecC_sum]
  congr 1
  · rw [blockConst_mulVec]
    rfl
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [blockConst_mul_mulVec, qLetter_mulVec_vecC]
    rfl

local notation "Lbl" => Label n d

/-- **`A(qZ)` represents `Lin(Σ)`** (Lemma 6.6 with (6.8)): in the coordinates `vec`, `A(qZ)`
maps values `V` of the unknowns to the left-hand sides of the forms (6.5) at `V`. -/
theorem qSquare_linCoeffs_mulVec (L : Lbl) (V : Unk (linUpds u v w) → 𝔄) :
    qSquare K h (blkVar u v w) (linCoeffs u v w K L) *ᵥ flatU u v w K h V =
      flatE u v w K h
        (lhs (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) V) := by
  funext ⟨⟨i, a⟩, b⟩
  have hk : ∀ l e u', constantFraction (ι := Fin d)
      (algebraMap K TF (coeffs K (anchorRows ζ L) (linUpds u v w) l e u')) =
        coeffs F (anchorRows ζ L) (linUpds u v w) l e u' := fun l e u' =>
    congrFun (congrFun (coeffs_map ((constantFraction (ι := Fin d)).comp (algebraMap K TF))
      (anchorRows ζ L) (linUpds u v w) l) e) u'
  have hL : (qSquare K h (blkVar u v w) (linCoeffs u v w K L) *ᵥ flatU u v w K h V) ((i, a), b) =
      ∑ j, (qPencil K h (blkVar u v w) (linCoeffs u v w K L) i j *ᵥ
        vecC (V (linUnk u v w j))) (a, b) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    rfl
  have hR : flatE u v w K h
      (lhs (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) V) ((i, a), b) =
      ∑ j, vecC (coeffs F (anchorRows ζ L) (linUpds u v w) none (linEqn u v w i)
          (linUnk u v w j) • V (linUnk u v w j) +
        ∑ l, coeffs F (anchorRows ζ L) (linUpds u v w) (some l) (linEqn u v w i)
          (linUnk u v w j) • endZ F (linX u v w K h) (linY u v w K h) l (V (linUnk u v w j)))
        (a, b) := by
    change vecC (lhsLin F (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) V
      (linEqn u v w i)) (a, b) = _
    rw [lhsLin_eq_eval]
    simp only [evalOverRing_end_apply]
    rw [vecC_sum, Finset.sum_apply]
    exact ((linUnk u v w).sum_comp (fun u' => vecC
      (coeffs F (anchorRows ζ L) (linUpds u v w) none (linEqn u v w i) u' • V u' +
        ∑ l, coeffs F (anchorRows ζ L) (linUpds u v w) (some l) (linEqn u v w i) u' •
          endZ F (linX u v w K h) (linY u v w K h) l (V u')) (a, b))).symm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrFun (qPencil_mulVec_vecC (fun l => linCoeffs u v w K L l i j)
    (V (linUnk u v w j))) (a, b)).trans ?_
  simp only [linCoeffs, submatrix_apply, hk]

end

end Counting.AnchorBlock
