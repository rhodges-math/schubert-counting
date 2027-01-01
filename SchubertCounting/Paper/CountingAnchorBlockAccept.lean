module

public import SchubertCounting.Paper.CountingAnchorBlockAnswer
public import SchubertCounting.Paper.CountingAnchorBlockVerifierFP
public import SchubertCounting.Paper.CountingOpCoeffTransfer
public import SchubertCounting.Paper.CountingSpecPrime
public import SchubertCounting.Paper.CountingSpecRatConsistency

/-!
# Proof of Theorem 6.16

By Lemma 5.22 and Proposition 5.36, consistency may be tested over `𝔽₂` at the matrix size
`h` of Corollary 6.13: it holds exactly when `P_𝒜` is invertible and (5.37)
`min_a {min_{i,j} ν([(P P_𝒜⁻¹)_{p,a}]_{ij}) + ω_a} = ω_p` holds at every lower position `p`.
By Lemma 6.10, `P_𝒜` is invertible exactly when the pencil `A` is full, and then by (6.11) the
minimum entry valuation of each block `(P P_𝒜⁻¹)_{p,a}` is that of `ρ_p A(qZ)⁻¹ σ_a`, which
Corollary 6.13 returns. At an anchor, (5.37) always holds, since the block rows of `P P_𝒜⁻¹`
indexed by `𝒜` form the identity matrix. So the test accepts exactly when the label is
consistent over `𝔽₂`, hence over `ℚ`, hence consistent.

* `opCoeff_anchorRows`, `coeffMin_anchorRows`: the anchor rows of `P P_𝒜⁻¹`, and (5.37) at
  the anchors.
* `coeffMin_eq_blocks`: the left side of (5.37) from the blocks of `A(qZ)⁻¹`.
* `blockTest_iff`: the test accepts iff the two conditions of Proposition 5.36 hold.
* `blockTestAccepts_iff`: the test accepts iff the label is consistent.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin
  VectorValuation Incidence BruhatIntervals.TypeA GaussSeries AnchorPencil AnchorColumn OpTransfer
  AnchorBasis Finset

noncomputable section

section Rows

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ

/-- **The block rows of `P P_𝒜⁻¹` indexed by `𝒜` form the identity matrix.** -/
theorem opCoeff_anchorRows (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (f : AllowedPos ζ) (x : Fin h × Fin h) (c : AllowedPos ζ × (Fin h × Fin h)) :
    opCoeff u v w K h L (anchorRows ζ L f, x) c =
      (1 : Matrix (AllowedPos ζ × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h))
        (CoeffField u v w K h)) (f, x) c := by
  have h1 := (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h)
    (coeffY u v w K h)).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))).1 hU)
  rw [← h1]
  rfl

/-- **At an anchor, (5.37) holds**: the block of `P P_𝒜⁻¹` at `(a, a)` is the identity, whose
entries have valuations `0` and `∞`, and the other blocks in the row of `a` vanish. -/
theorem coeffMin_anchorRows (hh : 0 < h) (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (f : AllowedPos ζ) :
    coeffMin u v w K h ω L (anchorRows ζ L f) = ↑(toLex (ω (anchorRows ζ L f))) := by
  classical
  have hent (a : AllowedPos ζ) (ij : (Fin h × Fin h) × (Fin h × Fin h)) :
      coeffGauss u v w K h ω L (opCoeff u v w K h L (anchorRows ζ L f, ij.1) (a, ij.2)) =
        if (f, ij.1) = (a, ij.2) then 0 else ⊤ := by
    rw [opCoeff_anchorRows u v w K h L hU, Matrix.one_apply]
    split_ifs
    · exact AddValuation.map_one _
    · exact AddValuation.map_zero _
  have hblk (a : AllowedPos ζ) :
      (univ.inf fun ij : (Fin h × Fin h) × (Fin h × Fin h) =>
        coeffGauss u v w K h ω L (opCoeff u v w K h L (anchorRows ζ L f, ij.1) (a, ij.2))) =
        if a = f then 0 else ⊤ := by
    rw [Finset.inf_congr rfl fun ij _ => hent a ij]
    split_ifs with ha
    · subst ha
      refine le_antisymm ((Finset.inf_le (mem_univ ((⟨0, hh⟩, ⟨0, hh⟩), (⟨0, hh⟩, ⟨0, hh⟩)))).trans
        (by simp)) (Finset.le_inf fun ij _ => ?_)
      split_ifs
      · exact le_rfl
      · exact le_top
    · refine le_antisymm le_top (Finset.le_inf fun ij _ => ?_)
      rw [ite_eq_right_iff.2 fun he => absurd (congrArg Prod.fst he).symm ha]
  unfold coeffMin
  rw [Finset.inf_congr rfl fun a _ => by rw [hblk a]]
  refine le_antisymm ((Finset.inf_le (mem_univ f)).trans (by simp)) (Finset.le_inf fun a _ => ?_)
  split_ifs with ha
  · subst ha
    simp
  · simp

end Rows

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (ω : LowerPos n → Fin (numLower n) → ℚ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "y" => pair (tripleCode u v w) (labelCode j E)
local notation "z₀" => pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω)
local notation "Y" => primeIn u v w j E 0
local notation "L" => Label.ofData j E
local notation "K" => FieldCode.K (FoldedFieldTable.code foldedBinaryTable) y
local notation "H" => blkH y
local notation "Ix" => ((Fin (blockSize u v w) × Fin H) × Fin H)
local notation "Ox" => ((Unit × Fin H) × Fin H)
local notation "Wv" => fun i => toLex (Label.values (Label.ofData j E) ω i)

/-- Reindexing the minimum over the entries of a block. -/
private theorem inf_swap_blocks {Γ : Type*} [LinearOrder Γ] [OrderTop Γ] {m : ℕ}
    (G : (Fin m × Fin m) × (Fin m × Fin m) → Γ) :
    (univ.inf fun bc : ((Unit × Fin m) × Fin m) × ((Unit × Fin m) × Fin m) =>
      G ((bc.1.2, bc.1.1.2), (bc.2.2, bc.2.1.2))) = univ.inf G := by
  refine le_antisymm (Finset.le_inf fun t _ => ?_) (Finset.le_inf fun bc _ =>
    Finset.inf_le (f := G) (mem_univ _))
  obtain ⟨⟨x₁, x₂⟩, y₁, y₂⟩ := t
  exact Finset.inf_le
    (f := fun bc : ((Unit × Fin m) × Fin m) × ((Unit × Fin m) × Fin m) =>
      G ((bc.1.2, bc.1.1.2), (bc.2.2, bc.2.1.2)))
    (mem_univ ((((), x₂), x₁), (((), y₂), y₁)))

include hn hb hu hv hL

omit hn hb hL in
/-- **The left side of (5.37) from the blocks of `A(qZ)⁻¹`.** When `A(qZ)` is full, by (6.11)
the minimum entry valuation of `(P P_𝒜⁻¹)_{p,a}` is that of `ρ_p A(qZ)⁻¹ σ_a`. -/
theorem coeffMin_eq_blocks (Q : (Matrix Ix Ix (CoeffField u v w K H))ˣ)
    (hQ : Q.val = qSquare K H (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) :
    coeffMin u v w K H ω L p = univ.inf fun f : AllowedPos ζ =>
      qBlockMin u v w K Wv (Q⁻¹).val p f + ↑(toLex (ω (anchorRows ζ L f))) := by
  have hz := bruhatLE_rev_mul_iff.2 hu
  have hz' := bruhatLE_rev_mul_iff.2 hv
  unfold coeffMin
  refine Finset.inf_congr rfl fun f _ => congrArg (· + _) ?_
  unfold qBlockMin
  have hterm (bc : Ox × Ox) :
      fractionGaussValue (gaussCosts fun i => toLex ((L).values ω i))
          (qOutput K H (blockRow u v w K p) (blockColumn u v w K f) (Q⁻¹).val bc.1 bc.2) =
        coeffGauss u v w K H ω L (opCoeff u v w K H L (p, (bc.1.2, bc.1.1.2))
          (f, (bc.2.2, bc.2.1.2))) := by
    obtain ⟨⟨⟨⟨⟩, b₁⟩, a₁⟩, ⟨⟨⟨⟩, b₂⟩, a₂⟩⟩ := bc
    rw [anchor_input hz hz' L Q hQ p f (a₁, b₁) (a₂, b₂)]
    rfl
  rw [Finset.inf_congr rfl fun bc _ => hterm bc]
  exact (inf_swap_blocks fun ij =>
    coeffGauss u v w K H ω L (opCoeff u v w K H L (p, ij.1) (f, ij.2))).symm

/-- The test marks `p` as an anchor exactly when `p ∈ 𝒜`. -/
theorem isAnchorNumber_block (p : LowerPos n) :
    IsAnchorNumber y (posIdx n p) ↔ ∃ f, anchorRows ζ L f = p := by
  have hpos : 0 < n := by omega
  have hA : nAl Y = M := nAl_of u v w (tripOf_primeIn u v w) hpos
  constructor
  · rintro ⟨a, ha, he⟩
    change a < nAl Y at ha
    rw [hA] at ha
    let f := allowedNumber ζ ⟨a, ha⟩
    have hf : ancPos Y ((allowedNumber ζ).symm f).val = posIdx n (anchorRows ζ L f) :=
      ancPos_of j E 0 hn hb hu hv hL f
    rw [OrderIso.symm_apply_apply] at hf
    refine ⟨f, (posIdx n).injective (Fin.ext ?_)⟩
    rw [← hf]
    exact he
  · rintro ⟨f, rfl⟩
    refine ⟨((allowedNumber ζ).symm f).val, ?_, ancPos_of j E 0 hn hb hu hv hL f⟩
    change _ < nAl Y
    rw [hA]
    exact ((allowedNumber ζ).symm f).isLt

omit hb hu hv hL in
/-- The anchor numbers `a < M` are the numbers of the anchors. -/
private theorem forall_anchorNumber (P : ℕ → Prop) :
    (∀ a < nAl (primeOf y), P a) ↔ ∀ f : AllowedPos ζ, P ((allowedNumber ζ).symm f).val := by
  have hA : nAl (primeOf y) = M :=
    nAl_of u v w (tripOf_primeIn u v w (p := 0) (j := j) (E := E)) (by omega)
  rw [hA]
  refine ⟨fun h f => h _ ((allowedNumber ζ).symm f).isLt, fun h a ha => ?_⟩
  have := h (allowedNumber ζ ⟨a, ha⟩)
  rwa [OrderIso.symm_apply_apply] at this

omit hb hu hv hL in
/-- Some anchor number `a < M` is the number of an anchor. -/
private theorem exists_anchorNumber (P : ℕ → Prop) :
    (∃ a < nAl (primeOf y), P a) ↔ ∃ f : AllowedPos ζ, P ((allowedNumber ζ).symm f).val := by
  have hA : nAl (primeOf y) = M :=
    nAl_of u v w (tripOf_primeIn u v w (p := 0) (j := j) (E := E)) (by omega)
  rw [hA]
  refine ⟨fun ⟨a, ha, h⟩ => ⟨allowedNumber ζ ⟨a, ha⟩, ?_⟩, fun ⟨f, h⟩ =>
    ⟨_, ((allowedNumber ζ).symm f).isLt, h⟩⟩
  rwa [OrderIso.symm_apply_apply]

/-- **The test accepts** exactly when `P_𝒜` is invertible and (5.37) holds at every lower
position `p`, at the matrix size `h` of Corollary 6.13 and over the field `𝔽` of the binary
table. -/
theorem blockTest_iff : BlockTestAccepts z₀ ↔
    IsUnit (opAnchor α α′ ζ L (coeffQ u v w K H) (coeffX u v w K H) (coeffY u v w K H)) ∧
      ∀ p : LowerPos n, coeffMin u v w K H ω L p = ↑(toLex (ω p)) := by
  have hpos : 0 < n := by omega
  have hz := bruhatLE_rev_mul_iff.2 hu
  have hz' := bruhatLE_rev_mul_iff.2 hv
  have hN : nOf (primeOf y) = n :=
    nOf_of u v w (tripOf_primeIn u v w (p := 0) (j := j) (E := E)) hpos
  have hH : 0 < H := blkH_pos y
  have hP : IsUnit (qSquare K H (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K H) (coeffX u v w K H) (coeffY u v w K H)) :=
    (anchor_pencil hz hz' L).2.1
  have hfull : (blkAnswers z₀)[0]?.getD false = true ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K H) (coeffX u v w K H) (coeffY u v w K H)) :=
    (blkAnswers_full u v w hn hb hu hv j E hL ω).trans hP
  have hlt : numLower (nOf (primeOf (pairFst z₀))) = numLower n := by rw [pairFst_input, hN]
  unfold BlockTestAccepts
  rw [hfull, hlt, pairFst_input]
  refine and_congr_right fun hU => ?_
  have hQ := hP.2 hU
  have hpos_iff (p : LowerPos n) :
      ((∀ a < nAl (primeOf y), BlkAtLeast z₀ a (posIdx n p)) ∧
        ∃ a < nAl (primeOf y), BlkAttained z₀ a (posIdx n p)) ↔
      coeffMin u v w K H ω L p = ↑(toLex (ω p)) := by
    rw [forall_anchorNumber u v w hn j E, exists_anchorNumber u v w hn j E,
      coeffMin_eq_blocks u v w hu hv j E ω hQ.unit hQ.unit_spec p, inf_eq_coe_iff]
    exact and_congr (forall_congr' fun f =>
        (blkAnswer_iff u v w hn hb hu hv j E hL ω hQ.unit hQ.unit_spec p f).1)
      (exists_congr fun f => (blkAnswer_iff u v w hn hb hu hv j E hL ω hQ.unit hQ.unit_spec p f).2)
  constructor
  · intro hall p
    by_cases hp : ∃ f, anchorRows ζ L f = p
    · obtain ⟨f, rfl⟩ := hp
      exact coeffMin_anchorRows u v w K H hH ω L hU f
    · refine (hpos_iff p).1 ?_
      exact hall _ (posIdx n p).isLt
        (fun ha => hp ((isAnchorNumber_block u v w hn hb hu hv j E hL p).1 ha))
  · intro hall q hq _
    have hq' : (posIdx n ((posIdx n).symm ⟨q, hq⟩)).val = q := by
      rw [OrderIso.apply_symm_apply]
    rw [← hq']
    exact (hpos_iff _).2 (hall _)

/-- **The test of Theorem 6.16 decides consistency**: on the input of a label `L` of a balanced
triple with `u ≤ w` and `v ≤ w` and of a strictly Monge basis `ω` of `ℚ^N`, it accepts exactly
when `L` is consistent for `ω`. -/
theorem blockTestAccepts_iff (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    BlockTestAccepts z₀ ↔ IsConsistent α α′ ζ ω L := by
  have hz := bruhatLE_rev_mul_iff.2 hu
  have hz' := bruhatLE_rev_mul_iff.2 hv
  have hH : 0 < H := blkH_pos y
  rw [blockTest_iff u v w hn hb hu hv j E hL ω]
  refine (transfer_blocks u v w _ hH hb hz hz' ω hω hm L hL).symm.trans ?_
  refine (Spec.prime_label u v w hb hz hz' ω hω hm L hL _ ℚ).trans ?_
  exact Spec.isConsistentOver_rat_iff_isConsistent u v w ω hω L hL

end

end Counting.AnchorBlock
