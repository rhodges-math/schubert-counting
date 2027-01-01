module

public import SchubertCounting.Paper.CountingBlockChartFiber
public import SchubertCounting.Paper.CountingBlockParameters
public import SchubertCounting.Paper.CountingBlockShearProduct

/-! # The chart fiber of a block sum -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {m n : ℕ} {K : Type*} [Field K]

/-- The diagonal target block on the low row and column indices. -/
def lowChartTarget (T : Matrix (Fin (m + n)) (Fin (m + n)) K) : Matrix (Fin n) (Fin n) K :=
  T.submatrix (Fin.castLE (Nat.le_add_left n m)) (Fin.castLE (Nat.le_add_left n m))

/-- The diagonal target block on the high row and column indices. -/
def highChartTarget (T : Matrix (Fin (m + n)) (Fin (m + n)) K) : Matrix (Fin m) (Fin m) K :=
  T.submatrix (fun i => i.addNat n) (fun j => j.addNat n)

private theorem lowHighBlockMatrix_target_blocks (A C : Matrix (Fin n) (Fin n) K)
    (B D : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin (m + n)) (Fin (m + n)) K) :
    lowChartTarget (lowHighBlockMatrix A B * T * lowHighBlockMatrix C D) =
      A * lowChartTarget T * C ∧
    highChartTarget (lowHighBlockMatrix A B * T * lowHighBlockMatrix C D) =
      B * highChartTarget T * D := by
  let e := lowHighBlockEquiv m n
  let T' := T.submatrix e e
  have h₁ : (lowHighBlockMatrix A B).submatrix e e = fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp [e]
  have h₂ : (lowHighBlockMatrix C D).submatrix e e = fromBlocks C 0 0 D := by
    ext (i | i) (j | j) <;> simp [e]
  have hL : T'.toBlocks₁₁ = lowChartTarget T := by
    ext i j
    simp only [T', toBlocks₁₁, of_apply, submatrix_apply, e, lowHighBlockEquiv_low, lowChartTarget]
  have hH : T'.toBlocks₂₂ = highChartTarget T := by
    ext i j
    simp only [T', toBlocks₂₂, of_apply, submatrix_apply, e, lowHighBlockEquiv_high,
      highChartTarget]
  have h : (lowHighBlockMatrix A B * T * lowHighBlockMatrix C D).submatrix e e =
      fromBlocks A 0 0 B * T' * fromBlocks C 0 0 D := by
    rw [← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, h₁, h₂]
  have hT' := fromBlocks_toBlocks T'
  rw [← hT', fromBlocks_multiply, fromBlocks_multiply, hL, hH] at h
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h
  constructor
  · ext i j
    have h' := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) K =>
      M (Sum.inl i) (Sum.inl j)) h
    simpa only [submatrix_apply, e, lowHighBlockEquiv_low, fromBlocks_apply₁₁, lowChartTarget]
      using h'
  · ext i j
    have h' := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) K =>
      M (Sum.inr i) (Sum.inr j)) h
    simpa only [submatrix_apply, e, lowHighBlockEquiv_high, fromBlocks_apply₂₂, highChartTarget]
      using h'

private theorem shearXInv_eq_lowHighBlockMatrix
    {a z : Equiv.Perm (Fin (m + n))}
    {aL zL : Equiv.Perm (Fin n)} {aH zH : Equiv.Perm (Fin m)}
    {x xL xH : ℕ → K}
    (h : shearX a z x = lowHighBlockMatrix (shearX aL zL xL) (shearX aH zH xH)) :
    shearXInv a z x = lowHighBlockMatrix (shearXInv aL zL xL) (shearXInv aH zH xH) := by
  let Xi := shearXInv a z x
  let B := lowHighBlockMatrix (shearXInv aL zL xL) (shearXInv aH zH xH)
  have hB : shearX a z x * B = 1 := by
    rw [h, ← lowHighBlockMatrix_mul, shearX_mul_shearXInv, shearX_mul_shearXInv,
      lowHighBlockMatrix_one]
  calc
    Xi = Xi * (shearX a z x * B) := by rw [hB, mul_one]
    _ = B := by rw [← mul_assoc, show Xi * shearX a z x = 1 from
      shearXInv_mul_shearX _ _ _, one_mul]

private theorem chartSolution_oppBlockSum_of_shears
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (T : Matrix (Fin (m + n)) (Fin (m + n)) K)
    (hT : ∀ i j, i < j → T i j = 0) (hD : ∀ i, T i i ≠ 0) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let a' : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm v V
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let aL' : Equiv.Perm (Fin n) := Fin.revPerm * V
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let aH' : Equiv.Perm (Fin m) := Fin.revPerm * v
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    ∀ (_hz : (permutationCoxeterSystem (m + n)).BruhatLE z a)
      (_hz' : (permutationCoxeterSystem (m + n)).BruhatLE z a')
      (_hzL : (permutationCoxeterSystem n).BruhatLE zL aL)
      (_hzL' : (permutationCoxeterSystem n).BruhatLE zL aL')
      (_hzH : (permutationCoxeterSystem m).BruhatLE zH aH)
      (_hzH' : (permutationCoxeterSystem m).BruhatLE zH aH')
      (q : Fin (numParams a a' z) → K)
      (qL : Fin (numParams aL aL' zL) → K) (qH : Fin (numParams aH aH' zH) → K),
    (shearX a z (xPart (paramCount a z) q) =
      lowHighBlockMatrix (shearX aL zL (xPart (paramCount aL zL) qL))
        (shearX aH zH (xPart (paramCount aH zH) qH))) →
    (shearX a' z (yPart (paramCount a z) q) =
      lowHighBlockMatrix (shearX aL' zL (yPart (paramCount aL zL) qL))
        (shearX aH' zH (yPart (paramCount aH zH) qH))) →
    ((∀ i, q i ≠ 0) ↔ (∀ i, qL i ≠ 0) ∧ (∀ i, qH i ≠ 0)) →
    (ChartSolution a a' z T q ↔
      ChartSolution aL aL' zL (lowChartTarget T) qL ∧
      ChartSolution aH aH' zH (highChartTarget T) qH) := by
  intro a a' z aL aL' zL aH aH' zH hz hz' hzL hzL' hzH hzH' q qL qH hX hY hq
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let xL := xPart (paramCount aL zL) qL
  let yL := yPart (paramCount aL zL) qL
  let xH := xPart (paramCount aH zH) qH
  let yH := yPart (paramCount aH zH) qH
  let S := shearXInv a z x * T * shearX a' z y
  have hBlocks : lowChartTarget S = shearXInv aL zL xL * lowChartTarget T * shearX aL' zL yL ∧
      highChartTarget S = shearXInv aH zH xH * highChartTarget T * shearX aH' zH yH := by
    dsimp only [S]
    rw [shearXInv_eq_lowHighBlockMatrix hX, hY]
    exact lowHighBlockMatrix_target_blocks _ _ _ _ _
  have hTL : ∀ i j : Fin n, i < j → lowChartTarget T i j = 0 :=
    fun i j hij => hT _ _ hij
  have hTH : ∀ i j : Fin m, i < j → highChartTarget T i j = 0 :=
    fun i j hij => hT _ _ (Nat.add_lt_add_right hij n)
  have hDL : ∀ i, lowChartTarget T i i ≠ 0 := fun _ => hD _
  have hDH : ∀ i, highChartTarget T i i ≠ 0 := fun _ => hD _
  have hL := chartSolution_iff_inverseShear_upper hzL hzL' hTL hDL qL
  have hH := chartSolution_iff_inverseShear_upper hzH hzH' hTH hDH qH
  have hG := chartSolution_oppBlockSum_iff_upper u v w U V W T hT hD hz hz' q
  change ChartSolution a a' z T q ↔ (∀ i, q i ≠ 0) ∧
    (∀ i j : Fin m, j < i → highChartTarget S (zH i) (zH j) = 0) ∧
    (∀ i j : Fin n, j < i → lowChartTarget S (zL i) (zL j) = 0) at hG
  change ChartSolution aL aL' zL (lowChartTarget T) qL ↔ (∀ i, qL i ≠ 0) ∧
    ∀ i j, j < i →
      (shearXInv aL zL xL * lowChartTarget T * shearX aL' zL yL) (zL i) (zL j) = 0 at hL
  change ChartSolution aH aH' zH (highChartTarget T) qH ↔ (∀ i, qH i ≠ 0) ∧
    ∀ i j, j < i →
      (shearXInv aH zH xH * highChartTarget T * shearX aH' zH yH) (zH i) (zH j) = 0 at hH
  change ChartSolution a a' z T q ↔
    ChartSolution aL aL' zL (lowChartTarget T) qL ∧ ChartSolution aH aH' zH (highChartTarget T) qH
  rw [hG, hL, hH, hBlocks.1, hBlocks.2, hq]
  exact ⟨fun ⟨⟨hL₁, hH₁⟩, hH₂, hL₂⟩ => ⟨⟨hL₁, hL₂⟩, hH₁, hH₂⟩,
    fun ⟨⟨hL₁, hL₂⟩, hH₁, hH₂⟩ => ⟨⟨hL₁, hH₁⟩, hH₂, hL₂⟩⟩

/-- The chart equations on an opposite block sum are exactly the two component
chart systems on the split parameter tuple and target blocks. -/
theorem chartSolution_oppBlockSum_iff_prod
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (T : Matrix (Fin (m + n)) (Fin (m + n)) K)
    (hT : ∀ i j, i < j → T i j = 0) (hD : ∀ i, T i i ≠ 0) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let a' : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm v V
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let aL' : Equiv.Perm (Fin n) := Fin.revPerm * V
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let aH' : Equiv.Perm (Fin m) := Fin.revPerm * v
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    let hx := paramCount_opposite_blockSum u w U W
    let hy := paramCount_opposite_blockSum v w V W
    ∀ (_hz : (permutationCoxeterSystem (m + n)).BruhatLE z a)
      (_hz' : (permutationCoxeterSystem (m + n)).BruhatLE z a')
      (_hzL : (permutationCoxeterSystem n).BruhatLE zL aL)
      (_hzL' : (permutationCoxeterSystem n).BruhatLE zL aL')
      (_hzH : (permutationCoxeterSystem m).BruhatLE zH aH)
      (_hzH' : (permutationCoxeterSystem m).BruhatLE zH aH')
      (q : Fin (numParams a a' z) → K),
    ChartSolution a a' z T q ↔
      ChartSolution aL aL' zL (lowChartTarget T) (lowBlockParameters hx hy q) ∧
      ChartSolution aH aH' zH (highChartTarget T) (highBlockParameters hx hy q) := by
  intro a a' z aL aL' zL aH aH' zH hx hy hz hz' hzL hzL' hzH hzH' q
  let qL := lowBlockParameters hx hy q
  let qH := highBlockParameters hx hy q
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let xL := xPart (paramCount aL zL) qL
  let yL := yPart (paramCount aL zL) qL
  let xH := xPart (paramCount aH zH) qH
  let yH := yPart (paramCount aH zH) qH
  have hX : shearX a z x = lowHighBlockMatrix (shearX aL zL xL) (shearX aH zH xH) := by
    have h := shearX_opposite_blockSum_product u w U W x hz hzL hzH
    change shearX a z x = lowHighBlockMatrix (shearX aL zL x)
      (shearX aH zH (fun j => x (j + paramCount aL zL))) at h
    refine h.trans (congrArg₂ lowHighBlockMatrix ?_ ?_)
    · exact shearX_congr aL zL fun i hi => xPart_lowBlockParameters hx hy q i hi
    · exact shearX_congr aH zH fun i hi => xPart_highBlockParameters hx hy q i hi
  have hY : shearX a' z y = lowHighBlockMatrix (shearX aL' zL yL) (shearX aH' zH yH) := by
    have h := shearX_opposite_blockSum_product v w V W y hz' hzL' hzH'
    change shearX a' z y = lowHighBlockMatrix (shearX aL' zL y)
      (shearX aH' zH (fun j => y (j + paramCount aL' zL))) at h
    refine h.trans (congrArg₂ lowHighBlockMatrix ?_ ?_)
    · exact shearX_congr aL' zL fun i hi => yPart_lowBlockParameters hx hy q i hi
    · exact shearX_congr aH' zH fun i hi => yPart_highBlockParameters hx hy q i hi
  exact chartSolution_oppBlockSum_of_shears u v w U V W T hT hD hz hz' hzL hzL' hzH hzH' q
    qL qH hX hY (blockParameters_ne_zero_iff hx hy q)

/-- The solution set itself is the product, using the ordered chart coordinates. -/
def chartSolutionOppBlockSumEquivProd
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (T : Matrix (Fin (m + n)) (Fin (m + n)) K)
    (hT : ∀ i j, i < j → T i j = 0) (hD : ∀ i, T i i ≠ 0) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let a' : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm v V
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let aL' : Equiv.Perm (Fin n) := Fin.revPerm * V
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let aH' : Equiv.Perm (Fin m) := Fin.revPerm * v
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    (permutationCoxeterSystem (m + n)).BruhatLE z a →
    (permutationCoxeterSystem (m + n)).BruhatLE z a' →
    (permutationCoxeterSystem n).BruhatLE zL aL →
    (permutationCoxeterSystem n).BruhatLE zL aL' →
    (permutationCoxeterSystem m).BruhatLE zH aH →
    (permutationCoxeterSystem m).BruhatLE zH aH' →
    { q // ChartSolution a a' z T q } ≃
      { q // ChartSolution aL aL' zL (lowChartTarget T) q } ×
        { q // ChartSolution aH aH' zH (highChartTarget T) q } := by
  intro a a' z aL aL' zL aH aH' zH hz hz' hzL hzL' hzH hzH'
  let hx := paramCount_opposite_blockSum u w U W
  let hy := paramCount_opposite_blockSum v w V W
  let E : (Fin (numParams a a' z) → K) ≃
      (Fin (numParams aL aL' zL) → K) × (Fin (numParams aH aH' zH) → K) :=
    blockParametersEquiv hx hy
  exact (E.subtypeEquiv (p := ChartSolution a a' z T)
    (q := fun q => ChartSolution aL aL' zL (lowChartTarget T) q.1 ∧
      ChartSolution aH aH' zH (highChartTarget T) q.2)
    (fun q => chartSolution_oppBlockSum_iff_prod u v w U V W T hT hD hz hz' hzL hzL'
      hzH hzH' q)).trans
    Equiv.subtypeProdEquivProd

end Counting
