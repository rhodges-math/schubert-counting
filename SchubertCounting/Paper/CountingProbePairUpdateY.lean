module

public import SchubertCounting.Paper.CountingProbePairUpdateCoeff
public import SchubertCounting.Paper.CountingBitStep3Update

/-! # The update of the second list (Proposition 8.35, case `𝖸`)

Proposition 8.35 for the exponents of `𝖸` applies Proposition 8.23 directly at `S = S_Y`. Here
this is done for any pencil `B` of size `a` over `K(π)` in `m` variables (in Proposition 8.35,
`B` is `π^d A_α(S_X, ·)` of size `pt`), any tuple `T` (in Proposition 8.35, `T_Y`) satisfying the
conclusions of Proposition 7.48 and Lemma 8.3, and rows `ρ i`, columns `γ j` (in Proposition
8.35, `(r, i)` and `(c, j)`).

* `yArray M ρ γ`: the `p × p` array of blocks of size `q` of `M` in rows `ρ i` and columns `γ j`
  (the partition of `A_α(S_X, S_Y)⁻¹_{r,c}` in the proof of Lemma 8.29).
* `y_core`: if the array at `S` is integral and the table holds its coefficients below `k`,
  then the `p²` coefficient systems of `yStepWith` are consistent, and every family of solutions
  gives the coefficients of `π^{2b}` times the array of `B_ε` at `S` below `k` (by (8.25) for each
  block, applied with `η_r = e_{ρ i}^T`, `η_c = e_{γ j}`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] {m n a p q s H : ℕ}

/-- **The `p × p` array of blocks of size `q`** of a matrix with rows `(x, u)`, in the rows
`ρ i` and columns `γ j`: entry `((i, u), (j, v))` is `M_{(ρ i, u), (γ j, v)}`. -/
def yArray {R : Type*} (M : Matrix (Fin a × Fin q) (Fin a × Fin q) R) (ρ γ : Fin p → Fin a) :
    Matrix (Fin p × Fin q) (Fin p × Fin q) R :=
  Matrix.of fun x y => M (ρ x.1, x.2) (γ y.1, y.2)

/-- Block `(i, j)` of the array is the output for `η_r = e_{ρ i}^T`, `η_c = e_{γ j}` (8.2). -/
theorem tupOut_single_yArray {B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}
    (S : Fin m → Matrix (Fin q) (Fin q) K) (ρ γ : Fin p → Fin a) (i j : Fin p) :
    tupOut B S (Pi.single (ρ i) 1) (Pi.single (γ j) 1) =
      Matrix.of fun u v => yArray (Ring.inverse (tensMat B (optLetter S))) ρ γ (i, u) (j, v) :=
  Matrix.ext fun u v => outMat_single_apply _ _ _ u v

variable {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}

private theorem isIntMat_block {M : Matrix (Fin p × Fin q) (Fin p × Fin q) (Laur K)}
    (hM : IsIntMat M) (i j : Fin p) : IsIntMat (Matrix.of fun u v => M (i, u) (j, v)) :=
  fun u v => hM (i, u) (j, v)

/-- The data of (8.24) and (8.25) at `S` for the block `(i, j)`: the coefficients of the
congruence and the multiplier are those formed from the table. -/
private theorem y_block (hP : OutputPreservation K T s H) (hBit : BitBound K m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval B H)) (ε : Option (Fin m) → Bool)
    (ρ γ : Fin p → Fin a)
    (hint : IsIntMat (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ))
    (b : ℕ) (hb : a ≤ b) (Tb : PTable K (Fin p × Fin ((m + 2) * n)))
    (hT : ∀ t < Tb.coeffs.length, Tb.coeff t =
      laurCoeffMat (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ) t)
    (i j : Fin p) :
    (∃ xs, IsTruncSol Tb.coeffs.length (ySys (probeTuple T e) e ε (yBlock Tb i j))
      (yRhs b e (yBlock Tb i j)) xs) ∧
    ∀ xs, IsTruncSol Tb.coeffs.length (ySys (probeTuple T e) e ε (yBlock Tb i j))
      (yRhs b e (yBlock Tb i j)) xs → ∀ t < Tb.coeffs.length,
      truncConv (yRdo b e (yBlock Tb i j)) xs t = laurCoeffMat (piScale (2 * (b : ℤ))
        (tupOut (bitPencil ε B) (probeTuple T e) (Pi.single (ρ i) 1) (Pi.single (γ j) 1))) t := by
  set S := probeTuple T e
  set k := Tb.coeffs.length
  set f := tupOut B S (Pi.single (ρ i) 1) (Pi.single (γ j) 1) with hf_def
  have hfS : IsIntMat f := by
    rw [hf_def, tupOut_single_yArray]
    exact isIntMat_block hint i j
  have hfT : ∀ t < k, yBlock Tb i j t = laurCoeffMat f t := fun t ht => by
    rw [hf_def, tupOut_single_yArray]
    refine Matrix.ext fun u v => ?_
    simp only [yBlock, Matrix.of_apply, hT t ht]
    rfl
  obtain ⟨hTu, -, hO⟩ := probe_orders (e := e) hP ha has hA
  have hgen : IsIntMat (genOut B H (Pi.single (ρ i) 1) (Pi.single (γ j) 1)) := by
    rw [isIntMat_iff_minOrd, (hO _ _).2.1]
    exact (isIntMat_iff_minOrd _).mp hfS
  obtain ⟨⟨hsys, hsysI⟩, -, hex, hall⟩ := probe_update hP hBit ha has hA ε hgen b hb k
  obtain ⟨-, -, hrhs, hrdo⟩ := probe_system_spec (e := e) hP ha has hA ε hgen b
  have hread : ∀ l, IsIntMat (probeRead e f l) := fun l => by
    rw [hf_def, probeRead_eq hTu]
    exact (probe_products_int (e := e) hP ha has hA hgen).2.2.2 l
  have hblk : IsIntMat (probeBlk f 0 0) := fun x y => hfS _ _
  have hR0 : IsIntMat (Matrix.of fun (x : Fin n × Fin ((m + 2) * n)) c =>
      if x.2 = c then probeBlk f 0 0 x.1 e else 0) := fun x c => by
    simp only [Matrix.of_apply]
    split_ifs
    · exact hblk _ _
    · exact isIntL_zero
  have hD0 : IsIntMat (Matrix.of fun c (x : Fin n × Fin ((m + 2) * n)) =>
      if c = x.2 then probeBlk f 0 0 e x.1 else 0) := fun c x => by
    simp only [Matrix.of_apply]
    split_ifs
    · exact hblk _ _
    · exact isIntL_zero
  refine trunc_update hsysI (by rw [hrhs]; exact isIntMat_piScale_nat b hR0)
    (by rw [hrdo]; exact isIntMat_piScale_nat b hD0) hex hall ?_ ?_ ?_
  · intro t ht
    rw [hsys, laurCoeffMat_rectTensor_bit ε _ hread]
    unfold ySys
    congr 1
    funext l
    unfold bitShift
    split_ifs with hl
    · change probeReadK e (yBlock Tb i j (t - (ε l).toNat)) l = _
      rw [hfT _ (by omega)]
      exact (laurCoeffMat_probeRead e f l _).symm
    · rfl
  · intro t ht
    rw [hrhs, laurCoeffMat_piScale_nat b hR0, yRhs]
    split_ifs with hl
    · refine Matrix.ext fun x c => ?_
      rw [hfT _ (by omega)]
      simp only [Matrix.of_apply, laurCoeffMat, Matrix.map_apply]
      split_ifs
      · rfl
      · rfl
    · rfl
  · intro t ht
    rw [hrdo, laurCoeffMat_piScale_nat b hD0, yRdo]
    split_ifs with hl
    · refine Matrix.ext fun c x => ?_
      rw [hfT _ (by omega)]
      simp only [Matrix.of_apply, laurCoeffMat, Matrix.map_apply]
      split_ifs
      · rfl
      · rfl
    · rfl

/-- **Proposition 8.35 for the exponents of `𝖸`, the computation**, for a pencil `B` of size
`1 ≤ a ≤ s` over `K(π)` in `m` variables with `B(𝖦)` invertible, a tuple `T` satisfying the
conclusions of Proposition 7.48 and Lemma 8.3, `S = S_T` its probe tuple and `b ≥ a`. Suppose
that the array of `B(S)⁻¹` in rows `ρ i`, columns `γ j` is integral and that the table `T_b`
holds its coefficients below `k`, the length of `T_b`. Then the coefficient systems of the
update are consistent, and for every family of solutions the coefficients of (8.37) computed
by `yAnswer` are those of `π^{2b}` times the array of `B_ε(S)⁻¹`, below `k`. -/
theorem y_core (hP : OutputPreservation K T s H) (hBit : BitBound K m H a) (ha : 1 ≤ a)
    (has : a ≤ s) (hA : IsUnit (genEval B H)) (ε : Option (Fin m) → Bool) (ρ γ : Fin p → Fin a)
    (hint : IsIntMat (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ))
    (b : ℕ) (hb : a ≤ b) (Tb : PTable K (Fin p × Fin ((m + 2) * n)))
    (hT : ∀ t < Tb.coeffs.length, Tb.coeff t =
      laurCoeffMat (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ) t) :
    (∃ sol, YSolves (probeTuple T e) e b ε Tb sol) ∧
    ∀ sol, YSolves (probeTuple T e) e b ε Tb sol → ∀ t < Tb.coeffs.length,
      yAnswer b e Tb sol t = laurCoeffMat (piScale (2 * (b : ℤ))
        (yArray (Ring.inverse (tensMat (bitPencil ε B) (optLetter (probeTuple T e)))) ρ γ)) t := by
  have key := y_block hP hBit ha has hA ε ρ γ hint b hb Tb hT
  refine ⟨⟨fun i j => Classical.choose (key i j).1, fun i j => Classical.choose_spec (key i j).1⟩,
    fun sol hsol t ht => Matrix.ext fun x y => ?_⟩
  have h := congrFun (congrFun ((key x.1 y.1).2 (sol x.1 y.1) (hsol x.1 y.1) t ht) x.2) y.2
  rw [tupOut_single_yArray] at h
  simp only [yAnswer, Matrix.of_apply]
  rw [h]
  rfl

end

end Counting.ProbePair
