module

public import SchubertCounting.Paper.CountingFPOrderSystem
public import SchubertCounting.Paper.CountingCompletionEntrySys

/-!
# Coefficients of the leveled system at zero costs

A state at level s has potential equal to its word value plus s. Every nonzero transition
changes the potential by the letter's value. Conjugating by the diagonal powers of π places
the square at zero costs. Input d has potential m + d and the output has potential zero.
Consequently the zero-cost output is the coefficient of π at the requested level.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k : Type} [Field k] {r n : ℕ}

private theorem regrade_monomial (a : Fin r → ℤ) (g : FreeGroup (Fin r)) :
    regrade a (MNSeries.of (CostGroup.ofFreeGroup a g) : SeriesField k (Fin r) a) =
      piPow (rho a g) *
          MNSeries.C (MNSeries.of (CostGroup.ofFreeGroup 0 g) : SeriesField k (Fin r) 0) := by
  apply laur_ext
  intro d
  rw [coeffL_piPow_mul, coeffL_C]
  ext w
  rw [coeffL, regrade_apply, coeff_coeff_regradeFun, MNSeries.of_apply, MNSeries.coeff_single]
  by_cases hw : w = CostGroup.ofFreeGroup 0 g
  · subst w
    have hg : CostGroup.toFreeGroup (CostGroup.ofFreeGroup (0 : Fin r → ℤ) g) = g := rfl
    have ho : ofZero a (CostGroup.ofFreeGroup 0 g) = CostGroup.ofFreeGroup a g := by rw [ofZero, hg]
    rw [hg, ho, ite_eq_left rfl]
    by_cases hd : d = rho a g
    · subst d
      simp [MNSeries.of_apply]
    · have hd' : rho a g ≠ Multiplicative.toAdd (Multiplicative.ofAdd d) := fun e => hd e.symm
      rw [ite_eq_right hd', ite_eq_right (sub_ne_zero.mpr hd), MNSeries.coeff_zero]
  · have h' : ofZero a w ≠ CostGroup.ofFreeGroup a g := by
      intro h
      exact hw ((CostGroup.ofFreeGroup (0 : Fin r → ℤ)).apply_symm_apply w ▸
        congrArg (CostGroup.ofFreeGroup (0 : Fin r → ℤ)) ((CostGroup.ofFreeGroup a).injective h))
    have hz : (MNSeries.of (CostGroup.ofFreeGroup 0 g) : SeriesField k (Fin r) 0).coeff w = 0 := by
      rw [MNSeries.of_apply, MNSeries.coeff_single, ite_eq_right hw]
    by_cases ht : d - rho a g = 0 <;> simp [h', hz, ht]

private theorem regrade_coeff_letter (a : Fin r → ℤ) (c : k) (l : Fin r × Bool) :
    regrade a (algebraMap k (SeriesField k (Fin r) a) c * MNSeries.of ((costProj a).letter l)) =
      piPow (rho a (FreeGroup.mk [l])) *
        MNSeries.C (algebraMap k (SeriesField k (Fin r) 0) c *
            MNSeries.of ((costProj 0).letter l)) := by
  rw [map_mul, regrade_algebraMap,
    show (MNSeries.of ((costProj a).letter l) : SeriesField k (Fin r) a) =
      MNSeries.of (CostGroup.ofFreeGroup a (FreeGroup.mk [l])) from rfl,
    regrade_monomial, ← mul_assoc, ← piPow_comm, mul_assoc, ← map_mul]
  rfl

private theorem graded_conj {R : Type} [DivisionRing R] (i j : ℤ) (x : Laur R) :
    piPow (-i) * x * piPow j = piPow (j - i) * x := by
  rw [mul_assoc, ← piPow_comm j x, ← mul_assoc, piPow_mul, show -i + j = j - i by omega]

/-- Diagonal unit with the given integer exponents. -/
private noncomputable def gradeDiag {R : Type} [DivisionRing R] {I : Type} [DecidableEq I]
    (wt : I → ℤ) : Matrix I I (Laur R) := diagonal fun i => piPow (wt i)

private theorem gradeDiag_inv {R : Type} [DivisionRing R] {I : Type} [DecidableEq I] [Fintype I]
    (wt : I → ℤ) : (gradeDiag wt : Matrix I I (Laur R)) * gradeDiag (-wt) = 1 := by
  rw [gradeDiag, gradeDiag, diag_piPow_mul]
  simp [Pi.neg_apply, piPow_zero]

private theorem gradeDiag_isUnit {R : Type} [DivisionRing R] {I : Type} [DecidableEq I] [Fintype I]
    (wt : I → ℤ) : IsUnit (gradeDiag (R := R) wt) :=
  ⟨⟨_, gradeDiag (-wt), gradeDiag_inv wt, by simpa using gradeDiag_inv (R := R) (-wt)⟩, rfl⟩

private def layerPot (a : Fin r → ℤ) (p : Fin n → List (Fin r × Bool)) {L : ℕ}
    (x : Fin n × Fin (L + 1)) : ℤ := wordPot a p x.1 + x.2.val

section Layers

variable (a : Fin r → ℤ) (p : Fin n → List (Fin r × Bool)) (α β : Fin n → k)
  (M : (Fin r × Bool) → Matrix (Fin n) (Fin n) k) (m : ℤ) (L : ℕ)

local notation "S" => layerSys a p α β M m L
local notation "P" => layerPot a p (L := L)
local notation "R₀" => SeriesField k (Fin r) 0
local notation "C₀" => (MNSeries.C : R₀ →+* Laur R₀)

private theorem layer_regrade_square :
    ((S).square a).map (regrade a) =
      gradeDiag (-P) * ((S).square 0).map C₀ * gradeDiag P := by
  refine Matrix.ext fun x y => ?_
  rw [gradeDiag, gradeDiag, mul_diagonal, diagonal_mul, Pi.neg_apply, graded_conj]
  change regrade a (affSeries a ((S).Q₀ x y) (fun l => (S).Qℓ l x y)) =
    piPow (P y - P x) * C₀ (affSeries 0 ((S).Q₀ x y) (fun l => (S).Qℓ l x y))
  have hCA (u v : R₀) : C₀ (u + v) = C₀ u + C₀ v := (C₀).map_add' u v
  have hCS (f : Fin r × Bool → R₀) : C₀ (∑ l, f l) = ∑ l, C₀ (f l) :=
    map_sum (C₀).toAddMonoidHom f _
  unfold affSeries
  rw [map_add (regrade a), map_sum (regrade a), hCA, hCS, mul_add, Finset.mul_sum]
  congr 1
  · rw [regrade_algebraMap]
    change MNSeries.C (algebraMap k R₀ ((1 : Matrix _ _ k) x y)) =
      piPow (P y - P x) * MNSeries.C (algebraMap k R₀ ((1 : Matrix _ _ k) x y))
    by_cases he : x = y
    · subst y
      rw [sub_self, piPow_zero, one_mul]
    · simp [he]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [regrade_coeff_letter]
    change piPow (rho a (FreeGroup.mk [l])) * MNSeries.C
        (algebraMap k R₀ (-(levTrans a p M L l x y)) * MNSeries.of ((costProj 0).letter l)) =
      piPow (P y - P x) * MNSeries.C
        (algebraMap k R₀ (-(levTrans a p M L l x y)) * MNSeries.of ((costProj 0).letter l))
    by_cases h : loss a (wordPot a p) x.1 l y.1 = (y.2.val : ℤ) - x.2.val
    · have h' : rho a (FreeGroup.mk [l]) = P y - P x := by
        unfold loss at h
        unfold layerPot
        omega
      rw [h']
    · simp [levTrans, h]

private theorem layer_regrade_in : ((S).inMat a).map (regrade a) = ((S).inMat 0).map C₀ := by
  refine Matrix.ext fun _ _ => ?_
  simp only [LinSystem.inMat, Matrix.map_apply, regrade_algebraMap]

private theorem layer_regrade_out : ((S).outMat a).map (regrade a) = ((S).outMat 0).map C₀ := by
  refine Matrix.ext fun _ _ => ?_
  simp only [LinSystem.outMat, Matrix.map_apply, regrade_algebraMap]

private theorem layer_in_grade :
    gradeDiag P * ((S).inMat 0).map C₀ =
      ((S).inMat 0).map C₀ * gradeDiag (fun d : Fin (L + 1) => m + d.val) := by
  refine Matrix.ext fun x d => ?_
  rw [gradeDiag, gradeDiag, diagonal_mul, mul_diagonal]
  change piPow (P x) * C₀ (algebraMap k R₀ ((S).B x d)) =
    C₀ (algebraMap k R₀ ((S).B x d)) * piPow (m + d.val)
  by_cases h : (d.val : ℤ) = x.2.val + (wordPot a p x.1 - m)
  · have e : P x = m + d.val := by unfold layerPot; omega
    rw [e, piPow_comm]
  · simp [layerSys, h]

private theorem layer_out_grade :
    ((S).outMat 0).map C₀ * gradeDiag (-P) = ((S).outMat 0).map C₀ := by
  refine Matrix.ext fun v x => ?_
  rw [gradeDiag, mul_diagonal, Pi.neg_apply]
  change C₀ (algebraMap k R₀ ((S).C v x)) * piPow (-P x) =
    C₀ (algebraMap k R₀ ((S).C v x))
  by_cases h : (x.2.val : ℤ) = -wordPot a p x.1
  · have e : P x = 0 := by unfold layerPot; omega
    rw [e, neg_zero, piPow_zero, mul_one]
  · simp [layerSys, h]

private theorem layer_zero_square_isUnit (h : IsUnit ((S).square a)) : IsUnit ((S).square 0) := by
  have e : ((S).square 0).map C₀ = gradeDiag P * ((S).square a).map (regrade a) *
      gradeDiag (-P) := by
    conv_rhs => rw [layer_regrade_square (a := a) p α β M m L]
    calc
      _ = (gradeDiag P * gradeDiag (-P)) * ((S).square 0).map C₀ *
          (gradeDiag P * gradeDiag (-P)) := by rw [gradeDiag_inv, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [← SkewFields.isUnit_map_iff (E' := Laur R₀) C₀ ((S).square 0), e]
  obtain ⟨⟨Q, Qi, h₁, h₂⟩, hQ⟩ := h
  change Q = (S).square a at hQ
  have hU : IsUnit (((S).square a).map (regrade a)) := by
    refine ⟨⟨Q.map (regrade a), Qi.map (regrade a), ?_, ?_⟩,
      congrArg (fun X => X.map (regrade a)) hQ⟩
    · rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ((gradeDiag_isUnit P).mul hU).mul (gradeDiag_isUnit (-P))

/-- At zero costs a leveled system has an invertible square. The output lift differs from its
weighted output by the central power of π indicated by the input level. -/
theorem layerSys_zero_grade {Qi : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1))
    (SeriesField k (Fin r) a)}
    (h₁ : (S).square a * Qi = 1) (h₂ : Qi * (S).square a = 1) :
    ∃ Qi0 : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1)) R₀,
      (S).square 0 * Qi0 = 1 ∧ Qi0 * (S).square 0 = 1 ∧
      ∀ d : Fin (L + 1),
        regrade a (((S).outMat a * Qi * (S).inMat a) () d) =
          MNSeries.C (((S).outMat 0 * Qi0 * (S).inMat 0) () d) * piPow (m + d.val) := by
  obtain ⟨⟨Q0, Qi0, h01, h02⟩, hQ0⟩ := layer_zero_square_isUnit a p α β M m L ⟨⟨_, Qi, h₁, h₂⟩, rfl⟩
  change Q0 = (S).square 0 at hQ0
  subst Q0
  let Q := ((S).square a).map (regrade a)
  let T := gradeDiag (-P) * Qi0.map C₀ * gradeDiag P
  have h0map : ((S).square 0).map C₀ * Qi0.map C₀ = 1 := by
    rw [← Matrix.map_mul, h01, Matrix.map_one _ (map_zero _) (map_one _)]
  have hT : Q * T = 1 := by
    dsimp only [Q, T]
    rw [layer_regrade_square (a := a) p α β M m L]
    calc
      _ = gradeDiag (-P) * ((S).square 0).map C₀ *
          (gradeDiag P * gradeDiag (-P)) * Qi0.map C₀ * gradeDiag P := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [gradeDiag_inv, Matrix.mul_one, Matrix.mul_assoc (gradeDiag (-P)), h0map,
          Matrix.mul_one]
        simpa using gradeDiag_inv (R := R₀) (-P)
  have hQi : Qi.map (regrade a) * Q = 1 := by
    dsimp only [Q]
    rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  have he : Qi.map (regrade a) = T := by
    rw [← Matrix.mul_one (Qi.map (regrade a)), ← hT, ← Matrix.mul_assoc, hQi, Matrix.one_mul]
  refine ⟨Qi0, h01, h02, fun d => ?_⟩
  have eOut :
      (((S).outMat a * Qi * (S).inMat a).map (regrade a)) =
        (((S).outMat 0 * Qi0 * (S).inMat 0).map C₀) *
            gradeDiag (fun d : Fin (L + 1) => m + d.val) := by
    rw [Matrix.map_mul, Matrix.map_mul, layer_regrade_in, layer_regrade_out, he]
    dsimp only [T]
    let Co : Matrix Unit (Fin n × Fin (L + 1)) (Laur R₀) := ((S).outMat 0).map C₀
    let Ci : Matrix (Fin n × Fin (L + 1)) (Fin (L + 1)) (Laur R₀) := ((S).inMat 0).map C₀
    let Zi : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1)) (Laur R₀) := Qi0.map C₀
    let Ap : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1)) (Laur R₀) := gradeDiag P
    let Am : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1)) (Laur R₀) := gradeDiag (-P)
    let Ad : Matrix (Fin (L + 1)) (Fin (L + 1)) (Laur R₀) :=
      gradeDiag (fun d : Fin (L + 1) => m + d.val)
    have hOut : Co * Am = Co := layer_out_grade (a := a) p α β M m L
    have hIn : Ap * Ci = Ci * Ad := layer_in_grade (a := a) p α β M m L
    change Co * (Am * Zi * Ap) * Ci = _ * Ad
    calc
      Co * (Am * Zi * Ap) * Ci = (Co * Am) * Zi * (Ap * Ci) := by
        simp only [Matrix.mul_assoc]
      _ = (Co * Zi * Ci) * Ad := by rw [hOut, hIn, ← Matrix.mul_assoc]
      _ = _ := by
        dsimp only [Co, Zi, Ci]
        rw [← Matrix.map_mul (f := C₀), ← Matrix.map_mul (f := C₀)]
  have ed := congrArg (fun A : Matrix Unit (Fin (L + 1)) (Laur R₀) => A () d) eOut
  rw [Matrix.map_apply, gradeDiag, mul_diagonal, Matrix.map_apply] at ed
  exact ed

end Layers

/-- Selecting one homogeneous value before regrading preserves the coefficient at that value. -/
theorem coeffL_regrade_valPart (a : Fin r → ℤ) (f : SeriesField k (Fin r) a) (j : ℤ) :
    coeffL (regrade a (valPart a j f)) j = coeffL (regrade a f) j := by
  ext w
  simp only [coeffL, regrade_apply, coeff_coeff_regradeFun, coeff_valPart]
  have e : cval a (ofZero a w) = rho a (CostGroup.toFreeGroup w) := rfl
  rw [e, show Multiplicative.toAdd (Multiplicative.ofAdd j) = j from rfl]
  split_ifs <;> rfl

namespace SkewFP

/-- At zero costs the coded layer system computes the Laurent coefficient of the regraded
series. Its inputs retain the same consecutive offsets from the least primary value. -/
theorem layerSysFin_zero_out [DecidableEq k] {L : ℕ} (a : Fin r → ℤ)
    (X : CanonData (Fin r × Bool) k) (f : SeriesField k (Fin r) a) (hf : IsCanonOf a X f)
    {j : Fin X.dim} (hj : firstTerm X.rep.term = some j) :
    let m := wordPot a X.words j
    let S := layerSysFin a X m L
    ∃ Qi, (S).square 0 * Qi = 1 ∧ Qi * (S).square 0 = 1 ∧
      ∀ d, ((S).outMat 0 * Qi * (S).inMat 0) 0 d = coeffL (regrade a f) (m + d.val) := by
  obtain ⟨-, ⟨Q, h₁, h₂, hout⟩, -⟩ :=
    layers a X.words X.rep.start X.rep.term X.rep.trans f hf hj L
  obtain ⟨Qi, hi₁, hi₂, he⟩ :=
    layerSys_zero_grade a X.words X.rep.start X.rep.term X.rep.trans (wordPot a X.words j) L h₁ h₂
  dsimp only
  refine ⟨Qi.submatrix finProdFinEquiv.symm finProdFinEquiv.symm, ?_, ?_, fun d => ?_⟩
  · rw [layerSysFin, FPNormRank.square_reixSys, submatrix_mul_equiv, hi₁, submatrix_one_equiv]
  · rw [layerSysFin, FPNormRank.square_reixSys, submatrix_mul_equiv, hi₂, submatrix_one_equiv]
  · rw [layerSysFin, FPNormRank.outMat_reixSys, FPNormRank.inMat_reixSys, submatrix_mul_equiv,
      submatrix_mul_equiv]
    have hd := he d
    rw [hout d] at hd
    have h := congrArg (fun u => coeffL u (wordPot a X.words j + d.val)) hd
    rw [coeffL_regrade_valPart, coeffL_mul_piPow, sub_self, coeffL_C, ite_eq_left rfl] at h
    exact h.symm

end SkewFP

end Counting
