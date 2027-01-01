module

public import SchubertCounting.Paper.CountingFPMagnusSearch

/-!
# The first nonzero Magnus monomial

At each letter of the monomial, take the least transition whose new row detects a nonzero
coefficient at the remaining degree. The final row gives the leading coefficient.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The first index whose transition leaves a nonzero test at the remaining degree. -/
def magNextS (W g : ℕ) (x : List Bool) (n k : ℕ) (r : List Bool) : ℕ :=
  firstIdx (fun j => magHasS W g x n k (magActS W g x n j true r) = true) g

/-- Extend the row by the first index with a nonzero test. -/
def magDescStep (W g : ℕ) (x : List Bool) (n k : ℕ) (r : List Bool) : List Bool :=
  magActS W g x n (magNextS W g x n k r) true r

/-- The row reached by descending through the first nonzero monomial. -/
def magDescS (W g : ℕ) (x : List Bool) (n m : ℕ) (r : List Bool) : List Bool :=
  loopN (fun i => magDescStep W g x n (m - i - 1)) m (fitTo (n * W) r)

private theorem loopN_first {A : Type} (f : ℕ → A → A) (k : ℕ) (s : A) :
    loopN f (k + 1) s = loopN (fun i => f (i + 1)) k (f 0 s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (k + 1) (loopN f (k + 1) s) = f (k + 1) (loopN (fun i => f (i + 1)) k (f 0 s))
    rw [ih]

private theorem magDescS_succ (W g : ℕ) (x : List Bool) (n k : ℕ) (r : List Bool)
    (hr : r.length = n * W) :
    magDescS W g x n (k + 1) r = magDescS W g x n k (magDescStep W g x n k r) := by
  unfold magDescS
  have hlen : (magDescStep W g x n k r).length = n * W := length_magActS _ _ _ _ _ _ _
  rw [fitTo_of_length hr, loopN_first, fitTo_of_length hlen]
  have he : ∀ i, k + 1 - (i + 1) - 1 = k - i - 1 := fun i => by omega
  rw [show k + 1 - 0 - 1 = k by omega]
  simp only [he]

private theorem magNext_code {g D k : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (p : List (Fin g)) (hk : p.length + (k + 1) ≤ x.length + 1)
    (h : (nextSet x (magRow x p) k).Nonempty) :
    magNextS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1) k
      (vecStr (magWidth (x.length + 1)) (padVec (magRow x p)) (x.length + 1)) =
      ((nextSet x (magRow x p) k).min' h : ℕ) := by
  let n := x.length + 1
  let W := magWidth n
  let r := vecStr W (padVec (magRow x p)) n
  let j := (nextSet x (magRow x p) k).min' h
  have ht (i : Fin g) :
      magHasS W g (wordCode g D x) n k (magActS W g (wordCode g D x) n i true r) = true ↔
        i ∈ nextSet x (magRow x p) k := by
    rw [magActS_vecStr x hx, ite_eq_left rfl, mulVec_transpose, ← magRow_snoc,
      magHasS_code x hx (p ++ [i]) (by simp; omega)]
    simp [nextSet, magRow_snoc]
  unfold magNextS
  refine firstIdx_eq_of j.isLt.le (fun i hi htest => ?_) fun _ => ?_
  · let v : Fin g := ⟨i, hi.trans j.isLt⟩
    have he := Finset.min'_le _ v ((ht v).1 htest)
    exact (not_le.2 hi) he
  · exact (ht j).2 (Finset.min'_mem _ h)

/-- The coded descent reaches the row of the lexicographically first nonzero monomial. -/
theorem magDescS_code {g D k : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (p : List (Fin g)) (hk : p.length + k ≤ x.length + 1) (h : degTest x (magRow x p) k = true) :
    magDescS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1) k
      (vecStr (magWidth (x.length + 1)) (padVec (magRow x p)) (x.length + 1)) =
      vecStr (magWidth (x.length + 1))
        (padVec (magRow x (p ++ magnusDescend x (magRow x p) k))) (x.length + 1) := by
  induction k generalizing p with
  | zero =>
    rw [magDescS, loopN_zero, magnusDescend, List.append_nil]
    exact fitTo_of_length (length_flatMap_range_const _ _ _ fun _ => length_word _ _)
  | succ k ih =>
    obtain ⟨u, hu, hne⟩ := degTest_iff.1 h
    obtain ⟨i, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hu
    have hv : v.length = k := by simpa using hu
    have hne' : (nextSet x (magRow x p) k).Nonempty := by
      refine ⟨i, ?_⟩
      simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact degTest_iff.2 ⟨v, hv, by rwa [dot_wordCol_cons] at hne⟩
    let j := (nextSet x (magRow x p) k).min' hne'
    have hj : degTest x (magRow x (p ++ [j])) k = true := by
      have hjm : j ∈ nextSet x (magRow x p) k := Finset.min'_mem _ hne'
      rw [magRow_snoc]
      exact (Finset.mem_filter.1 hjm).2
    have hlen : (vecStr (magWidth (x.length + 1)) (padVec (magRow x p)) (x.length + 1)).length =
        (x.length + 1) * magWidth (x.length + 1) :=
      length_flatMap_range_const _ _ _ fun _ => length_word _ _
    rw [magDescS_succ _ _ _ _ _ _ hlen, magDescStep, magNext_code x hx p hk hne',
      magActS_vecStr x hx, ite_eq_left rfl, mulVec_transpose, ← magRow_snoc,
      ih (p ++ [j]) (by simp; omega) hj, magnusDescend, dite_eq_left hne']
    simp [j, List.append_assoc, magRow_snoc]

section Polytime

variable {W G N M : List Bool → ℕ} {X R : List Bool → List Bool}

private theorem magNextS_unary (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hM : UnaryFn M) (hX : X ∈ FP) (hR : R ∈ FP) :
    UnaryFn fun q => magNextS (W q) (G q) (X q) (N q) (M q) (R q) := by
  have hW' := hW.comp pairFst_mem_FP
  have hN' := hN.comp pairFst_mem_FP
  have hG' := hG.comp pairFst_mem_FP
  have hX' := mem_FP_comp pairFst_mem_FP hX
  refine UnaryFn.firstIdx_of_iff hG (magHasS_FP hW' hG' hN' hX' (hM.comp pairFst_mem_FP)
    (magActS_FP hW' hG' hN' hX' UnaryFn.idx true (mem_FP_comp pairFst_mem_FP hR))) ?_
  intro q i _
  simp

private theorem magDescStep_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hM : UnaryFn M) (hX : X ∈ FP) (hR : R ∈ FP) :
    (fun q => magDescStep (W q) (G q) (X q) (N q) (M q) (R q)) ∈ FP :=
  magActS_FP hW hG hN hX (magNextS_unary hW hG hN hM hX hR) true hR

/-- The descent through the first nonzero Magnus monomial is polynomial-time. -/
theorem magDescS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hM : UnaryFn M) (hX : X ∈ FP) (hR : R ∈ FP) :
    (fun q => magDescS (W q) (G q) (X q) (N q) (M q) (R q)) ∈ FP :=
  loopN_mem_FP (step := fun q i => magDescStep (W q) (G q) (X q) (N q) (M q - i - 1))
    (magDescStep_FP (hW.comp ctx₂_mem_FP) (hG.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP)
      (((hM.comp ctx₂_mem_FP).sub UnaryFn.idx).sub (UnaryFn.const 1))
      (mem_FP_comp ctx₂_mem_FP hX) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (fitTo_mem_FP (hN.mul hW) hR) hM (hN.mul hW)
    (fun _ _ _ _ => length_magActS _ _ _ _ _ _ _) (fun _ => length_fitTo _ _)

end Polytime

end CanonFP
end Counting
