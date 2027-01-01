module

public import SchubertCounting.Paper.CountingFullDifferentialTriangularTensor
public import SchubertCounting.Paper.CountingTriangleLatticePivots
public import SchubertCounting.Paper.CountingFullDifferentialPivotCost

/-! # Unitriangular accumulation along forward and backward pivot paths -/

@[expose] public section

namespace Counting

open FullDifferential
open scoped TensorProduct

variable {R ι V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The sum of the tensor pairs in two equally ordered lists. -/
noncomputable def pairedLogTensor (p q : List V) : V ⊗[R] V :=
  (List.zipWith (fun u v => u ⊗ₜ[R] v) p q).sum

private theorem PivotExchange.extendLogTensor {a b : ι → V} {ξ η : V}
    (e : PivotExchange a b ξ η) {p : List V} {T : V ⊗[R] V}
    (hA : ∀ i, a i ∈ chartIntegralSpan p) (hT : LogTriangularTensor p T) :
    LogTriangularTensor (p ++ [ξ]) (T + ξ ⊗ₜ[R] η) ∧
      ∀ i, b i ∈ chartIntegralSpan (p ++ [ξ]) := by
  have he : ξ + (a e.left - a e.right) = η := by
    calc
      _ = a e.left + ξ - a e.right := by abel
      _ = _ := by rw [e.right_xi.symm.trans e.right_eta]; abel
  have hU : a e.left - a e.right ∈ chartIntegralSpan p :=
    (chartIntegralSpan p).sub_mem (hA _) (hA _)
  have ht := LogTriangularTensor.snoc (v := ξ) hT hU
  have hTensor : T + ξ ⊗ₜ[R] ξ + ξ ⊗ₜ[R] (a e.left - a e.right) = T + ξ ⊗ₜ[R] η := by
    rw [add_assoc, ← TensorProduct.tmul_add, he]
  refine ⟨hTensor ▸ ht, ?_⟩
  exact (e.forward_mem (fun i => chartIntegralSpan_append_le p [ξ] (hA i))
    (.inl (mem_chartIntegralSpan_snoc p ξ))).1

/-- When read forwards, the second increment differs from the first by an integral
combination of the pivots already reached. -/
theorem PivotTrace.extendLogTensor_forward {a b : ι → V} {x y : List V}
    (trace : PivotTrace a b x y) {p : List V} {T : V ⊗[R] V}
    (hA : ∀ i, a i ∈ chartIntegralSpan p) (hT : LogTriangularTensor p T) :
    LogTriangularTensor (p ++ x) (T + pairedLogTensor x y) ∧
      ∀ i, b i ∈ chartIntegralSpan (p ++ x) := by
  induction trace generalizing p T with
  | nil => simpa [pairedLogTensor] using And.intro hT hA
  | cons e _ ih =>
      obtain ⟨ht, hmid⟩ := e.extendLogTensor hA hT
      simpa [pairedLogTensor, List.append_assoc, add_assoc] using ih hmid ht

/-- Reading a path backwards uses the opposite sign on the second increment. -/
theorem PivotTrace.extendLogTensor_backward {a b : ι → V} {x y : List V}
    (trace : PivotTrace a b x y) {p : List V} {T : V ⊗[R] V}
    (hB : ∀ i, b i ∈ chartIntegralSpan p) (hT : LogTriangularTensor p T) :
    LogTriangularTensor (p ++ x.reverse) (T - pairedLogTensor x y) ∧
      ∀ i, a i ∈ chartIntegralSpan (p ++ x.reverse) := by
  induction trace generalizing p T with
  | nil => simpa [pairedLogTensor] using And.intro hT hB
  | @cons a b c ξ η x y e trace ih =>
      obtain ⟨ht, hmid⟩ := ih hB hT
      obtain ⟨ht', ha⟩ := e.reverse.extendLogTensor hmid ht
      have he : (T - pairedLogTensor x y) + ξ ⊗ₜ[R] (-η) =
          T - pairedLogTensor (ξ :: x) (η :: y) := by
        simp only [pairedLogTensor, List.zipWith_cons_cons, List.sum_cons, TensorProduct.tmul_neg]
        abel
      simpa only [List.reverse_cons, ← List.append_assoc, he] using And.intro ht' ha

/-- Appending a diagonal whose partner is shifted by earlier values keeps the
coefficient matrix unitriangular. -/
theorem FullDifferential.LogTriangularTensor.extendDiagonal {p : List V} {T : V ⊗[R] V}
    (hT : LogTriangularTensor p T) {δ s : List V} (hLen : δ.length = s.length)
    (hShift : ∀ v ∈ s, v ∈ chartIntegralSpan p) :
    LogTriangularTensor (p ++ δ) (T + pairedLogTensor δ (List.zipWith (· + ·) δ s)) := by
  induction δ generalizing s p T with
  | nil => simpa [pairedLogTensor] using hT
  | cons d δ ih =>
      cases s with
      | nil => simp at hLen
      | cons v s =>
        have hV := hShift v (List.mem_cons_self ..)
        have ht := LogTriangularTensor.snoc (v := d) hT hV
        have hTail (u : V) (hu : u ∈ s) : u ∈ chartIntegralSpan (p ++ [d]) :=
          chartIntegralSpan_append_le p [d] (hShift u (List.mem_cons_of_mem _ hu))
        have h := ih ht (by simpa using hLen) hTail
        simpa [pairedLogTensor, List.append_assoc, TensorProduct.tmul_add, add_assoc] using h


/-- In the order middle flag, diagonal, backward first flag, and third flag,
the triangle's logarithmic cost matrix is integral unitriangular. -/
theorem triangle_logTriangularTensor {n : ℕ} {x y z x' y' z' : List V}
    {δ endF endG startFH opp : Fin n → V}
    (G : PivotTrace (fun _ => 0) endG y y') (F : PivotTrace startFH endF x x')
    (H : PivotTrace startFH opp z z') (hδ : endF = δ + endG) :
    LogTriangularTensor (R := R) (y ++ List.ofFn δ ++ x.reverse ++ z)
      (pairedLogTensor y y' + logPivotPairing δ endF - pairedLogTensor x x' +
        pairedLogTensor z z') := by
  obtain ⟨ht, hg⟩ := G.extendLogTensor_forward (R := R)
    (fun _ => (chartIntegralSpan []).zero_mem) LogTriangularTensor.nil
  simp only [List.nil_append, zero_add] at ht hg
  have hgs (v : V) (hv : v ∈ List.ofFn endG) : v ∈ chartIntegralSpan y := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hg i
  have htδ := ht.extendDiagonal (δ := List.ofFn δ) (s := List.ofFn endG)
    (by simp) hgs
  have hList (a b : Fin n → V) : List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn (a + b) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have hTensor : pairedLogTensor (R := R) (List.ofFn δ) (List.ofFn endF) =
      logPivotPairing δ endF := by
    have he : List.zipWith (fun u v => u ⊗ₜ[R] v) (List.ofFn δ) (List.ofFn endF) =
        List.ofFn (fun i => δ i ⊗ₜ[R] endF i) := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp
    rw [pairedLogTensor, he, List.sum_ofFn, logPivotPairing]
  rw [hList, ← hδ, hTensor] at htδ
  have hEnd (i : Fin n) : endF i ∈ chartIntegralSpan (y ++ List.ofFn δ) := by
    rw [hδ, Pi.add_apply]
    exact (chartIntegralSpan (y ++ List.ofFn δ)).add_mem
      (AddSubgroup.subset_closure (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      (chartIntegralSpan_append_le y (List.ofFn δ) (hg i))
  obtain ⟨htF, hStart⟩ := F.extendLogTensor_backward hEnd htδ
  exact (H.extendLogTensor_forward hStart htF).1

end Counting
