module

public import SchubertCounting.Paper.CountingFoldedEvaluation

/-! # The total rank defect at distinct folded windows -/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {t d m N : ℕ}

private def foldedColumnMap (x : k) : (Fin t × Fin m → E) →ₗ[Eᵐᵒᵖ] (Fin t → E) where
  toFun := foldedColumn x
  map_add' v w := by
    funext i
    simp only [foldedColumn, foldedEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [foldedColumn, foldedEval, Pi.smul_apply, smul_eq_mul_unop, RingHom.id_apply,
      Finset.sum_mul, mul_assoc]

private theorem foldedRead_surjective (x : Fin N → k) (hx : Function.Injective x) (hm : N ≤ m) :
    Function.Surjective
      (fun q : Fin t × Fin m → E => fun i => foldedColumn (x i) q) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro y
  let v (j : Fin t) : Fin N → E :=
    foldedCoeffs x (Fin.elim0 : Fin 0 → k) (fun i => y i j)
  have hx' : Function.Injective (Fin.append x (Fin.elim0 : Fin 0 → k)) := by
    rw [Fin.append_elim0]
    exact hx.comp (Fin.cast_injective _)
  refine ⟨fun z => Fin.append (v z.1) (fun _ : Fin e => 0) z.2, ?_⟩
  funext i j
  change foldedEval (x i) (Fin.append (v j) (fun _ : Fin e => 0)) = y i j
  calc
    _ = foldedEval (x i) (v j) := by
      unfold foldedEval
      rw [Fin.sum_univ_add]
      simp
    _ = y i j := foldedCoeffs_on_input x Fin.elim0 hx' _ i

private def foldedConditions (γ : k) (p : Fin t → Fin d → E) (x : Fin N → k) :
    (Fin t × Fin m → E) →ₗ[Eᵐᵒᵖ]
      ((i : Fin N) → (Fin t → E) ⧸ LinearMap.range (mulVecRight (foldedWindow γ (x i) p))) :=
  LinearMap.pi fun i =>
    (LinearMap.range (mulVecRight (foldedWindow γ (x i) p))).mkQ.comp (foldedColumnMap (x i))

private theorem foldedConditions_surj (γ : k) (p : Fin t → Fin d → E)
    (x : Fin N → k) (hx : Function.Injective x) (hm : N ≤ m) :
    Function.Surjective (foldedConditions (m := m) γ p x) := by
  intro q
  choose v hv using fun i =>
    (LinearMap.range (mulVecRight (foldedWindow γ (x i) p))).mkQ_surjective (q i)
  obtain ⟨f, hf⟩ := foldedRead_surjective x hx hm v
  refine ⟨f, ?_⟩
  funext i
  unfold foldedConditions
  change (LinearMap.range (mulVecRight (foldedWindow γ (x i) p))).mkQ
      (foldedColumn (x i) f) = q i
  have hfi : foldedColumn (x i) f = v i := congrFun hf i
  rw [hfi, hv i]

private theorem foldedProduct_in_conditions (γ : k) (p : Fin t → Fin d → E) (x : Fin N → k) :
    LinearMap.range (mulVecRight (foldedProduct γ p m)) ≤
      LinearMap.ker (foldedConditions (m := m + d - 1) γ p x) := by
  rintro _ ⟨q, rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  change Submodule.Quotient.mk (p := LinearMap.range (mulVecRight (foldedWindow γ (x i) p)))
    (foldedColumn (x i) (foldedProduct γ p m *ᵥ q)) = 0
  rw [Submodule.Quotient.mk_eq_zero, foldedProduct_eval]
  exact ⟨foldedColumn (x i) q, rfl⟩

private theorem foldedWindow_codim (γ x : k) (p : Fin t → Fin d → E) :
    finrank Eᵐᵒᵖ ((Fin t → E) ⧸ LinearMap.range (mulVecRight (foldedWindow γ x p))) =
      t - rightRank (foldedWindow γ x p) := by
  have h := (LinearMap.range (mulVecRight (foldedWindow γ x p))).finrank_quotient_add_finrank
  rw [finrank_columns, Fintype.card_fin] at h
  change _ + rightRank (foldedWindow γ x p) = t at h
  omega

/-- The sum of the window rank defects at distinct nodes is at most `t * (d - 1)`. -/
theorem foldedWindow_defect (γ : k) (p : Fin t → Fin d → E) (hd : 0 < d)
    (degrees : Fin t → Fin d)
    (hdegrees : ∀ i a, (degrees i).val < a.val → p i a = 0)
    (hlead : ∀ i, p i (degrees i) ≠ 0)
    (hγ : Function.Injective (fun i => γ ^ (degrees i).val))
    (x : Fin N → k) (hx : Function.Injective x) :
    (∑ i, (t - rightRank (foldedWindow γ (x i) p))) ≤ t * (d - 1) := by
  let K := foldedConditions (m := (N + 1) + d - 1) γ p x
  have hK : Function.Surjective K := foldedConditions_surj γ p x hx (by omega)
  let M := mulVecRight (foldedProduct γ p (N + 1))
  have hinj : Function.Injective M := foldedProduct_injective γ p degrees hdegrees hlead hγ
  have hM : t * (N + 1) = finrank Eᵐᵒᵖ (LinearMap.range M) := by
    have he := (LinearEquiv.ofInjective M hinj).finrank_eq
    rw [finrank_columns, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at he
    exact he
  have hle := Submodule.finrank_mono (foldedProduct_in_conditions (m := N + 1) γ p x)
  change finrank Eᵐᵒᵖ (LinearMap.range M) ≤ finrank Eᵐᵒᵖ (LinearMap.ker K) at hle
  have hsum := LinearMap.finrank_range_add_finrank_ker K
  rw [LinearMap.range_eq_top.mpr hK, finrank_top, Module.finrank_pi_fintype, finrank_columns,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  simp_rw [foldedWindow_codim] at hsum
  have hwidth : t * ((N + 1) + d - 1) = t * (N + 1) + t * (d - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hwidth] at hsum
  omega

end Counting
