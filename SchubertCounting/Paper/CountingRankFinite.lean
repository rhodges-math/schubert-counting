module

public import SchubertCounting.Paper.CountingRankFiniteDet
public import SchubertCounting.Paper.CountingRankParam

/-!
# Evaluation at generic matrices: finite matrix evaluations (proof)

`Counting.finiteValues_of_commonPencilParam`: evaluation at generic matrices from the common
invertible evaluation with parameters, and `Counting.finiteValues_of_secondRank` from the maximum
normalized rank.

Finitely many computations, and the Gaussian eliminations on them
(the pivots and the certificates of ranks and determinant orders), involve finitely many
coefficient calculations in `𝔻`; by the common domain they are all defined at the generic matrices
of one size `ℓ ≥ 1` (`exists_of_genCert`), where the identity assertion makes evaluation a ring map
on each coefficient. Then leading coefficients stay invertible (`genCert_lead`), ranks are
multiplied by `ℓ` (`genCert_rank`) and determinant orders by `ℓ` (`genCert_det`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- **Evaluation at generic matrices** from the common domain over fields with parameters. -/
theorem finiteValues_of_commonPencilParam (hP : CommonPencilParam) : FiniteValues := by
  intro k _ hk r A κ κ' _ _ m n q E S hdef
  refine exists_of_genCert (r := r) hP hk (genCert_forall_mem (r := r) A fun a ha => ?_)
  obtain ⟨hE, hS⟩ := hdef a ha
  choose x hx using hE
  choose z hz using hS
  have h1 := genCert_forall fun t => genCert_forall fun i => genCert_forall fun j =>
    genCert_lead (hx t i j)
  have h3 := genCert_forall fun t => genCert_rank (E t) (Matrix.of (x t)) (hx t)
  have h4 := genCert_forall fun u => genCert_det (S u) (Matrix.of (z u)) (hz u)
  refine ((h1.and h3).and h4).mono fun ℓ ⟨⟨h1, h3⟩, h4⟩ => ?_
  refine ⟨fun t i j => (h1 t i j).1, fun t i j x' y o hx' hy ho => ?_,
    fun t M Mℓ hM hMℓ => ?_, fun u M Mℓ d hM hMℓ hd => ?_⟩
  · obtain rfl := hx'.unique (hx t i j)
    exact (h1 t i j).2 y o hy ho
  · obtain rfl : M = Matrix.of (x t) := Matrix.ext fun i j => (hM i j).unique (hx t i j)
    exact h3 t Mℓ hMℓ
  · obtain rfl : M = Matrix.of (z u) := Matrix.ext fun i j => (hM i j).unique (hz u i j)
    exact h4 u Mℓ d hMℓ hd

/-- **Evaluation at generic matrices** from the maximum normalized rank (`SecondRank`), through the
common domain with
parameters. -/
theorem finiteValues_of_secondRank (h : SecondRank) : FiniteValues :=
  finiteValues_of_commonPencilParam (commonPencilParam_of_secondRank h)

end Counting
