module

public import SchubertCounting.Paper.CountingCharTwoPadic
public import Mathlib.Tactic.Linarith

/-!
# The p-adic transfer of scalar graph values

The values of the scalar graph are differences between the minima of its
Cramer numerators and anchor determinant. The span condition makes this
family constant after one successful test. The inverse bound then guarantees
surviving terms modulo p, and the large-cost minimum gives the reduced test.
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset Set

variable {σ ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
variable (w : (σ →₀ ℕ) →+ ℝ) {N : ι → MvPolynomial σ ℤ} {D : MvPolynomial σ ℤ}

/-- The minimum differences for the Cramer numerators and the anchor determinant. -/
noncomputable def padicGraphValues (hn : ∀ i, N i ≠ 0) (hd : D ≠ 0) (h : ℝ) (i : ι) : ℝ :=
  integralPadicMin p w (hn i) h - integralPadicMin p w hd h

/-- A successful scalar graph test over the prime field at the fixed monomial weights. -/
def reducedGraphTest (N : ι → MvPolynomial σ ℤ) (D : MvPolynomial σ ℤ)
    (values : ι → ℝ) : Prop :=
  ∃ hd : primeReduce p D ≠ 0, ∃ hn : ∀ i, primeReduce p (N i) ≠ 0,
    ∀ i, (primeReduce p (N i)).support.inf' (support_nonempty.mpr (hn i)) w -
      (primeReduce p D).support.inf' (support_nonempty.mpr hd) w = values i

variable (hn : ∀ i, N i ≠ 0) (hd : D ≠ 0)

omit [Fact p.Prime] in
private theorem padicGraph_const {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι) (hw : ∀ m, w m ∈ L)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {values : ι → ℝ} (hvalues : values ∈ U)
    (hind : LinearIndependent ℚ values) {x : ℝ} (hx : 0 ≤ x)
    (hxv : padicGraphValues p w hn hd x = values)
    (hspan : ∀ h : ℝ, 0 ≤ h → h ∉ L → padicGraphValues p w hn hd h ∈ U →
      LinearIndependent ℚ (padicGraphValues p w hn hd h) →
        L ≤ Submodule.span ℚ (range (padicGraphValues p w hn hd h))) :
    EqOn (padicGraphValues p w hn hd) (fun _ => values) (Ici 0) := by
  classical
  let _ : Nonempty (D.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hd)
  let _ (i : ι) : Nonempty ((N i).support : Type _) :=
    Finset.nonempty_coe_sort.mpr (support_nonempty.mpr (hn i))
  exact gauss_ratio_values_const
    (fun i (m : (N i).support) => padicCostTerm p w (N i) m.1)
    (fun m : D.support => padicCostTerm p w D m.1)
    hcard (fun _ m => hw m.1) (fun m => hw m.1) isClosed_Ici ordConnected_Ici isPreconnected_Ici
    hU hx hxv hvalues hind hspan

/-- The weighted scalar graph test is invariant under reduction modulo p when
the span condition and inverse bound of the anchor equations hold. -/
theorem reducedGraphTest_iff_at_zero {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι) (hw : ∀ m, w m ∈ L)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {values : ι → ℝ} (hvalues : values ∈ U)
    (hind : LinearIndependent ℚ values)
    (hspan : ∀ h : ℝ, 0 ≤ h → h ∉ L → padicGraphValues p w hn hd h ∈ U →
      LinearIndependent ℚ (padicGraphValues p w hn hd h) →
        L ≤ Submodule.span ℚ (range (padicGraphValues p w hn hd h)))
    (B : ℝ) (hB : ∀ h : ℝ, 0 ≤ h → padicGraphValues p w hn hd h = values →
      integralPadicMin p w hd h ≤ B) :
    reducedGraphTest p w N D values ↔ padicGraphValues p w hn hd 0 = values := by
  classical
  have hconstant {x : ℝ} (hx : 0 ≤ x) (hv : padicGraphValues p w hn hd x = values) :
      ∀ h : ℝ, 0 ≤ h → padicGraphValues p w hn hd h = values :=
    fun _ hh => padicGraph_const p w hn hd hcard hw hU hvalues hind hx hv hspan hh
  constructor
  · rintro ⟨hd', hn', htest⟩
    obtain ⟨H, hH⟩ := integralPadicMin_eventually_reduce p hd hd'
    choose T hT using fun i => integralPadicMin_eventually_reduce p (hn i) (hn' i)
    let S : Finset ℝ := insert (max H 0) (univ.image T)
    have hs : max H 0 ∈ S := mem_insert_self _ _
    let x := S.max' ⟨_, hs⟩
    have hx : max H 0 ≤ x := le_max' S _ hs
    have hxT (i : ι) : T i ≤ x := le_max' S _
      (mem_insert_of_mem (mem_image_of_mem T (mem_univ i)))
    have hv : padicGraphValues p w hn hd x = values := by
      funext i
      rw [padicGraphValues, hH x ((le_max_left _ _).trans hx), hT i x (hxT i)]
      exact htest i
    exact hconstant ((le_max_right _ _).trans hx) hv 0 le_rfl
  · intro hv
    have hc := hconstant le_rfl hv
    have hd' := primeReduce_ne_zero_of_bound p hd B (fun h hh => hB h hh (hc h hh))
    have hn' (i : ι) := primeReduce_ne_zero_of_bound p (hn i) (B + values i) (by
      intro h hh
      have he := congrFun (hc h hh) i
      change integralPadicMin p w (hn i) h - integralPadicMin p w hd h = values i at he
      linarith [hB h hh (hc h hh)])
    refine ⟨hd', hn', fun i => ?_⟩
    obtain ⟨H, hH⟩ := integralPadicMin_eventually_reduce p hd hd'
    obtain ⟨T, hT⟩ := integralPadicMin_eventually_reduce p (hn i) (hn' i)
    let h := max (max H T) 0
    have h₀ : 0 ≤ h := le_max_right _ _
    have he := congrFun (hc h h₀) i
    change integralPadicMin p w (hn i) h - integralPadicMin p w hd h = values i at he
    rwa [hT h ((le_max_right _ _).trans (le_max_left _ _)),
      hH h ((le_max_left _ _).trans (le_max_left _ _))] at he

end Counting
