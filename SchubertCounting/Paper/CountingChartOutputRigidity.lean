module

public import SchubertCounting.Paper.CountingGaussTransferReal
public import SchubertCounting.Paper.CountingGaussTransferCyclicGeometry

/-! # Rigidity of the chart output on real affine pieces -/

@[expose] public section

namespace Counting

open Set

variable {ι : Type*} [Fintype ι]

/-- The family of real affine functions `i ↦ m i * h + b i` at the parameter `h`. -/
noncomputable def realAffine (m b : ι → ℝ) (h : ℝ) : ι → ℝ :=
  fun i => m i * h + b i

private theorem sum_smul_realAffine (m b : ι → ℝ) (c : ι → ℚ) (h : ℝ) :
    ∑ i, c i • realAffine m b h i = (∑ i, (c i : ℝ) * m i) * h + ∑ i, (c i : ℝ) * b i := by
  simp only [realAffine, Rat.smul_def, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

private theorem countable_dependent_realAffine (m b : ι → ℝ)
    {x : ℝ} (hx : LinearIndependent ℚ (realAffine m b x)) :
    {h | ¬ LinearIndependent ℚ (realAffine m b h)}.Countable := by
  classical
  let bad (c : {c : ι → ℚ // c ≠ 0}) : Set ℝ := {h | ∑ i, c.val i • realAffine m b h i = 0}
  have hbad (c : {c : ι → ℚ // c ≠ 0}) : (bad c).Countable := by
    apply Set.Subsingleton.countable
    intro l hl r hr
    have hl' := (show ∑ i, c.val i • realAffine m b l i = 0 from hl)
    have hr' := (show ∑ i, c.val i • realAffine m b r i = 0 from hr)
    let μ := ∑ i, (c.val i : ℝ) * m i
    let z := ∑ i, (c.val i : ℝ) * b i
    rw [sum_smul_realAffine] at hl' hr'
    change μ * l + z = 0 at hl'
    change μ * r + z = 0 at hr'
    have hμ : μ ≠ 0 := by
      intro h0
      have he : ∑ i, c.val i • realAffine m b x i = 0 := by
        rw [sum_smul_realAffine]
        change μ * x + z = 0
        simpa only [h0, zero_mul, zero_add] using hl'
      exact c.property (funext fun j => Fintype.linearIndependent_iff.mp hx c.val he j)
    apply mul_left_cancel₀ hμ
    linarith
  apply (Set.countable_iUnion hbad).mono
  intro h hh
  change ¬ LinearIndependent ℚ (realAffine m b h) at hh
  rw [Fintype.linearIndependent_iff] at hh
  push Not at hh
  obtain ⟨c, hc, i, hi⟩ := hh
  exact mem_iUnion.mpr ⟨⟨c, fun h0 => hi (congrFun h0 i)⟩, hc⟩

/-- An affine piece with real slopes and intercepts, including its ends. -/
structure RealValuePiece (ι : Type*) where
  /-- The closed interval on which the piece is defined. -/
  domain : Set ℝ
  closed : IsClosed domain
  interval : OrdConnected domain
  /-- The slope of each coordinate. -/
  slope : ι → ℝ
  /-- The value at zero of each coordinate. -/
  intercept : ι → ℝ

namespace RealValuePiece

variable (p : RealValuePiece ι)

/-- The real value family on the piece. -/
noncomputable def eval (h : ℝ) : ι → ℝ := realAffine p.slope p.intercept h

omit [Fintype ι] in
private theorem continuous_eval : Continuous p.eval := by
  refine continuous_pi fun i => ?_
  change Continuous (fun h : ℝ => p.slope i * h + p.intercept i)
  exact (continuous_id.const_mul _).add_const _

private theorem exists_near_of_dense {s U A : Set ℝ} (hs : OrdConnected s) (hU : IsOpen U)
    (hd : Dense A) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxU : x ∈ U) (hyx : y ≠ x) :
    ∃ h ∈ s, h ∈ U ∧ h ∈ A := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hU x hxU
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · have hw : max y (x - ε) < x := max_lt hlt (by linarith)
    obtain ⟨h, hA, hh⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hw)
    refine ⟨h, hs.out hy hx ⟨(le_max_left _ _).trans hh.1.le, hh.2.le⟩, hb ?_, hA⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [(le_max_right y (x - ε)).trans_lt hh.1], by linarith [hh.2]⟩
  · have hw : x < min y (x + ε) := lt_min hgt (by linarith)
    obtain ⟨h, hA, hh⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hw)
    refine ⟨h, hs.out hx hy ⟨hh.1.le, hh.2.le.trans (min_le_left _ _)⟩, hb ?_, hA⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2.trans_le (min_le_right y (x + ε))]⟩

/-- A real affine branch through the independent target is constant when
nearby independent outputs must span the fixed rational subspace. -/
theorem eqOn_of_hit {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ℝ} (hx : x ∈ p.domain)
    (hxU : p.eval x ∈ U) (hxind : LinearIndependent ℚ (p.eval x))
    (hspan : ∀ h ∈ p.domain, p.eval h ∈ U →
      LinearIndependent ℚ (p.eval h) → L ≤ Submodule.span ℚ (range (p.eval h))) :
    EqOn p.eval (fun _ => p.eval x) p.domain := by
  intro y hy
  by_cases hyx : y = x
  · simp [hyx]
  · have hOpen : IsOpen (p.eval ⁻¹' U) := hU.preimage p.continuous_eval
    funext i
    by_cases hz : p.slope i = 0
    · simp [eval, realAffine, hz]
    · exfalso
      have hInjective : Function.Injective (fun h => p.eval h i) := by
        intro k l he
        change p.slope i * k + p.intercept i = p.slope i * l + p.intercept i at he
        exact mul_left_cancel₀ hz (add_right_cancel he)
      have hCountL : Countable L := Countable.of_moduleFinite (R := ℚ)
      have hBadCoord : ((fun h => p.eval h i) ⁻¹' (L : Set ℝ)).Countable :=
        (countable_coe_iff.mp hCountL).preimage hInjective
      have hBadDep : {h | ¬ LinearIndependent ℚ (p.eval h)}.Countable :=
        countable_dependent_realAffine _ _ hxind
      obtain ⟨h, hh, hU', hg⟩ := exists_near_of_dense p.interval hOpen
        ((hBadDep.union hBadCoord).dense_compl ℝ) hx hy hxU hyx
      have hgood : LinearIndependent ℚ (p.eval h) := by
        by_contra he
        exact hg (Or.inl he)
      let V := Submodule.span ℚ (range (p.eval h))
      let _ : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (finite_range _)
      have hEq : L = V := Submodule.eq_of_le_of_finrank_le (hspan h hh hU' hgood) (by
        rw [show Module.finrank ℚ V = Fintype.card ι from finrank_span_eq_card hgood, hcard])
      have hm : p.eval h i ∈ L := hEq.symm ▸ Submodule.subset_span (mem_range_self i)
      exact hg (Or.inr hm)

end RealValuePiece

/-- Propagate constancy through a finite cover by closed affine pieces. -/
theorem real_piecewise_values_const {τ : Type*} [Finite τ] {L : Submodule ℚ ℝ}
    [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι) {I : Set ℝ} (hI : IsPreconnected I)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (v : ℝ → ι → ℝ) (p : τ → RealValuePiece ι)
    (hcover : I = ⋃ j, (p j).domain) (hfit : ∀ j, EqOn v (p j).eval (p j).domain)
    {x : ℝ} (hx : x ∈ I) {ω : ι → ℝ} (hxω : v x = ω) (hω : ω ∈ U) (hωi : LinearIndependent ℚ ω)
    (hspan : ∀ h ∈ I, v h ∈ U →
      LinearIndependent ℚ (v h) → L ≤ Submodule.span ℚ (range (v h))) :
    EqOn v (fun _ => ω) I := by
  classical
  let good (j : τ) : Prop := EqOn v (fun _ => ω) (p j).domain
  have hit {j h} (hh : h ∈ (p j).domain) (hv : v h = ω) : good j := by
    have he : (p j).eval h = ω := (hfit j hh).symm.trans hv
    have hc := (p j).eqOn_of_hit hcard hU hh (he.symm ▸ hω) (he.symm ▸ hωi)
      (fun y hy hyU hyi => by
        have hyI : y ∈ I := hcover.symm ▸ mem_iUnion.mpr ⟨j, hy⟩
        rw [← hfit j hy] at hyU hyi ⊢
        exact hspan y hyI hyU hyi)
    intro y hy
    exact (hfit j hy).trans ((hc hy).trans he)
  exact eqOn_of_finite_closed_cover hI (fun j => (p j).domain) hcover
    (fun j => (p j).closed) v hx hxω hit

open Matrix BruhatIntervals.TypeA Incidence

variable {n : ℕ} {D : Type*} [DivisionRing D]
variable {u v w : Equiv.Perm (Fin n)}

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w

/-- Lemma 5.9. A chart path with fixed parameter and anchor values has constant
target values after reaching the independent strict Monge target. -/
theorem chart_real_piecewise_outputs_const {τ : Type*} [Finite τ]
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    {I : Set ℝ} (hI : OrdConnected I) (p : τ → RealValuePiece (LowerPos n))
    (hcover : I = ⋃ j, (p j).domain)
    (ν : ℝ → AddValuation D (WithTop ℝ))
    (X : ℝ → Fin (paramCount a z) → D) (Y : ℝ → Fin (paramCount a′ z) → D)
    (S T : ℝ → AllowedPos z → D) (obs : AllowedPos z → LowerPos n)
    (g : ℝ → Matrix (Fin n) (Fin n) D)
    (hg : ∀ h ∈ I, g h = shearX a z (extendParams (X h)) * supportedMatrix (S h) *
      shearXInv a′ z (extendParams (Y h)))
    (hobs : ∀ h ∈ I, ∀ i, g h (obs i).row (obs i).col = T h i)
    (hX : ∀ h ∈ I, ∀ i, X h i ≠ 0) (hY : ∀ h ∈ I, ∀ i, Y h i ≠ 0)
    (hg0 : ∀ h ∈ I, ∀ e : LowerPos n, g h e.row e.col ≠ 0)
    (β : ChartAnchorVar u v w → ℝ)
    (hβ : ∀ h ∈ I, Sum.elim (fun i => val0 (ν h) (X h i))
      (Sum.elim (fun i => val0 (ν h) (Y h i)) (fun i => val0 (ν h) (T h i))) = β)
    (hcard : Module.finrank ℚ (Submodule.span ℚ (range β)) = Fintype.card (LowerPos n))
    (hfit : ∀ j, EqOn (fun h (e : LowerPos n) => val0 (ν h) (g h e.row e.col))
      (p j).eval (p j).domain)
    {x : ℝ} (hx : x ∈ I) {ω : LowerPos n → ℝ}
    (hxω : (fun e : LowerPos n => val0 (ν x) (g x e.row e.col)) = ω)
    (hm : IsStrictMongeValue ω) (hωi : LinearIndependent ℚ ω) :
    EqOn (fun h (e : LowerPos n) => val0 (ν h) (g h e.row e.col)) (fun _ => ω) I := by
  let L := Submodule.span ℚ (range β)
  let _ : FiniteDimensional ℚ L := FiniteDimensional.span_of_finite ℚ (finite_range _)
  refine real_piecewise_values_const hcard hI.isPreconnected isOpen_strictMongeValue_real
    _ p hcover hfit hx hxω hm hωi ?_
  intro h hh hm' hi
  have he := span_of_supported_anchor_values hbal ha ha' (ν h) (X h) (Y h) (S h) (T h) obs
    (hX h hh) (hY h hh) (hg h hh) (hobs h hh) (hg0 h hh) hm' hi
  dsimp only at he
  rwa [hβ h hh] at he

end Counting
