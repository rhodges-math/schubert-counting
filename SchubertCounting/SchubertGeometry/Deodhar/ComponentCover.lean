module

public import SchubertCounting.SchubertGeometry.Deodhar.FibreFrames
public import SchubertCounting.SchubertGeometry.Deodhar.OppositeFibrePoints
public import SchubertCounting.SchubertGeometry.Deodhar.PrefixCharts
public import SchubertCounting.SchubertGeometry.Deodhar.Components
public import SchubertCounting.SchubertGeometry.Deodhar.InitialCell
public import SchubertCounting.SchubertGeometry.Cells.RichardsonActions
public import SchubertCounting.BruhatIntervals.SubexpressionPaths

/-! # Deodhar component covers

Opposite-cell indices along regular prefix projections form a distinguished subexpression.
The resulting finite family covers every prefix cell (`deodharPrefix_supports_cover`).

See R. J. Marsh and K. Rietsch, *Parametrizations of flag varieties*, Proposition 5.2.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry ReductiveGroups SchubertGeometry GroupActions
open BruhatIntervals Topology
noncomputable section
attribute [local irreducible] wordCellExtensionIso wordCellStep rankOneCellProjection
  rankOneLiftIso GroupActions.Variety.mapPoints wordCellProjection
namespace SchubertGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K)
private theorem inverse_square {C : Type*} [Category C] {A B Z : C}
    (e : A ≅ B) (f : A ⟶ Z) (g : B ⟶ Z) (h : e.hom ≫ g = f) : e.inv ≫ f = g := by
  rw [← h, Iso.inv_hom_id_assoc]

private def oppositeFlags (v : G.weylGroup) : Set (flagVariety G).points :=
  Set.range (Variety.mapPoints (oppositeSchubertCellInclusion G v))

private def ordinaryFlag (w : G.weylGroup) (x : (schubertCell G w).points) :
    (flagVariety G).points := Variety.mapPoints (schubertCellInclusion G w) x

private def fibreFlag (u : G.points) (v : G.weylGroup) (i : G.rootBase.support) (t : K) :
    (flagVariety G).points := flagVarietyPointsEquiv G (flagProjection G
      (u * G.weylPoint v * gaParameterPoint (G.simpleRootMap i) t *
        (G.reflectionPoint i.val)⁻¹))

attribute [local irreducible] oppositeFlags ordinaryFlag fibreFlag

private theorem opposite_fibre_cases (u : G.points) (hu : u ∈ G.oppositeUnipotentPoints)
    (v : G.weylGroup) (i : G.rootBase.support) (t : K) :
    (fibreFlag G u v i t ∈ oppositeFlags G v ∨ fibreFlag G u v i t ∈
      oppositeFlags G (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) ∧
    (¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v i.val) →
      fibreFlag G u v i t ∈ oppositeFlags G
        (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) := by
  constructor
  · by_cases hpos : G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v i.val)
    · by_cases hz : t = 0
      · subst t
        exact Or.inr (by simpa only [fibreFlag, oppositeFlags] using oppositeFibre_zero G u hu v i)
      · exact Or.inl (by simpa only [fibreFlag, oppositeFlags] using
          oppositeFibre_ascent G u hu v i hpos t hz)
    · exact Or.inr (by simpa only [fibreFlag, oppositeFlags] using
        oppositeFibre_descent G u hu v i hpos t)
  · intro hneg
    simpa only [fibreFlag, oppositeFlags] using oppositeFibre_descent G u hu v i hneg t

private theorem opposite_cases_of_eq (u : G.points) (hu : u ∈ G.oppositeUnipotentPoints)
    (v : G.weylGroup) (i : G.rootBase.support) (t : K) (q : (flagVariety G).points)
    (hq : q = fibreFlag G u v i t) :
    (q ∈ oppositeFlags G v ∨ q ∈
      oppositeFlags G (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) ∧
    (¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v i.val) →
      q ∈ oppositeFlags G (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) := by
  subst hq
  exact opposite_fibre_cases G u hu v i t

private theorem rankOne_fibre_form (w : G.weylGroup) (i : G.rootBase.support)
    (hi : G.rootBase.IsPos (G.rootSystem.weylGroupToPerm w i.val))
    (x : (schubertCell G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val)).points)
    (v : G.weylGroup)
    (hv : ordinaryFlag G w (Variety.mapPoints (rankOneCellProjection G w i hi) x) ∈
      oppositeFlags G v) :
    ∃ u ∈ G.oppositeUnipotentPoints, ∃ t : K,
      ordinaryFlag G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val) x =
        fibreFlag G u v i t := by
  have hv' : ordinaryFlag G w (Variety.mapPoints (rankOneCellProjection G w i hi) x) ∈
      Set.range (Variety.mapPoints (oppositeSchubertCellInclusion G v)) := by
    simpa only [oppositeFlags] using hv
  obtain ⟨u, hu, he⟩ := oppositeCell_unipotent_form G v _ hv'
  have he' : flagVarietyPointsEquiv G (flagProjection G (u * G.weylPoint v)) =
      Variety.mapPoints (schubertCellInclusion G w)
        (Variety.mapPoints (rankOneCellProjection G w i hi) x) := by
    simpa only [ordinaryFlag] using he.symm
  obtain ⟨t, ht⟩ := rankOneCellFibre_frame G w i hi x (u * G.weylPoint v) he'
  exact ⟨u, hu, t, by simpa only [ordinaryFlag, fibreFlag] using ht⟩

private theorem rankOne_opposite_step (w : G.weylGroup) (i : G.rootBase.support)
    (hi : G.rootBase.IsPos (G.rootSystem.weylGroupToPerm w i.val))
    (x : (schubertCell G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val)).points)
    (v : G.weylGroup)
    (hv : ordinaryFlag G w (Variety.mapPoints (rankOneCellProjection G w i hi) x) ∈
      oppositeFlags G v) :
    (ordinaryFlag G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val) x ∈ oppositeFlags G v ∨
      ordinaryFlag G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val) x ∈
        oppositeFlags G (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) ∧
    (¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v i.val) →
      ordinaryFlag G (w * RootPairing.weylGroup.ofIdx G.rootSystem i.val) x ∈
        oppositeFlags G (v * RootPairing.weylGroup.ofIdx G.rootSystem i.val)) := by
  obtain ⟨u, hu, t, ht⟩ := rankOne_fibre_form G w i hi x v hv
  exact opposite_cases_of_eq G u hu v i t _ ht

private theorem wordCell_step_proj (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word)
    (n : ℕ) (hn : n < word.length) (x : (wordCell G word (n + 1)).points) :
    Variety.mapPoints (rankOneCellProjection G (simpleWeylWord G.rootBase (word.take n)) word[n]
        (wordCell_ascent G word hred n hn))
      (Variety.mapPoints (X := wordCell G word (n + 1))
        (Y := schubertCell G (simpleWeylWord G.rootBase (word.take n) *
          RootPairing.weylGroup.ofIdx G.rootSystem word[n]))
        (wordCellExtensionIso G word n hn).inv x) =
      Variety.mapPoints (wordCellStep G word hred n) x := by
  rw [← Variety.mapPoints_comp, ← wordCellStep_eq G word hred n hn]

private theorem wordCell_step_flag (word : List G.rootBase.support)
    (n : ℕ) (hn : n < word.length) (x : (wordCell G word (n + 1)).points) :
    ordinaryFlag G (simpleWeylWord G.rootBase (word.take n) *
        RootPairing.weylGroup.ofIdx G.rootSystem word[n])
      (Variety.mapPoints (X := wordCell G word (n + 1))
        (Y := schubertCell G (simpleWeylWord G.rootBase (word.take n) *
          RootPairing.weylGroup.ofIdx G.rootSystem word[n]))
        (wordCellExtensionIso G word n hn).inv x) =
      ordinaryFlag G (simpleWeylWord G.rootBase (word.take (n + 1))) x := by
  have hcomp : (wordCellExtensionIso G word n hn).inv ≫ schubertCellInclusion G
      (simpleWeylWord G.rootBase (word.take n) *
        RootPairing.weylGroup.ofIdx G.rootSystem word[n]) =
        schubertCellInclusion G (simpleWeylWord G.rootBase (word.take (n + 1))) :=
    inverse_square _ _ _ (wordCellExtensionIso_flag G word n hn)
  simp only [ordinaryFlag]
  rw [← Variety.mapPoints_comp, hcomp]

private theorem wordCell_opposite_step (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word)
    (n : ℕ) (hn : n < word.length) (x : (wordCell G word (n + 1)).points)
    (v : G.weylGroup)
    (hv : ordinaryFlag G (simpleWeylWord G.rootBase (word.take n))
      (Variety.mapPoints (wordCellStep G word hred n) x) ∈ oppositeFlags G v) :
    (ordinaryFlag G (simpleWeylWord G.rootBase (word.take (n + 1))) x ∈ oppositeFlags G v ∨
      ordinaryFlag G (simpleWeylWord G.rootBase (word.take (n + 1))) x ∈ oppositeFlags G
        (v * RootPairing.weylGroup.ofIdx G.rootSystem word[n])) ∧
    (¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v word[n]) →
      ordinaryFlag G (simpleWeylWord G.rootBase (word.take (n + 1))) x ∈ oppositeFlags G
        (v * RootPairing.weylGroup.ofIdx G.rootSystem word[n])) := by
  rw [← wordCell_step_flag G word n hn x]
  rw [← wordCell_step_proj G word hred n hn x] at hv
  exact rankOne_opposite_step G _ word[n] (wordCell_ascent G word hred n hn) _ v hv

private theorem opposite_index_eq {v w : G.weylGroup} {q : (flagVariety G).points}
    (hv : q ∈ oppositeFlags G v) (hw : q ∈ oppositeFlags G w) : v = w := by
  simp only [oppositeFlags, oppositeSchubertCell_points_range] at hv hw
  exact oppositeSchubertOrbits_disjoint G hv hw

private theorem initialCell_points (x : (schubertCell G 1).points) :
    Variety.mapPoints (schubertCellInclusion G 1) x = weylFlagPoint G 1 := by
  obtain ⟨p, hp⟩ := (Variety.pointsHomeomorph (initialCellIso G)).surjective x
  rw [← hp]
  change Variety.mapPoints (schubertCellInclusion G 1)
    (Variety.mapPoints (initialCellIso G).hom p) = _
  rw [← Variety.mapPoints_comp, initialCellIso_points]
  rw [weylFlagPoint, G.weylPoint_eq, weylElementPoint_one]

private theorem opposite_cover (q : (flagVariety G).points) : ∃ v, q ∈ oppositeFlags G v := by
  obtain ⟨v, hv⟩ := oppositeSchubertOrbits_cover G q
  exact ⟨v, by simpa only [oppositeFlags, oppositeSchubertCell_points_range] using hv⟩

private def prefixFlag (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (n : ℕ)
    (x : (wordCell G word n).points) (k : ℕ) : (flagVariety G).points :=
  if hk : k ≤ n then Variety.mapPoints
    (wordCellProjection G word hred hk ≫
      schubertCellInclusion G (simpleWeylWord G.rootBase (word.take k))) x
  else weylFlagPoint G 1

attribute [local irreducible] prefixFlag

private theorem prefixFlag_zero (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (n : ℕ)
    (x : (wordCell G word n).points) : prefixFlag G word hred n x 0 = weylFlagPoint G 1 := by
  simp only [prefixFlag, dite_eq_left (Nat.zero_le n), Variety.mapPoints_comp]
  exact initialCell_points G _

private theorem prefixFlag_next (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (n : ℕ)
    (x : (wordCell G word n).points) (j : ℕ) (hjs : j + 1 ≤ n) :
    prefixFlag G word hred n x (j + 1) = ordinaryFlag G
      (simpleWeylWord G.rootBase (word.take (j + 1)))
      (Variety.mapPoints (wordCellProjection G word hred hjs) x) := by
  simp only [prefixFlag, dite_eq_left hjs, ordinaryFlag, Variety.mapPoints_comp]

private theorem projection_step (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) {n j : ℕ} (hjs : j + 1 ≤ n) :
    wordCellProjection G word hred (Nat.le_of_succ_le hjs) =
      wordCellProjection G word hred hjs ≫ wordCellStep G word hred j := by
  have ht := wordCellProjection_trans G word hred (Nat.le_succ j) hjs
  have hs := wordCellProjection_succ G word hred (Nat.le_refl j)
  rw [wordCellProjection_self, Category.comp_id] at hs
  exact ht.trans (congrArg (fun f : (wordCell G word (j + 1)).toOver ⟶
    (wordCell G word j).toOver => wordCellProjection G word hred hjs ≫ f) hs)

private theorem prefixFlag_prev (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (n : ℕ)
    (x : (wordCell G word n).points) (j : ℕ) (hjs : j + 1 ≤ n) :
    prefixFlag G word hred n x j = ordinaryFlag G
      (simpleWeylWord G.rootBase (word.take j))
      (Variety.mapPoints (wordCellStep G word hred j)
        (Variety.mapPoints (wordCellProjection G word hred hjs) x)) := by
  simp only [prefixFlag, dite_eq_left (Nat.le_of_succ_le hjs), ordinaryFlag]
  rw [projection_step G word hred hjs, Category.assoc, Variety.mapPoints_comp,
    Variety.mapPoints_comp]

private theorem prefixFlag_step (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (n : ℕ)
    (x : (wordCell G word n).points) (j : ℕ) (hj : j < n) (hjw : j < word.length)
    (v : G.weylGroup) (hv : prefixFlag G word hred n x j ∈ oppositeFlags G v) :
    (prefixFlag G word hred n x (j + 1) ∈ oppositeFlags G v ∨
      prefixFlag G word hred n x (j + 1) ∈ oppositeFlags G
        (v * RootPairing.weylGroup.ofIdx G.rootSystem word[j])) ∧
    (¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm v word[j]) →
      prefixFlag G word hred n x (j + 1) ∈ oppositeFlags G
        (v * RootPairing.weylGroup.ofIdx G.rootSystem word[j])) := by
  rw [prefixFlag_prev G word hred n x j hj] at hv
  rw [prefixFlag_next G word hred n x j hj]
  exact wordCell_opposite_step G word hred j hjw _ v hv

private theorem descent_not_pos (w : G.weylGroup) (i : G.rootBase.support)
    (hd : (weylCoxeterSystem G.rootBase).IsRightDescent w i) :
    ¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm w i.val) := by
  intro hpos
  have hinc := rootInversionCount_mul_simple_of_pos G.rootBase w i hpos
  change (weylCoxeterSystem G.rootBase).length
    (w * (weylCoxeterSystem G.rootBase).simple i) <
      (weylCoxeterSystem G.rootBase).length w at hd
  simp only [weylCoxeterSystem_simple, weylCoxeterSystem_length] at hd
  omega

/-- Every rational prefix-cell flag belongs to a distinguished intrinsic prefix component. -/
theorem deodharPrefix_points_cover (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word)
    (n : ℕ) (hn : n ≤ word.length) (x : (wordCell G word n).points) :
    ∃ expression : Subexpression word, IsDistinguished (weylCoxeterSystem G.rootBase) expression ∧
      x ∈ Set.range (Variety.mapPoints (deodharPrefixInclusion G expression hred n)) := by
  classical
  let q := prefixFlag G word hred n x
  let v (k : ℕ) : G.weylGroup := Classical.choose (opposite_cover G (q k))
  have hv (k : ℕ) : q k ∈ oppositeFlags G (v k) :=
    Classical.choose_spec (opposite_cover G (q k))
  have hzero : v 0 = 1 := by
    have hmem := hv 0
    change prefixFlag G word hred n x 0 ∈ oppositeFlags G (v 0) at hmem
    rw [prefixFlag_zero] at hmem
    apply opposite_index_eq G hmem
    simpa only [oppositeFlags, oppositeSchubertCell_points_range] using
      (MulAction.mem_orbit_self (weylFlagPoint G 1) : weylFlagPoint G 1 ∈
        MulAction.orbit (oppositeBorelVariety G).points (weylFlagPoint G 1))
  have hgeom (j : ℕ) (hj : j < n) :=
    prefixFlag_step G word hred n x j hj (hj.trans_le hn) (v j) (hv j)
  have hstep (j : ℕ) (hj : j < n) : v (j + 1) = v j ∨
      v (j + 1) = v j * (weylCoxeterSystem G.rootBase).simple (word[j]'(hj.trans_le hn)) := by
    rcases (hgeom j hj).1 with hstay | hreflect
    · exact Or.inl (opposite_index_eq G (hv (j + 1)) hstay)
    · exact Or.inr (by simpa only [weylCoxeterSystem_simple] using
        opposite_index_eq G (hv (j + 1)) hreflect)
  have hforce (j : ℕ) (hj : j < n)
      (hd : (weylCoxeterSystem G.rootBase).IsRightDescent (v j) (word[j]'(hj.trans_le hn))) :
      v (j + 1) = v j * (weylCoxeterSystem G.rootBase).simple (word[j]'(hj.trans_le hn)) := by
    have hneg := descent_not_pos G (v j) (word[j]'(hj.trans_le hn)) hd
    simpa only [weylCoxeterSystem_simple] using
      opposite_index_eq G (hv (j + 1)) ((hgeom j hj).2 hneg)
  obtain ⟨expression, hd, he⟩ := exists_distinguished_prefix
    (weylCoxeterSystem G.rootBase) word n hn v hzero hstep hforce
  refine ⟨expression, hd, (mem_deodharPrefix_points G expression hred n x).mpr ?_⟩
  intro k
  rw [he k.val (Nat.le_of_lt_succ k.isLt)]
  have h := hv k.val
  simpa only [q, prefixFlag, dite_eq_left (Nat.le_of_lt_succ k.isLt), oppositeFlags] using h

omit [CharZero K] in
private theorem finite_point_images_cover {ι : Type*} [Finite ι] (A : Variety K)
    (B : ι → Variety K) (f : ∀ i, (B i).toOver ⟶ A.toOver)
    (hf : ∀ x : A.points, ∃ i, ∃ z : (B i).points, Variety.mapPoints (f i) z = x) :
    (⋃ i, Set.range (f i).left) = Set.univ := by
  classical
  have : JacobsonSpace A.toOver.left := LocallyOfFiniteType.jacobsonSpace A.toSpec
  apply GroupActions.constructible_eq
    (IsConstructible.iUnion (fun i => Variety.isConstructible_range (f i))) .univ
  ext p
  constructor
  · rintro ⟨_, hclosed⟩
    exact ⟨Set.mem_univ p, hclosed⟩
  · rintro ⟨_, hclosed⟩
    have hp : p ∈ Set.range A.pointMap := by
      rw [Variety.pointMap_range]
      exact hclosed
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨i, z, hz⟩ := hf x
    refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, hclosed⟩
    refine ⟨(B i).pointMap z, ?_⟩
    rw [← Variety.pointMap_mapPoints, hz]

/-- Distinguished intrinsic components cover every scheme point of a reduced prefix cell. -/
theorem deodharPrefix_supports_cover (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word)
    (n : ℕ) (hn : n ≤ word.length) :
    (⋃ expression : {e : Subexpression word // IsDistinguished (weylCoxeterSystem G.rootBase) e},
      Set.range (deodharPrefixInclusion G expression.val hred n).left) = Set.univ := by
  classical
  apply finite_point_images_cover (wordCell G word n)
    (fun expression : {e : Subexpression word // IsDistinguished (weylCoxeterSystem G.rootBase) e}
      => deodharPrefixComponent G expression.val hred n)
    (fun expression => deodharPrefixInclusion G expression.val hred n)
  intro x
  obtain ⟨expression, hd, z, hz⟩ := deodharPrefix_points_cover G word hred n hn x
  exact ⟨⟨expression, hd⟩, z, hz⟩

end SchubertGeometry
