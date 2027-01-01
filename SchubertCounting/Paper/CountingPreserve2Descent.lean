module

public import SchubertCounting.Paper.CountingPreserve2Restrict

/-! # Descent of shrunk subspaces (Lemma 7.43)

For a right `𝔅`-subspace `X ⊆ (𝔅^a)^d` and `j < d`, `filtSub X j` consists of the vectors of `X`
whose first `j` components vanish, and `sliceSub X j` is the image of `filtSub X j` under the
`j`-th projection `pr_j` (the spaces `𝒱_j`, `𝒲_j` of the proof).

* `finrank_eq_sum_slice`: `dim X = ∑_j dim 𝒱_j` (rank–nullity for each `pr_j`, whose kernel is
  the domain of `pr_{j+1}`);
* **Lemma 7.43** `descent_shrunk_restrict`: a shrunk subspace of coefficients over `𝔅` in
  `𝔅_F^a` gives one in `𝔅^a`, namely some `𝒱_j`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields

noncomputable section

variable {R R₀ : Type*} [DivisionRing R] [DivisionRing R₀] {a d : ℕ}

/-- The vectors of `X ⊆ (𝔅^a)^d` whose components of index `< j` vanish. -/
def filtSub (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) (j : ℕ) :
    Submodule Rᵐᵒᵖ (Fin d → Fin a → R) where
  carrier := {x | x ∈ X ∧ ∀ i : Fin d, i.val < j → x i = 0}
  add_mem' := fun {x y} hx hy => ⟨X.add_mem hx.1 hy.1, fun i hi => by
    simp [hx.2 i hi, hy.2 i hi]⟩
  zero_mem' := ⟨X.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c {x} hx => ⟨X.smul_mem c hx.1, fun i hi => by simp [hx.2 i hi]⟩

/-- Membership in `filtSub`. -/
theorem mem_filtSub {X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)} {j : ℕ}
    {x : Fin d → Fin a → R} : x ∈ filtSub X j ↔ x ∈ X ∧ ∀ i : Fin d, i.val < j → x i = 0 :=
  Iff.rfl

/-- `𝒱_j = pr_j(filtSub X j)`: the `j`-th components of the vectors of `X` whose earlier
components vanish. -/
def sliceSub (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) (j : Fin d) :
    Submodule Rᵐᵒᵖ (Fin a → R) :=
  (filtSub X j.val).map (LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : Fin d => Fin a → R) j)

/-- Rank–nullity for `pr_j`: `dim filtSub X j = dim 𝒱_j + dim filtSub X (j + 1)`. -/
theorem finrank_filtSub_step (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) (j : Fin d) :
    finrank Rᵐᵒᵖ (filtSub X j.val) =
      finrank Rᵐᵒᵖ (sliceSub X j) + finrank Rᵐᵒᵖ (filtSub X (j.val + 1)) := by
  let pr := LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : Fin d => Fin a → R) j
  let g := pr.domRestrict (filtSub X j.val)
  have hle : filtSub X (j.val + 1) ≤ filtSub X j.val :=
    fun x hx => ⟨hx.1, fun i hi => hx.2 i (by omega)⟩
  have hker : LinearMap.ker g = (filtSub X (j.val + 1)).comap (filtSub X j.val).subtype := by
    ext ⟨x, hx⟩
    simp only [g, pr, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, mem_filtSub, LinearMap.proj_apply]
    constructor
    · intro h0
      refine ⟨hx.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hx.2 i hi
      · rw [show i = j from Fin.ext hi]
        exact h0
    · intro h
      exact h.2 j (by omega)
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_domRestrict, hker,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h.symm

/-- `filtSub X j = 0` once `j ≥ d`. -/
theorem filtSub_eq_bot (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) {j : ℕ} (hj : d ≤ j) :
    filtSub X j = ⊥ := by
  ext x
  rw [mem_filtSub, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    exact h.2 i (by omega)
  · rintro rfl
    exact ⟨X.zero_mem, fun _ _ => rfl⟩

private theorem finrank_filtSub_sum (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) :
    ∀ k j, j + k = d → finrank Rᵐᵒᵖ (filtSub X j) =
      ∑ i : Fin d, if j ≤ i.val then finrank Rᵐᵒᵖ (sliceSub X i) else 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [filtSub_eq_bot X (by omega), finrank_bot]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro j hj
    let jj : Fin d := ⟨j, by omega⟩
    have h1 : finrank Rᵐᵒᵖ (filtSub X j) =
        finrank Rᵐᵒᵖ (sliceSub X jj) + finrank Rᵐᵒᵖ (filtSub X (j + 1)) :=
      finrank_filtSub_step X jj
    rw [h1, ih (j + 1) (by omega)]
    have hsplit : ∀ i : Fin d, (if j ≤ i.val then finrank Rᵐᵒᵖ (sliceSub X i) else 0) =
        (if i = jj then finrank Rᵐᵒᵖ (sliceSub X jj) else 0) +
          (if j + 1 ≤ i.val then finrank Rᵐᵒᵖ (sliceSub X i) else 0) := by
      intro i
      by_cases hij : i = jj
      · subst hij
        simp [jj]
      · have hv : i.val ≠ j := fun h => hij (Fin.ext h)
        rw [ite_eq_right hij, zero_add]
        by_cases hle : j ≤ i.val
        · rw [ite_eq_left hle, ite_eq_left (by omega)]
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- `dim X = ∑_j dim 𝒱_j`. -/
theorem finrank_eq_sum_slice (X : Submodule Rᵐᵒᵖ (Fin d → Fin a → R)) :
    finrank Rᵐᵒᵖ X = ∑ j : Fin d, finrank Rᵐᵒᵖ (sliceSub X j) := by
  have h0 : filtSub X 0 = X := by
    ext x
    rw [mem_filtSub]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  have h := finrank_filtSub_sum X d 0 (zero_add d)
  rw [h0] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (Nat.zero_le _)

/-- **Lemma 7.43 (descent of shrunk subspaces).** Let `𝔅_F` be free over `𝔅` on elements
commuting with `𝔅` (restriction of scalars along a `K`-basis of `F`), and let `A_i` be matrices
over `𝔅`. If some right subspace `V ⊆ 𝔅_F^a` satisfies `dim V > dim ∑_i A_i V`, then some right
subspace `U ⊆ 𝔅^a` satisfies `dim U > dim ∑_i A_i U`. -/
theorem descent_shrunk_restrict {ι : Type*} (e₀ : R →+* R₀) (he : HasCentralBasis e₀)
    (A : ι → Matrix (Fin a) (Fin a) R) (V : Submodule R₀ᵐᵒᵖ (Fin a → R₀))
    (hV : finrank R₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) V) < finrank R₀ᵐᵒᵖ V) :
    ∃ U : Submodule Rᵐᵒᵖ (Fin a → R), finrank Rᵐᵒᵖ (imgSum A U) < finrank Rᵐᵒᵖ U := by
  obtain ⟨d, f, hc, hb⟩ := he
  have hb' : Function.Bijective (cbComb e₀ f) := hb
  set W := imgSum (fun i => (A i).map e₀) V
  set X := restrictSub hb' hc V
  set Y := restrictSub hb' hc W
  -- (7.44)
  have hXY := shrunk_restriction_dims hb' hc V W hV
  rw [finrank_eq_sum_slice X, finrank_eq_sum_slice Y] at hXY
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hXY
  refine ⟨sliceSub X j, lt_of_le_of_lt (Submodule.finrank_mono ?_) hj⟩
  refine iSup_le fun i => ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨⟨z, hz, rfl⟩, hx0⟩ := hx
  refine ⟨fun j' => A i *ᵥ cbVec hb' z j', ⟨⟨(A i).map e₀ *ᵥ z, ?_, ?_⟩, fun i' hi' => ?_⟩, rfl⟩
  · exact mulVec_mem_imgSum (fun i => (A i).map e₀) i hz
  · funext j'
    exact cbVec_mulVec hb' (A i) z j'
  · change A i *ᵥ cbVec hb' z i' = 0
    rw [hx0 i' hi', Matrix.mulVec_zero]

end

end Counting.Preserve
