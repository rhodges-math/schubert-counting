module

public import SchubertCounting.Paper.CountingPerturbMatchingInv

/-!
# Least matchings in squares of the lower target

For the lower triangular target, every square submatrix with a matching has a unique least cost
matching. Indeed, exchanging an inverted pair of assigned columns preserves availability and
strictly decreases the cost by (2.46). The remaining increasing assignment is unique.

`T` is lower triangular over a valued field, with nonzero entries on and below the diagonal
whose values are strictly Monge (2.46). A square of `T` takes rows `rs` and columns `cs`, both
strictly increasing. We prove the statement for matchings constrained outside a set `S` of
columns (`exists_uniqueLeast_on`), which covers both squares (`exists_isUniqueLeast_square`)
and their cofactors (`cofUnique_square`), as the block matching rule requires:
* `swap_lt`: exchanging an inverted pair lowers the cost (2.46), keeping availability;
* `eq_of_strictMonoOn`: two assignments that agree off `S` and increase on `S` are equal.
-/

@[expose] public section

namespace Counting

open Finset Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k : ℕ}

variable (v) in
/-- The lower target `T`: zero above the diagonal, nonzero on and below it, with strictly Monge
values (2.46): `ν T_ij + ν T_kl < ν T_il + ν T_kj` whenever `j < l ≤ i < k`. -/
structure IsMongeTarget (T : Matrix (Fin n) (Fin n) K) : Prop where
  zero : ∀ r c, r < c → T r c = 0
  ne_zero : ∀ r c, c ≤ r → T r c ≠ 0
  monge : ∀ i j k l : Fin n, j < l → l ≤ i → i < k →
    v (T i j) + v (T k l) < v (T i l) + v (T k j)

variable (v) in
/-- The cost of the columns in `S` of the matching `ρ` of `M`. -/
def costOn (M : Matrix (Fin k) (Fin k) K) (S : Finset (Fin k)) (ρ : Perm (Fin k)) : Γ₀ :=
  ∑ a ∈ S, v (M (ρ a) a)

/-- **Exchanging an inverted pair of assigned columns strictly decreases the cost.** -/
theorem swap_lt {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) {rs cs : Fin k → Fin n}
    (hr : StrictMono rs) (hc : StrictMono cs) {S : Finset (Fin k)} {ρ : Perm (Fin k)}
    (hfin : costOn v (T.submatrix rs cs) S ρ ≠ ⊤) {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hρ : ρ b < ρ a) :
    costOn v (T.submatrix rs cs) S (ρ * swap a b) < costOn v (T.submatrix rs cs) S ρ := by
  have hne : a ≠ b := hab.ne
  have hbS : b ∈ S.erase a := mem_erase.2 ⟨hne.symm, hb⟩
  set f := fun (σ : Perm (Fin k)) (x : Fin k) => v (T (rs (σ x)) (cs x))
  have split : ∀ σ : Perm (Fin k), costOn v (T.submatrix rs cs) S σ =
      f σ a + f σ b + ∑ x ∈ (S.erase a).erase b, f σ x := fun σ => by
    rw [costOn, ← add_sum_erase _ _ ha, ← add_sum_erase _ _ hbS, add_assoc]; rfl
  have hrest : ∑ x ∈ (S.erase a).erase b, f (ρ * swap a b) x =
      ∑ x ∈ (S.erase a).erase b, f ρ x := sum_congr rfl fun x hx => by
    have hxb := ne_of_mem_erase hx
    have hxa := ne_of_mem_erase (mem_of_mem_erase hx)
    simp only [f, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb]
  rw [split, split, hrest]
  rw [split, add_ne_top] at hfin
  -- availability of the old pair
  have hav : ∀ x, f ρ x ≠ ⊤ → cs x ≤ rs (ρ x) := fun x hx => by
    by_contra hlt
    exact hx (by simp [f, hT.zero _ _ (not_le.1 hlt)])
  have hca := hav a (add_ne_top.1 hfin.1).1
  have hcb := hav b (add_ne_top.1 hfin.1).2
  refine (add_lt_add_iff_left_of_ne_top hfin.2).2 ?_
  simp only [f, Perm.mul_apply, swap_apply_left, swap_apply_right]
  have key := hT.monge (rs (ρ b)) (cs a) (rs (ρ a)) (cs b) (hc hab) hcb (hr hρ)
  calc v (T (rs (ρ b)) (cs a)) + v (T (rs (ρ a)) (cs b))
      = v (T (rs (ρ b)) (cs a)) + v (T (rs (ρ a)) (cs b)) := rfl
    _ < v (T (rs (ρ b)) (cs b)) + v (T (rs (ρ a)) (cs a)) := key
    _ = v (T (rs (ρ a)) (cs a)) + v (T (rs (ρ b)) (cs b)) := add_comm _ _

/-- Elements of a finset with the same number of smaller elements are equal. -/
theorem eq_of_card_lt_eq {T : Finset (Fin k)} {t t' : Fin k} (ht : t ∈ T) (ht' : t' ∈ T)
    (h : #{u ∈ T | u < t} = #{u ∈ T | u < t'}) : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : #{u ∈ T | u < t} < #{u ∈ T | u < t'} := card_lt_card
      ⟨fun u hu => by simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hlt⟩,
        fun hsub => by simpa using (mem_filter.1 (hsub (mem_filter.2 ⟨ht, hlt⟩))).2⟩
    omega
  · have : #{u ∈ T | u < t'} < #{u ∈ T | u < t} := card_lt_card
      ⟨fun u hu => by simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hlt⟩,
        fun hsub => by simpa using (mem_filter.1 (hsub (mem_filter.2 ⟨ht', hlt⟩))).2⟩
    omega

/-- **The increasing assignment is unique**: two permutations that agree off `S` and increase on
`S` are equal. -/
theorem eq_of_strictMonoOn {S : Finset (Fin k)} {ρ ρ' : Perm (Fin k)}
    (hagree : ∀ a ∉ S, ρ a = ρ' a) (hm : StrictMonoOn ρ S) (hm' : StrictMonoOn ρ' S) :
    ρ = ρ' := by
  have himg : S.image ρ = S.image ρ' := by
    ext t
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ρ'.symm (ρ a), ?_, ρ'.apply_symm_apply _⟩
      by_contra hb
      have e := hagree _ hb
      rw [ρ'.apply_symm_apply] at e
      rw [ρ.injective e] at hb
      exact hb ha
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ρ.symm (ρ' a), ?_, ρ.apply_symm_apply _⟩
      by_contra hb
      have e := hagree _ hb
      rw [ρ.apply_symm_apply] at e
      rw [ρ'.injective e.symm] at hb
      exact hb ha
  have hrank : ∀ (σ : Perm (Fin k)), StrictMonoOn σ S → ∀ a ∈ S,
      #{u ∈ S.image σ | u < σ a} = #{b ∈ S | b < a} := by
    intro σ hσ a ha
    rw [filter_image]
    rw [card_image_of_injective _ σ.injective]
    congr 1
    ext b
    simp only [mem_filter]
    constructor
    · rintro ⟨hb, hlt⟩; exact ⟨hb, (hσ.lt_iff_lt hb ha).1 hlt⟩
    · rintro ⟨hb, hlt⟩; exact ⟨hb, hσ hb ha hlt⟩
  ext a
  by_cases ha : a ∈ S
  · have e1 := hrank ρ hm a ha
    have e2 := hrank ρ' hm' a ha
    rw [himg] at e1
    have := eq_of_card_lt_eq (mem_image_of_mem ρ' ha |> fun h => himg ▸ mem_image_of_mem ρ ha)
      (mem_image_of_mem ρ' ha) (e1.trans e2.symm)
    rw [this]
  · rw [hagree a ha]

/-- **Unique least matchings in a square of the lower target, with columns off `S` fixed.**
Among the permutations agreeing with `ρ₀` off `S`, if one has finite cost on `S`, then one has
cost strictly below all others: a least one increases on `S` (else an exchange lowers it), and
the increasing one is unique. -/
theorem exists_uniqueLeast_on {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {rs cs : Fin k → Fin n} (hr : StrictMono rs) (hc : StrictMono cs) (S : Finset (Fin k))
    (ρ₀ : Perm (Fin k))
    (hex : ∃ ρ : Perm (Fin k), (∀ a ∉ S, ρ a = ρ₀ a) ∧ costOn v (T.submatrix rs cs) S ρ ≠ ⊤) :
    ∃ ρm : Perm (Fin k), (∀ a ∉ S, ρm a = ρ₀ a) ∧ costOn v (T.submatrix rs cs) S ρm ≠ ⊤ ∧
      ∀ ρ : Perm (Fin k), (∀ a ∉ S, ρ a = ρ₀ a) → ρ ≠ ρm →
        costOn v (T.submatrix rs cs) S ρm < costOn v (T.submatrix rs cs) S ρ := by
  classical
  set c := costOn v (T.submatrix rs cs) S
  set C := univ.filter fun ρ : Perm (Fin k) => ∀ a ∉ S, ρ a = ρ₀ a
  have memC : ∀ ρ : Perm (Fin k), (∀ a ∉ S, ρ a = ρ₀ a) → ρ ∈ C := fun ρ h =>
    mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨ρf, hρfC, hρf⟩ := hex
  obtain ⟨ρm, hmC, hmin⟩ := exists_min_image C c ⟨ρf, memC _ hρfC⟩
  have hmC' : ∀ a ∉ S, ρm a = ρ₀ a := (mem_filter.1 hmC).2
  have hmfin : c ρm ≠ ⊤ := ne_top_of_le_ne_top hρf (hmin ρf (memC _ hρfC))
  have hbeat : ∀ ρ : Perm (Fin k), (∀ a ∉ S, ρ a = ρ₀ a) → c ρ ≠ ⊤ → ¬ StrictMonoOn ρ S →
      ∃ ρ' : Perm (Fin k), (∀ a ∉ S, ρ' a = ρ₀ a) ∧ c ρ' < c ρ := by
    intro ρ hρ hfin hnm
    simp only [StrictMonoOn, not_forall, Finset.mem_coe] at hnm
    obtain ⟨a, ha, b, hb, hab, hnlt⟩ := hnm
    have hρ' : ρ b < ρ a :=
      lt_of_le_of_ne (not_lt.1 hnlt) fun e => hab.ne (ρ.injective e.symm)
    refine ⟨ρ * swap a b, fun x hx => ?_, swap_lt hT hr hc hfin ha hb hab hρ'⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e : x = a => hx (e ▸ ha))
      (fun e : x = b => hx (e ▸ hb)),
      hρ x hx]
  have hmono : StrictMonoOn ρm S := by
    by_contra hnm
    obtain ⟨ρ', hρ'C, hlt⟩ := hbeat ρm hmC' hmfin hnm
    exact absurd (hmin ρ' (memC _ hρ'C)) (not_le.2 hlt)
  refine ⟨ρm, hmC', hmfin, fun ρ hρ hne => ?_⟩
  by_cases hfin : c ρ = ⊤
  · rw [hfin]; exact lt_top_iff_ne_top.2 hmfin
  · by_cases hm : StrictMonoOn ρ S
    · exact absurd (eq_of_strictMonoOn (fun a ha => (hρ a ha).trans (hmC' a ha).symm) hm hmono)
        hne
    · obtain ⟨ρ', hρ'C, hlt⟩ := hbeat ρ hρ hfin hm
      exact lt_of_le_of_lt (hmin ρ' (memC _ hρ'C)) hlt

/-- **Every square of the lower target with a matching has a unique least cost matching.** -/
theorem exists_isUniqueLeast_square {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {rs cs : Fin k → Fin n} (hr : StrictMono rs) (hc : StrictMono cs)
    (hex : ∃ σ : Perm (Fin k), matchCost v (T.submatrix rs cs) σ ≠ ⊤) :
    ∃ σ₀ : Perm (Fin k), IsUniqueLeast v (T.submatrix rs cs) σ₀ := by
  obtain ⟨σ, hσ⟩ := hex
  obtain ⟨ρm, -, hfin, hlt⟩ := exists_uniqueLeast_on hT hr hc univ 1
    ⟨σ, fun a ha => absurd (mem_univ a) ha, hσ⟩
  exact ⟨ρm, hfin, fun ρ hne => hlt ρ (fun a ha => absurd (mem_univ a) ha) hne⟩

/-- **Every cofactor of a square of the lower target with a matching has a unique least cost
matching** (the hypothesis `CofUnique` of the block matching rule). -/
theorem cofUnique_square {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {rs cs : Fin k → Fin n} (hr : StrictMono rs) (hc : StrictMono cs) (i j : Fin k) :
    CofUnique v (T.submatrix rs cs) i j := by
  rintro ⟨ρ₀, hρ₀, hfin⟩
  have hcl : ∀ ρ : Perm (Fin k), (∀ a ∉ univ.erase i, ρ a = ρ₀ a) ↔ ρ i = j := fun ρ => by
    constructor
    · intro h; rw [h i (by simp), hρ₀]
    · intro h a ha
      have : a = i := by simpa using ha
      rw [this, h, hρ₀]
  obtain ⟨ρm, hmC, hmfin, hlt⟩ := exists_uniqueLeast_on hT hr hc (univ.erase i) ρ₀
    ⟨ρ₀, fun _ _ => rfl, hfin⟩
  exact ⟨ρm, (hcl ρm).1 hmC, hmfin, fun ρ hρ hne => hlt ρ ((hcl ρ).2 hρ) hne⟩

end Counting
