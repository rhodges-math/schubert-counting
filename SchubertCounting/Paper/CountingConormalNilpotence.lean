module

public import SchubertCounting.Paper.CountingConormalFlags

/-! # Joint nilpotence and common lowering flags -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [DivisionRing K] {n : ℕ} {ι : Type*}
local notation "V" => CoordinateSpace K n

/-- An endomorphism lowers a complete flag if it takes each step into the previous one. -/
def LowersFlag (A : Module.End K V) (F : CompleteFlag K n) : Prop :=
  ∀ i : Fin n, (F.step i.succ).map A ≤ F.step i.castSucc

/-- The descending filtration obtained by applying a family of endomorphisms to each step. -/
def loweringSpace (A : ι → Module.End K V) : ℕ → Submodule K V
  | 0 => ⊤
  | j + 1 => ⨆ i, (loweringSpace A j).map (A i)

private theorem loweringSpace_antitone (A : ι → Module.End K V) :
    Antitone (loweringSpace A) := by
  apply antitone_nat_of_succ_le
  intro j
  induction j with
  | zero => exact le_top
  | succ j ih => exact iSup_mono fun i => Submodule.map_mono ih

private theorem loweringSpace_le_ker (A : ι → Module.End K V) (j : ℕ)
    (B : Module.End K V)
    (h : ∀ w : List ι, w.length = j → B * (w.map A).prod = 0) :
    loweringSpace A j ≤ LinearMap.ker B := by
  induction j generalizing B with
  | zero =>
    have hB : B = 0 := by simpa using h [] rfl
    simp [loweringSpace, hB]
  | succ j ih =>
    refine iSup_le fun a => ?_
    have hBa : loweringSpace A j ≤ LinearMap.ker (B * A a) := by
      apply ih
      intro w hw
      simpa [hw, mul_assoc] using h (a :: w) (by simp [hw])
    rintro _ ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hBa hx))

private theorem lowers_of_refines (A : ι → Module.End K V) (F : CompleteFlag K n)
    (hW : loweringSpace A n = ⊥)
    (hF : Set.range (fun i : Fin (n + 1) => loweringSpace A i) ⊆ Set.range F.step) :
    ∀ a, LowersFlag (A a) F := by
  classical
  intro a i
  let Missing (m : ℕ) : Prop := ¬ F.step i.succ ≤ loweringSpace A m
  have hfail : Missing n := fun h => by
    rw [hW] at h
    exact (F.step_covBy i).lt.not_ge (h.trans bot_le)
  have hex : ∃ m, Missing m := ⟨n, hfail⟩
  let m := Nat.find hex
  have hm : Missing m := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex hfail
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hz => hm (by rw [hz]; exact le_top)
  have hprev : F.step i.succ ≤ loweringSpace A (m - 1) := by
    by_contra hn
    exact (Nat.find_min hex (by show m - 1 < m; omega)) hn
  obtain ⟨j, hj⟩ := hF ⟨(⟨m, Nat.lt_succ_of_le hmn⟩ : Fin (n + 1)), rfl⟩
  change F.step j = loweringSpace A m at hj
  have hji : j < i.succ := lt_of_not_ge fun h => hm (by
    rw [← hj]
    exact F.step_mono h)
  have hle : j ≤ i.castSucc := by
    change j.val ≤ i.val
    have hc : j.val < i.val + 1 := hji
    omega
  have himage : (loweringSpace A (m - 1)).map (A a) ≤ loweringSpace A (m - 1 + 1) :=
    le_iSup (fun a => (loweringSpace A (m - 1)).map (A a)) a
  rw [Nat.sub_add_cancel hmpos] at himage
  apply (Submodule.map_mono hprev).trans (himage.trans ?_)
  rw [← hj]
  exact F.step_mono hle

/-- A family whose products of length the ambient dimension vanish lowers a common flag. -/
theorem exists_flag_of_zero_products (A : ι → Module.End K V)
    (h : ∀ w : List ι, w.length = n → (w.map A).prod = 0) :
    ∃ F : CompleteFlag K n, ∀ a, LowersFlag (A a) F := by
  have hk := loweringSpace_le_ker A n 1 (fun w hw => by rw [one_mul, h w hw])
  have hW : loweringSpace A n = ⊥ := le_bot_iff.mp fun _ hx =>
    by simpa only [Submodule.mem_bot, one_apply_eq_self] using LinearMap.mem_ker.mp (hk hx)
  have hchain : IsChain (· ≤ ·) (Set.range fun i : Fin (n + 1) => loweringSpace A i) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases le_total i j with h | h
    · exact Or.inr (loweringSpace_antitone A (show i.val ≤ j.val from h))
    · exact Or.inl (loweringSpace_antitone A (show j.val ≤ i.val from h))
  obtain ⟨F, hF⟩ := exists_completeFlag_of_chain hchain
  exact ⟨F, lowers_of_refines A F hW hF⟩

private theorem lowersFlag_stepNat {A : Module.End K V} {F : CompleteFlag K n}
    (h : LowersFlag A F) (i : ℕ) : (F.stepNat (i + 1)).map A ≤ F.stepNat i := by
  by_cases hi : i < n
  · rw [F.stepNat_of_le (i + 1) (Nat.succ_le_of_lt hi), F.stepNat_of_le i hi.le]
    exact h ⟨i, hi⟩
  · rw [F.stepNat_of_ge i (Nat.le_of_not_gt hi)]
    exact le_top

private theorem lowersFlag_prod (A : ι → Module.End K V) (F : CompleteFlag K n)
    (hA : ∀ a, LowersFlag (A a) F) (w : List ι) (i : ℕ) :
    (F.stepNat (i + w.length)).map (w.map A).prod ≤ F.stepNat i := by
  induction w generalizing i with
  | nil =>
    change (F.stepNat i).map LinearMap.id ≤ F.stepNat i
    rw [Submodule.map_id]
  | cons a w ih =>
    have hadd : i + (w.length + 1) = i + 1 + w.length := by omega
    simp only [List.length_cons, List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
      hadd, Submodule.map_comp]
    exact (Submodule.map_mono (ih (i + 1))).trans (lowersFlag_stepNat (hA a) i)

/-- A family lowering a common complete flag has zero products of length the dimension. -/
theorem zero_products_of_lowersFlag (A : ι → Module.End K V) (F : CompleteFlag K n)
    (hA : ∀ a, LowersFlag (A a) F) (w : List ι) (hw : w.length = n) :
    (w.map A).prod = 0 := by
  have h := lowersFlag_prod A F hA w 0
  rw [zero_add, hw, F.stepNat_of_ge n le_rfl] at h
  rw [← LinearMap.range_eq_map] at h
  have hzero : F.stepNat 0 = ⊥ := F.stepNat_fin 0 |>.trans F.step_zero
  exact LinearMap.range_eq_bot.mp (le_bot_iff.mp (hzero ▸ h))

/-- Length-dimension products vanish exactly when the family lowers a common complete flag. -/
theorem exists_flag_iff_zero_products (A : ι → Module.End K V) :
    (∃ F : CompleteFlag K n, ∀ a, LowersFlag (A a) F) ↔
      ∀ w : List ι, w.length = n → (w.map A).prod = 0 :=
  ⟨fun ⟨F, h⟩ => zero_products_of_lowersFlag A F h, exists_flag_of_zero_products A⟩

end Counting
