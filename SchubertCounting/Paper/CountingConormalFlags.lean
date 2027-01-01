module

public import Mathlib.Order.Zorn
public import SchubertCounting.FlagVarieties.Foundations.Flags.Field

/-! # Refining chains of subspaces to complete flags -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [DivisionRing K] {n : ℕ}

private theorem flag_has_rank (S : Flag (Submodule K (CoordinateSpace K n))) :
    ∀ k ≤ n, ∃ P ∈ S, Module.finrank K P = k := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨⊥, S.bot_mem, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨P, hP, hdimP⟩ := ih (Nat.le_of_succ_le hk)
    have htop : P < ⊤ := lt_of_le_of_ne le_top fun he => by
      have hn : Module.finrank K P = n := by
        rw [he]
        simp [CoordinateSpace]
      omega
    let Ranks (t : ℕ) : Prop :=
      ∃ Q ∈ S, Module.finrank K Q = t ∧ P < Q
    have hRank : ∃ t, Ranks t :=
      ⟨n, ⊤, S.top_mem, by simp [CoordinateSpace], htop⟩
    obtain ⟨Q, hQ, hdimQ, hPQ⟩ := Nat.find_spec hRank
    obtain ⟨x, hxQ, hxP⟩ : ∃ x, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact (not_le_of_gt hPQ) (fun x hx => h x hx)
    let U := P ⊔ K ∙ x
    have hPU : P ≤ U := le_sup_left
    have hUQ : U ≤ Q := sup_le hPQ.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxQ)
    have hdimU : Module.finrank K U = k + 1 := by
      rw [show U = P ⊔ K ∙ x from rfl, Submodule.finrank_sup_span_singleton hxP, hdimP]
    refine ⟨U, Flag.mem_iff_forall_le_or_ge.mpr ?_, hdimU⟩
    intro V hV
    rcases S.le_or_le hP hV with hPV | hVP
    · by_cases hEq : P = V
      · exact Or.inr ((le_of_eq hEq.symm).trans hPU)
      · have hmin := Nat.find_min' hRank ⟨V, hV, rfl, lt_of_le_of_ne hPV hEq⟩
        rcases S.le_or_le hQ hV with hQV | hVQ
        · exact Or.inl (hUQ.trans hQV)
        · have hEq' : V = Q := Submodule.eq_of_le_of_finrank_le hVQ (hdimQ ▸ hmin)
          exact Or.inl (hUQ.trans (le_of_eq hEq'.symm))
    · exact Or.inr (hVP.trans hPU)

/-- Any chain of subspaces of a coordinate vector space is contained in a complete flag. -/
theorem exists_completeFlag_of_chain {C : Set (Submodule K (CoordinateSpace K n))}
    (hC : IsChain (· ≤ ·) C) :
    ∃ F : CompleteFlag K n, C ⊆ Set.range F.step := by
  classical
  obtain ⟨S, hCS⟩ := hC.exists_subset_flag
  choose P hP hdim using fun i : Fin (n + 1) => flag_has_rank S i (Nat.le_of_lt_succ i.isLt)
  have hmono : Monotone P := by
    intro i j hij
    rcases S.le_or_le (hP i) (hP j) with h | h
    · exact h
    · exact le_of_eq (Submodule.eq_of_le_of_finrank_le h
        (by simpa only [hdim] using (show i.val ≤ j.val from hij))).symm
  let F : CompleteFlag K n :=
    { step := P
      step_zero := (Submodule.eq_of_le_of_finrank_le bot_le (by simp [hdim])).symm
      step_last := Submodule.eq_of_le_of_finrank_le le_top (by simp [hdim, CoordinateSpace])
      step_covBy := fun i => by
        have hle := hmono (Fin.castSucc_le_succ i)
        have hlt : P i.castSucc < P i.succ := lt_of_le_of_ne hle fun he => by
          have h := congrArg (fun Q : Submodule K (CoordinateSpace K n) => Module.finrank K Q) he
          simp [hdim] at h
        refine ⟨hlt, fun Q hIQ hQJ => ?_⟩
        have ha := Submodule.finrank_lt_finrank_of_lt hIQ
        have hb := Submodule.finrank_lt_finrank_of_lt hQJ
        simp only [hdim, Fin.val_castSucc, Fin.val_succ] at ha hb
        omega }
  refine ⟨F, fun U hU => ?_⟩
  let i : Fin (n + 1) := ⟨Module.finrank K U, Nat.lt_succ_of_le (by
    simpa [CoordinateSpace] using U.finrank_le)⟩
  refine ⟨i, ?_⟩
  change P i = U
  rcases S.le_or_le (hP i) (hCS hU) with h | h
  · exact Submodule.eq_of_le_of_finrank_le h (by rw [hdim])
  · exact (Submodule.eq_of_le_of_finrank_le h (by rw [hdim])).symm

end Counting
