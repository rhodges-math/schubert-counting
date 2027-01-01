module

public import SchubertCounting.SkewFields.ProductFilter

/-! # Free cancellation of two reduced words

In a product of group elements a suffix of the first reduced word may cancel a prefix of the
second. For reduced words `X`, `Y` there are words `u, h, v` with `X = u h`,
`Y = h⁻¹ v` and `u v` reduced (`SkewFields.exists_cancel`), where `h⁻¹` reverses the word and
inverts its letters (`FreeGroup.invRev`). The decomposition with `u v` equal to a given word is
unique (`SkewFields.eq_of_cancel`).
-/

@[expose] public section

namespace SkewFields

open FreeGroup

variable {ι : Type*}

/-- Reduced words with the same element of the free group are equal. -/
theorem eq_of_mk_eq_mk [DecidableEq ι] {X Y : Word ι} (hX : IsReduced X) (hY : IsReduced Y)
    (h : mk X = mk Y) : X = Y := by
  have := congrArg toWord h
  rwa [toWord_mk, toWord_mk, hX.reduce_eq, hY.reduce_eq] at this

/-- The inverse of a reduced word is reduced. -/
theorem isReduced_invRev [DecidableEq ι] {X : Word ι} (h : IsReduced X) :
    IsReduced (invRev X) := by
  have := (mk X)⁻¹.isReduced_toWord
  rwa [toWord_inv, toWord_mk, h.reduce_eq] at this

/-- Free cancellation: reduced words `X`, `Y` are `X = u h` and `Y = h⁻¹ v` with `u v`
reduced. -/
theorem exists_cancel : ∀ (Y X : Word ι), IsReduced X → IsReduced Y →
    ∃ u h v, X = u ++ h ∧ Y = invRev h ++ v ∧ IsReduced (u ++ v)
  | [], X, hX, _ => ⟨X, [], [], by simp, by simp [invRev], by simpa using hX⟩
  | m :: Y', X, hX, hY => by
    by_cases hl : X.getLast? = some (letterInv m)
    · obtain ⟨X', hX'⟩ := List.getLast?_eq_some_iff.mp hl
      have hX'r : IsReduced X' := hX.infix (by rw [hX']; exact List.infix_append [] X' _)
      have hY'r : IsReduced Y' := hY.infix (List.suffix_cons m Y').isInfix
      obtain ⟨u, h, v, h1, h2, h3⟩ := exists_cancel Y' X' hX'r hY'r
      refine ⟨u, h ++ [letterInv m], v, by rw [hX', h1, List.append_assoc], ?_, h3⟩
      rw [invRev_append, LinRep.invRev_singleton, letterInv_letterInv, h2]
      rfl
    · refine ⟨X, [], m :: Y', by simp, by simp [invRev], ?_⟩
      unfold FreeGroup.IsReduced
      rw [List.isChain_append]
      refine ⟨hX, hY, fun x hx y hy => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      intro h1
      by_contra h2
      apply hl
      rw [hx]
      congr 1
      refine Prod.ext h1 ?_
      simp only [letterInv]
      revert h2
      cases x.2 <;> cases m.2 <;> simp

/-- Uniqueness of the cancellation with a given product `u v = w`. -/
theorem eq_of_cancel {u v h u' v' h' w : Word ι} (huv : u ++ v = w) (huv' : u' ++ v' = w)
    (h₁ : u ++ h = u' ++ h') (h₂ : invRev h ++ v = invRev h' ++ v') :
    u = u' ∧ v = v' ∧ h = h' := by
  have l₁ := congrArg List.length h₁
  have l₂ := congrArg List.length h₂
  have l₃ := congrArg List.length (huv.trans huv'.symm)
  simp only [List.length_append, invRev, List.length_reverse, List.length_map] at l₁ l₂ l₃
  have hu : u.length = u'.length := by omega
  obtain ⟨rfl, rfl⟩ := List.append_inj (huv.trans huv'.symm) hu
  exact ⟨rfl, rfl, List.append_cancel_left h₁⟩

end SkewFields
