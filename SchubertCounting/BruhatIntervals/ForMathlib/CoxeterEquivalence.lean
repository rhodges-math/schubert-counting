import TauCeti.GroupTheory.Coxeter.Bruhat

/-! # Transport through an equivalence of simple generators -/

namespace CoxeterSystem

variable {S T W V : Type*} [Group W] [Group V]
  {M : CoxeterMatrix S} {N : CoxeterMatrix T}
  (cs : CoxeterSystem M W) (ds : CoxeterSystem N V)

/-- A homomorphism preserving the simple generators preserves evaluation of mapped words. -/
theorem wordProd_map_of_simple (f : W →* V) (index : S → T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (word : List S) :
    f (cs.wordProd word) = ds.wordProd (word.map index) := by
  induction word with
  | nil => simp only [wordProd_nil, map_one, List.map_nil]
  | cons i word ih =>
    rw [wordProd_cons, map_mul, hsimple, ih, List.map_cons, wordProd_cons]

/-- A homomorphism preserving simple generators cannot increase Coxeter length. -/
theorem length_le_of_simple (f : W →* V) (index : S → T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (w : W) :
    ds.length (f w) ≤ cs.length w := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced w
  rw [wordProd_map_of_simple cs ds f index hsimple]
  simpa only [List.length_map, ← hred.eq] using ds.length_wordProd_le (word.map index)

/-- A group isomorphism and simple-index equivalence preserve Coxeter length. -/
theorem length_eq_of_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (w : W) :
    ds.length (f w) = cs.length w := by
  have hback : ∀ j, f.symm (ds.simple j) = cs.simple (index.symm j) := by
    intro j
    apply f.injective
    rw [f.apply_symm_apply, hsimple, index.apply_symm_apply]
  have hupper : ds.length (f w) ≤ cs.length w :=
    length_le_of_simple cs ds f.toMonoidHom index hsimple w
  have hlower : cs.length (f.symm (f w)) ≤ ds.length (f w) :=
    length_le_of_simple ds cs f.symm.toMonoidHom index.symm hback (f w)
  exact le_antisymm hupper (by simpa only [f.symm_apply_apply] using hlower)

/-- A simple-generator equivalence preserves reducedness of mapped words. -/
theorem isReduced_map_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (word : List S) :
    ds.IsReduced (word.map index) ↔ cs.IsReduced word := by
  unfold IsReduced
  have hprod : f (cs.wordProd word) = ds.wordProd (word.map index) :=
    wordProd_map_of_simple cs ds f.toMonoidHom index hsimple word
  rw [← hprod,
    length_eq_of_simple_equiv cs ds f index hsimple, List.length_map]

/-- A simple-generator equivalence preserves the Bruhat orders. -/
theorem bruhatLE_simple_equiv (f : W ≃* V) (index : S ≃ T)
    (hsimple : ∀ i, f (cs.simple i) = ds.simple (index i)) (u w : W) :
    ds.BruhatLE (f u) (f w) ↔ cs.BruhatLE u w := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced w
  have hmapred := (isReduced_map_simple_equiv cs ds f index hsimple word).mpr hred
  have hmap : ∀ l : List S, f (cs.wordProd l) = ds.wordProd (l.map index) :=
    fun l => wordProd_map_of_simple cs ds f.toMonoidHom index hsimple l
  rw [hmap,
    ds.bruhatLE_iff_exists_sublist_wordProd_eq hmapred,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hred]
  constructor
  · rintro ⟨sub, hsub, hprod⟩
    refine ⟨sub.map index.symm, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using hsub.map index.symm
    · apply f.injective
      rw [hmap]
      have hcancel : (sub.map index.symm).map index = sub := by simp
      rw [hcancel]
      exact hprod
  · rintro ⟨sub, hsub, hprod⟩
    refine ⟨sub.map index, hsub.map index, ?_⟩
    exact (hmap sub).symm.trans (congrArg f hprod)

end CoxeterSystem
