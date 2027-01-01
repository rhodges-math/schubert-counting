module

public import SchubertCounting.Paper.CountingValueLatticeCharacters

/-! # The torsor action of the ramification quotient's characters -/

@[expose] public section

namespace Counting.Label

variable {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d} {V : Type*}
  [AddCommGroup V] [Module ℚ V] {k : Type*} [Field k]

private def pullbackCharacters {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddChar B kˣ ≃* AddChar A kˣ where
  toFun χ := χ.compAddMonoidHom e.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv χ := by
    apply DFunLike.ext
    intro b
    exact congrArg χ (e.apply_symm_apply b)
  right_inv χ := by
    apply DFunLike.ext
    intro a
    exact congrArg χ (e.symm_apply_apply a)
  map_mul' _ _ := rfl

/-- The class of a parameter value in the ramification quotient. -/
noncomputable def parameterValueClass (z : Equiv.Perm (Fin n)) (L : Label n d)
    (ω : LowerPos n → V) (W : Fin d → V) (i : Fin d) :
    let P := AddSubgroup.closure (Set.range (anchorParamValues z L ω W))
    P ⧸ (AddSubgroup.closure (Set.range ω)).comap P.subtype :=
  QuotientAddGroup.mk (parameterLatticeMap z L ω W (Pi.single i 1))

/-- The character group of the ramification quotient acts freely and transitively
whenever residue reduction identifies the label fiber with the homogeneous torus roots. -/
theorem exists_valueCharacterAction (hL : L.IsLabel z) (ω : LowerPos n → V) (W : Fin d → V)
    (hω : LinearIndependent ℚ ω)
    (hrow : ∀ e, ω e - ω (L.anchor e) = ∑ i, L.row e i • W i)
    {Ω : Type*} (e : Ω ≃ ExponentKernel L k) (base : Ω) (ratio : Ω → Ω → Fin d → kˣ)
    (hre : ∀ r, (e r : Fin d → kˣ) = ratio base r)
    (hmul : ∀ q r, ratio base q * ratio q r = ratio base r) :
    let P := AddSubgroup.closure (Set.range (anchorParamValues z L ω W))
    let Q := (AddSubgroup.closure (Set.range ω)).comap P.subtype
    let Characters := AddChar (P ⧸ Q) kˣ
    ∃ act : MulAction Characters Ω,
      (∀ q, Function.Bijective fun χ => act.smul χ q) ∧
      ∀ χ q i, ratio q (act.smul χ q) i = χ (parameterValueClass z L ω W i) := by
  intro P Q Characters
  obtain ⟨quotientEquiv, he⟩ := exists_valueQuotientEquiv hL ω W hω hrow
  let ec : Characters ≃* ExponentCharacters L k := pullbackCharacters quotientEquiv
  let act := exponentCharacterAction e
  let act' : MulAction Characters Ω :=
    { smul := fun χ q => act.smul (ec χ) q
      one_smul := fun q => by
        change act.smul (ec 1) q = q
        rw [map_one]
        exact act.one_smul q
      mul_smul := fun χ ψ q => by
        change act.smul (ec (χ * ψ)) q = act.smul (ec χ) (act.smul (ec ψ) q)
        rw [map_mul]
        exact act.mul_smul (ec χ) (ec ψ) q }
  refine ⟨act', fun q => (exponentCharacter_orbit_bijective e q).comp ec.bijective, ?_⟩
  intro χ q i
  have h := congrFun (exponentCharacterAction_ratio e base ratio hre hmul (ec χ) q) i
  change ratio q (act.smul (ec χ) q) i = χ (parameterValueClass z L ω W i)
  refine h.trans ?_
  change χ (quotientEquiv (QuotientAddGroup.mk (Pi.single i 1))) = _
  rw [he]
  rfl

end Counting.Label
