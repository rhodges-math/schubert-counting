module

public import SchubertCounting.ReductiveGroups.Roots.Coxeter.BruhatSubword
public import SchubertCounting.ReductiveGroups.Roots.Coxeter.PresentationWordPropertyLength
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.GroupTheory.Coxeter.Length

/-! # Root-subword and Coxeter Bruhat order

The comparison is stated apart from the parabolic order, so that the root library does
not depend on flag varieties.
-/

@[expose] public section

noncomputable section
namespace SchubertGeometry
open ReductiveGroups
universe u v w x
variable {ι : Type u} {K : Type v} {M : Type w} {N : Type x}
  [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Ordinary root subword order agrees with the Coxeter Bruhat order. -/
theorem weyl_bruhat_iff (b : P.Base) (u v : P.weylGroup) :
    WeylBruhatLE b u v ↔ (weylCoxeterSystem b).BruhatLE u v := by
  constructor
  · rintro ⟨l, k, hk, hprod, hkprod, hred, _⟩
    have h := (weylCoxeterSystem b).bruhatLE_wordProd_of_sublist
      ((weylCoxeterSystem_isReduced_iff b l).mpr hred) hk
    simpa only [weylCoxeterSystem_wordProd, hprod, hkprod] using h
  · intro h
    obtain ⟨l, hred, hprod⟩ := (weylCoxeterSystem b).exists_isReduced v
    have hwhole : (weylCoxeterSystem b).BruhatLE u ((weylCoxeterSystem b).wordProd l) := by
      rwa [← hprod]
    obtain ⟨k, hk, hkprod⟩ :=
      ((weylCoxeterSystem b).bruhatLE_iff_exists_sublist_wordProd_eq hred).mp hwhole
    have hprod' : simpleWeylWord b l = v := by
      simpa only [weylCoxeterSystem_wordProd] using hprod.symm
    have hkprod' : simpleWeylWord b k = u := by
      simpa only [weylCoxeterSystem_wordProd] using hkprod
    have hsub := weylBruhatLE_of_sublist b ((weylCoxeterSystem_isReduced_iff b l).mp hred) hk
    simpa only [hprod', hkprod'] using hsub

end SchubertGeometry
