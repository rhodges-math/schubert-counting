module

public import SchubertCounting.SeriesFields.TowerIntegers
public import SchubertCounting.SeriesFields.PowerSeriesHensel

/-!
# Lifting residue solutions to the valuation ring of `𝔽`

This is the lifting property of the iterated Puiseux fields: for a square polynomial system over the
valuation ring of `IterPuiseux n`, each solution over the residue field `ℂ` at which the Jacobian is
invertible lifts uniquely to a solution in the valuation ring. The proof is by induction on the
variables: reduce at the outer exponent and lift the residue solution in the inner
variables; then clear a common denominator of the outer exponents and lift in the resulting
power series ring; uniqueness in every larger such ring gives uniqueness in the union.
-/

@[expose] public section

namespace SeriesFields

namespace IterPuiseux

open MvPolynomial

section Ram

variable (n : ℕ)

/-- The ramified power series map `IterPuiseux n⟦t⟧ → IterPuiseux (n + 1)`, `t ↦ s^{1/b}`. -/
noncomputable def ramIter (b : ℕ+) : PowerSeries (IterPuiseux n) →+* IterPuiseux (n + 1) :=
  (equivSucc n).symm.toRingHom.comp (ramPuiseux (IterPuiseux n) b)

/-- The ramified power series map, as Hahn series. -/
theorem toHahn_ramIter (b : ℕ+) (p : PowerSeries (IterPuiseux n)) :
    toHahn n (ramIter n b p) = ramPS (IterPuiseux n) b p := rfl

/-- The ramified power series map is injective. -/
theorem ramIter_injective (b : ℕ+) : Function.Injective (ramIter n b) := fun p q h =>
  ramPS_injective _ b (by rw [← toHahn_ramIter, ← toHahn_ramIter, h])

/-- A ramified power series with integral constant term is integral. -/
theorem ramIter_mem_integers (b : ℕ+) (p : PowerSeries (IterPuiseux n))
    (hp : PowerSeries.constantCoeff p ∈ integers n) : ramIter n b p ∈ integers (n + 1) := by
  refine ⟨?_, ?_⟩
  · rw [toHahn_ramIter, HahnSeries.le_orderTop_iff_forall]
    intro q hq
    exact coeff_ramPS_of_neg _ b p (by exact_mod_cast hq)
  · rwa [toHahn_ramIter, coeff_ramPS_zero]

/-- Series in the image of `ramPS` come from `IterPuiseux n⟦t⟧`. -/
theorem exists_ramIter_eq (b : ℕ+) {f : IterPuiseux (n + 1)}
    (hf : toHahn n f ∈ (ramPS (IterPuiseux n) b).range) : ∃ p, ramIter n b p = f := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, toHahn_injective n (by rw [toHahn_ramIter, hp])⟩

/-- Integral elements have no negative outer exponents. -/
theorem toHahn_nonneg {f : IterPuiseux (n + 1)} (hf : f ∈ integers (n + 1)) :
    ∀ q < 0, (toHahn n f).coeff q = 0 := fun _ hq =>
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hq).trans_le hf.1)

end Ram

variable {σ : Type*}

/-- Evaluation commutes with ring homomorphisms (restated for systems). -/
private theorem eval_map_hom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : σ → A) (P : MvPolynomial σ A) : eval (φ ∘ x) (map φ P) = φ (eval x P) :=
  (hom_eval_eq φ x P).symm

variable [Fintype σ] [DecidableEq σ]

/-- The lift in one ramified power series ring: for a common denominator `b` of the outer
exponents of the coefficients, solutions whose outer exponents have denominator `b` and whose
reduction is a given Jacobian-invertible solution `y` of the reduced system exist and are
unique. -/
private theorem lift_ramified (n : ℕ) (F : σ → MvPolynomial σ (integers (n + 1)))
    (y : σ → integers n) (hy : ∀ i, eval y ((F i).map (reduce n)) = 0)
    (hJ : (jacobianAt (fun i => (F i).map (reduce n)) y).det ≠ 0) (b : ℕ+)
    (hb : ∀ i m, toHahn n ((F i).coeff m) ∈ (ramPS (IterPuiseux n) b).range) :
    (∃ x : σ → integers (n + 1), (∀ i, toHahn n (x i) ∈ (ramPS (IterPuiseux n) b).range) ∧
      (∀ i, reduce n (x i) = y i) ∧ ∀ i, eval x (F i) = 0) ∧
    ∀ x z : σ → integers (n + 1), (∀ i, toHahn n (x i) ∈ (ramPS (IterPuiseux n) b).range) →
      (∀ i, toHahn n (z i) ∈ (ramPS (IterPuiseux n) b).range) → (∀ i, reduce n (x i) = y i) →
      (∀ i, reduce n (z i) = y i) → (∀ i, eval x (F i) = 0) → (∀ i, eval z (F i) = 0) →
      x = z := by
  set K := IterPuiseux n
  set ψ := ramIter n b
  set ι := (integers (n + 1)).subtype
  -- the system over `K⟦t⟧`
  have hlift : ∀ i, ∃ P : MvPolynomial σ (PowerSeries K), P.map ψ = (F i).map ι := by
    intro i
    have : (F i).map ι ∈ Set.range (map ψ) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      rw [coeff_map]
      obtain ⟨p, hp⟩ := exists_ramIter_eq n b (hb i m)
      exact ⟨p, hp⟩
    exact this
  choose F' hF' using hlift
  have hcc : ∀ p : PowerSeries K, PowerSeries.constantCoeff p = (toHahn n (ψ p)).coeff 0 :=
    fun p => by rw [toHahn_ramIter, coeff_ramPS_zero]
  -- its reduction is the reduced system
  have hres : ∀ i, residueSystem F' i = ((F i).map (reduce n)).map (integers n).subtype := by
    intro i
    ext m
    rw [residueSystem, coeff_map, coeff_map, coeff_map, hcc]
    have := congrArg (fun P => P.coeff m) (hF' i)
    rw [coeff_map, coeff_map] at this
    rw [this]; rfl
  set y' : σ → K := fun i => (y i : K)
  have h0 : ∀ i, eval y' (residueSystem F' i) = 0 := by
    intro i
    rw [hres, show y' = (integers n).subtype ∘ y from rfl, eval_map_hom, hy, map_zero]
  have hJ' : IsUnit (jacobianAt (residueSystem F') y').det := by
    have e : jacobianAt (residueSystem F') y' =
        ((integers n).subtype).mapMatrix (jacobianAt (fun i => (F i).map (reduce n)) y) := by
      ext i j
      rw [jacobianAt_apply, hres, pderiv_map, show y' = (integers n).subtype ∘ y from rfl,
        eval_map_hom]
      rfl
    rw [e, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 fun h => hJ (Subtype.ext h)
  obtain ⟨x', ⟨hx'0, hx'F⟩, hx'u⟩ := existsUnique_powerSeries_zero F' y' h0 hJ'
  -- transport of solutions between `K⟦t⟧` and `IterPuiseux (n + 1)`
  have hsol : ∀ (w : σ → PowerSeries K) (x : σ → integers (n + 1)), (∀ i, ψ (w i) = x i) →
      ((∀ i, eval x (F i) = 0) ↔ ∀ i, eval w (F' i) = 0) := by
    intro w x hw
    refine forall_congr' fun i => ?_
    have : ι (eval x (F i)) = ψ (eval w (F' i)) := by
      rw [← eval_map_hom, ← eval_map_hom, hF' i,
        show ι ∘ x = ψ ∘ w from funext fun j => (hw j).symm]
    constructor
    · intro h; apply ramIter_injective n b; rw [← this, h, map_zero, map_zero]
    · intro h
      apply Subtype.val_injective
      change ι (eval x (F i)) = ι 0
      rw [this, h, map_zero, map_zero]
  have hred : ∀ (w : σ → PowerSeries K) (x : σ → integers (n + 1)), (∀ i, ψ (w i) = x i) →
      ((∀ i, reduce n (x i) = y i) ↔ ∀ i, PowerSeries.constantCoeff (w i) = y' i) := by
    intro w x hw
    refine forall_congr' fun i => ?_
    rw [hcc, hw i, ← coe_reduce, Subtype.ext_iff]
  refine ⟨?_, ?_⟩
  · have hmem : ∀ i, ψ (x' i) ∈ integers (n + 1) := fun i =>
      ramIter_mem_integers n b _ (by rw [hx'0 i]; exact (y i).2)
    let x : σ → integers (n + 1) := fun i => ⟨ψ (x' i), hmem i⟩
    refine ⟨x, fun i => ⟨x' i, rfl⟩, (hred x' x fun _ => rfl).2 hx'0,
      (hsol x' x fun _ => rfl).2 hx'F⟩
  · intro x z hxb hzb hxr hzr hxF hzF
    choose wx hwx using fun i => exists_ramIter_eq n b (hxb i)
    choose wz hwz using fun i => exists_ramIter_eq n b (hzb i)
    have ex := hx'u wx ⟨(hred wx x hwx).1 hxr, (hsol wx x hwx).1 hxF⟩
    have ez := hx'u wz ⟨(hred wz z hwz).1 hzr, (hsol wz z hwz).1 hzF⟩
    funext i
    apply Subtype.ext
    rw [← hwx i, ← hwz i, ex, ez]

/-- **Lifting over the valuation ring of `𝔽`**. For a square system of
polynomials over the valuation ring of `IterPuiseux n`, each solution over the residue field `ℂ`
with invertible Jacobian lifts uniquely to a solution in the valuation ring. -/
theorem existsUnique_lift : ∀ (n : ℕ) (F : σ → MvPolynomial σ (integers n)) (x₀ : σ → ℂ),
    (∀ i, eval x₀ ((F i).map (residue n)) = 0) →
    IsUnit (jacobianAt (fun i => (F i).map (residue n)) x₀).det →
    ∃! x : σ → integers n, (∀ i, residue n (x i) = x₀ i) ∧ ∀ i, eval x (F i) = 0
  | 0, F, x₀, h0, _ => by
    have hinj : Function.Injective (residue 0) := fun a b h => Subtype.ext h
    refine ⟨fun i => ⟨equivZero.symm (x₀ i), Subring.mem_top _⟩,
      ⟨fun i => rfl, fun i => hinj ?_⟩, ?_⟩
    · rw [map_zero, ← eval_map_hom]
      exact h0 i
    · rintro x ⟨hx, -⟩
      funext i
      exact hinj (hx i)
  | n + 1, F, x₀, h0, hJ => by
    set G := fun i => (F i).map (reduce n)
    have hG : (fun i => (G i).map (residue n)) = fun i => (F i).map (residue (n + 1)) := by
      funext i; simp only [G, map_map]; rfl
    obtain ⟨y, ⟨hyr, hyG⟩, hyu⟩ := existsUnique_lift n G x₀
      (fun i => by rw [congrFun hG i]; exact h0 i) (by rw [hG]; exact hJ)
    have hry : residue n ∘ y = x₀ := funext hyr
    have hJy : (jacobianAt G y).det ≠ 0 := by
      intro h
      have e : residue n (jacobianAt G y).det =
          (jacobianAt (fun i => (F i).map (residue (n + 1))) x₀).det := by
        rw [RingHom.map_det, ← hG]
        congr 1
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacobianAt_apply, jacobianAt_apply,
          hom_eval_eq, ← pderiv_map, hry]
      rw [h, map_zero] at e
      exact hJ.ne_zero e.symm
    obtain ⟨b₀, hb₀⟩ : ∃ b : ℕ+, ∀ i m,
        toHahn n ((F i).coeff m) ∈ (ramPS (IterPuiseux n) b).range := by
      obtain ⟨b, hb⟩ := exists_forall_mem_range_ramPS (IterPuiseux n)
        (fun p : Σ i, (F i).support => toHahn n ((F p.1).coeff p.2))
        (fun _ => toHahn_mem_puiseux _ _) (fun p => toHahn_nonneg n ((F p.1).coeff p.2).2)
      refine ⟨b, fun i m => ?_⟩
      by_cases hm : m ∈ (F i).support
      · exact hb ⟨i, m, hm⟩
      · rw [notMem_support_iff.1 hm]
        exact ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, map_zero]⟩
    obtain ⟨⟨x, hxb, hxr, hxF⟩, -⟩ := lift_ramified n F y hyG hJy b₀ hb₀
    refine ⟨x, ⟨fun i => by rw [residue_succ, hxr i, hyr i], hxF⟩, ?_⟩
    rintro z ⟨hzr, hzF⟩
    have hzG : ∀ i, eval (fun i => reduce n (z i)) (G i) = 0 := fun i => by
      have := eval_map_hom (reduce n) z (F i)
      rw [hzF i, map_zero] at this
      exact this
    have hzy : (fun i => reduce n (z i)) = y :=
      hyu _ ⟨fun i => (residue_succ n (z i)).symm.trans (hzr i), hzG⟩
    obtain ⟨b₁, hb₁⟩ := exists_forall_mem_range_ramPS (IterPuiseux n) (fun i => toHahn n (z i))
      (fun i => toHahn_mem_puiseux _ _) (fun i => toHahn_nonneg n (z i).2)
    have hU := (lift_ramified n F y hyG hJy (b₀ * b₁)
      fun i m => mem_range_ramPS_of_dvd _ (dvd_mul_right _ _) (hb₀ i m)).2
    exact (hU x z (fun i => mem_range_ramPS_of_dvd _ (dvd_mul_right _ _) (hxb i))
      (fun i => mem_range_ramPS_of_dvd _ (dvd_mul_left _ _) (hb₁ i)) hxr
      (fun i => congrFun hzy i) hxF hzF).symm

/-- **Lifting for rational equations**. For equations
`Pᵢ / Qᵢ = 0` whose denominators `Qᵢ` are units at the residue solution, clearing denominators
reduces to the numerators: a residue zero of the numerators with invertible Jacobian lifts uniquely,
and the denominators do not vanish at the lift. -/
theorem existsUnique_lift_div (n : ℕ) (P Q : σ → MvPolynomial σ (integers n)) (x₀ : σ → ℂ)
    (h0 : ∀ i, eval x₀ ((P i).map (residue n)) = 0)
    (hQ : ∀ i, eval x₀ ((Q i).map (residue n)) ≠ 0)
    (hJ : IsUnit (jacobianAt (fun i => (P i).map (residue n)) x₀).det) :
    ∃! x : σ → integers n, (∀ i, residue n (x i) = x₀ i) ∧
      ∀ i, (eval x (Q i) : IterPuiseux n) ≠ 0 ∧
        (eval x (P i) : IterPuiseux n) / (eval x (Q i) : IterPuiseux n) = 0 := by
  have hQne : ∀ x : σ → integers n, (∀ i, residue n (x i) = x₀ i) →
      ∀ i, (eval x (Q i) : IterPuiseux n) ≠ 0 := by
    intro x hx i h
    have e := eval_map_hom (residue n) x (Q i)
    rw [show residue n ∘ x = x₀ from funext hx, show eval x (Q i) = 0 from Subtype.ext h,
      map_zero] at e
    exact hQ i e
  obtain ⟨x, ⟨hxr, hxP⟩, hxu⟩ := existsUnique_lift n P x₀ h0 hJ
  refine ⟨x, ⟨hxr, fun i => ⟨hQne x hxr i, by rw [hxP i]; simp⟩⟩, ?_⟩
  rintro z ⟨hzr, hzPQ⟩
  refine hxu z ⟨hzr, fun i => Subtype.ext ?_⟩
  have := (hzPQ i).2
  rw [div_eq_zero_iff] at this
  exact this.resolve_right (hzPQ i).1

end IterPuiseux

end SeriesFields
