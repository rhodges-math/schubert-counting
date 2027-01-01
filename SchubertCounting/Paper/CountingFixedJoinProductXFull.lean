module

public import SchubertCounting.Paper.CountingFixedJoinProductXFactor
public import SchubertCounting.Paper.CountingFixedJoinProductXDigit

/-! # Exact first-list product updates from the two specialized integral factors -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] [DecidableEq E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s hX hY N : ℕ}

omit [DecidableEq E] in
/-- The output in the first-list scalar system is the updated product output in its
original copy order. -/
theorem productXPassiveOutput
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (bit : Option ι → Bool)
    (A : (Matrix (Fin (s * y.size hY) × x.Index hX) (Fin (s * y.size hY) × x.Index hX) (Laur E))ˣ)
    (hA : A.val = tensMat (fun l => piScale ((bit l).toNat : ℤ)
      (productYCoeffs (swapProductCoeffs C) TY eY y l)) (joinPointTuple TX eX x))
    (hNew : IsUnit (productLaurPencil (productXBitCoeffs bit C) TX TY eX eY (x, y))) :
    passiveEndpointLeft (fun a => productYEnd y a u) * (A⁻¹).val *
      passiveEndpointRight (fun c => productYEnd y c v) =
      productLaurOutput (productXBitCoeffs bit C) TX TY eX eY u v (x, y) := by
  let D := productXBitCoeffs bit C
  let e := Equiv.prodCongr (Equiv.refl (Fin s)) (productSwapIndex (hX := hX) (hY := hY) x y)
  have hFull := hNew.map (Matrix.reindexRingEquiv (Laur E) e.symm)
  change IsUnit ((productLaurPencil D TX TY eX eY (x, y)).submatrix e e) at hFull
  rw [productLaurPencil_swap] at hFull
  have hA' : A.val =
      tensMat (productYCoeffs (swapProductCoeffs D) TY eY y) (joinPointTuple TX eX x) := by
    change A.val = tensMat (productYCoeffs (swapProductCoeffs (productXBitCoeffs bit C)) TY eY y)
      (joinPointTuple TX eX x)
    rw [swapProductCoeffs_productXBitCoeffs, productYCoeffs_bit]
    exact hA
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, c⟩ => ?_
  have hSpec := productYSection_output (swapProductCoeffs D) TY TX eY eX y x u v a c A hA' hFull
  have hSwap := productLaurOutput_swap D TX TY eX eY x y u v hNew
  change (repeatRow (productYEnd y a u) * (A⁻¹).val * repeatCol (productYEnd y c v) :
    Matrix (x.Index hX) (x.Index hX) (Laur E)) i j =
    productLaurOutput D TX TY eX eY u v (x, y) (i, a) (j, c)
  rw [hSpec]
  exact congrArg (fun M : Matrix (y.Index hY × x.Index hX) (y.Index hY × x.Index hX) (Laur E) =>
    M (a, i) (c, j)) hSwap.symm

omit [DecidableEq E] in
/-- The integral factors supply a solution and determine every solution's readback. -/
theorem productXReadbacks_of_integralFactors
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (bit : Option ι → Bool) (b : ℕ)
    (J : ∀ y : JoinPoint κ,
      (Matrix (Fin (s * y.size hY) × Fin hX) (Fin (s * y.size hY) × Fin hX) (Laur E))ˣ)
    (A : ∀ p : JoinPoint ι × JoinPoint κ, (Matrix
      (Fin (s * p.2.size hY) × p.1.Index hX) (Fin (s * p.2.size hY) × p.1.Index hX) (Laur E))ˣ)
    (hJ : ∀ y, (J y).val = tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (optLetter TX))
    (hA : ∀ p, (A p).val = tensMat (fun l => piScale ((bit l).toNat : ℤ)
      (productYCoeffs (swapProductCoeffs C) TY eY p.2 l)) (joinPointTuple TX eX p.1))
    (hOld : ∀ p, IsUnit (productLaurPencil C TX TY eX eY p))
    (hNew : ∀ p, IsUnit (productLaurPencil (productXBitCoeffs bit C) TX TY eX eY p))
    (hInt : ∀ p, IsIntMat (productLaurOutput C TX TY eX eY u v p))
    (hFactors : ∀ p : JoinPoint ι × JoinPoint κ,
      let u₀ := fun a => productYEnd p.2 a u
      let v₀ := fun c => productYEnd p.2 c v
      let F₀ := fun a => leftSlice eX (repeatRow (u₀ a) * ((J p.2)⁻¹).val)
      let Q₀ := fun c => rightSlice eX (((J p.2)⁻¹).val * repeatCol (v₀ c))
      let F := passiveFactorLeft (β := p.1.Index hX) F₀
      let Q := passiveFactorRight (β := p.1.Index hX) Q₀
      let U := passiveEndpointLeft (β := p.1.Index hX) u₀
      let V := passiveEndpointRight (β := p.1.Index hX) v₀
      ∃ (R : Matrix ((Fin hX × p.1.Index hX) × p.2.Index hY) (ProductJoinIndex hX hY p) (Laur E))
        (L : Matrix (ProductJoinIndex hX hY p) ((Fin hX × p.1.Index hX) × p.2.Index hY) (Laur E)),
        IsIntMat R ∧ IsIntMat L ∧ Q * R = piScale b (((A p)⁻¹).val * V) ∧
          L * F = piScale b (U * ((A p)⁻¹).val)) :
    ∀ p, FixedJoinReadback
      (xJoinWindows (productLaurentWindows N (productLaurOutput C TX TY eX eY u v)) p.2) eX b bit
      (passiveLift (joinPointTuple TX eX p.1))
      (Matrix.of fun a c => Matrix.of fun i j => truncColumns N
        (piScale (2 * (b : ℤ)) (productLaurOutput (productXBitCoeffs bit C) TX TY eX eY u v p))
          ((a.1, i), a.2) (c, j)) := by
  let O := productLaurOutput C TX TY eX eY u v
  let Z := productLaurOutput (productXBitCoeffs bit C) TX TY eX eY u v
  intro p
  let base := xLaurentBase O p.2
  let letters := xLaurentIndividual O p.2
  let sim := xLaurentSimultaneous O p.2
  have hAsm := productXFactor_assembly C TX TY eX eY p.1 p.2 u v bit
    (J p.2) (hJ p.2) (fun z => hOld (z, p.2))
  dsimp only at hAsm
  rw [← hA p] at hAsm
  obtain ⟨hL, hV, hU⟩ := hAsm
  obtain ⟨R, L, hR, hLInt, hRQ, hLF⟩ := hFactors p
  have hMidInt : IsIntMat (passiveJoinSystem base letters sim eX bit (joinPointTuple TX eX p.1)) :=
    passiveJoinSystem_integral base letters sim eX bit (joinPointTuple TX eX p.1)
      (hInt (.base, p.2))
      (fun l i j => hInt (.individual l, p.2) (Sum.inl i.1, i.2) (Sum.inr j.1, j.2))
      (fun i j => hInt (.simultaneous, p.2) (Sum.inl i.1, i.2) (Sum.inr j.1, j.2))
  have hRead := passiveJoin_congruence_of_factors (N := N) base letters sim eX b bit
    (joinPointTuple TX eX p.1) (A p) _ _ _ _ R L hRQ hLF hR hLInt hL hV hU (hL.symm ▸ hMidInt)
  have hOut := productXPassiveOutput C TX TY eX eY p.1 p.2 u v bit (A p) (hA p) (hNew p)
  dsimp only at hRead
  rw [hOut] at hRead
  exact passiveJoinReadback_of_congruence base letters sim eX b bit (joinPointTuple TX eX p.1)
    (piScale (2 * (b : ℤ)) (Z p)) (hInt (.base, p.2))
    (fun l i j => hInt (.individual l, p.2) (Sum.inl i.1, i.2) (Sum.inr j.1, j.2))
    (fun i j => hInt (.simultaneous, p.2) (Sum.inl i.1, i.2) (Sum.inr j.1, j.2)) hRead

end Counting.FixedJoin
