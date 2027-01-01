module

public import SchubertCounting.Paper.CountingFixedJoinProductFactorAssembly
public import SchubertCounting.Paper.CountingFixedJoinProductXSection

/-! # The first-list contraction is recovered from the exact product tables -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s hX hY : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem passiveContracted_section {γ : Type}
    (base : Matrix (Fin hX × γ) (Fin hX × γ) (Laur E))
    (letters : ι → Matrix (Fin hX × γ) (Fin hX × γ) (Laur E))
    (sim : Matrix (Fin hX × γ) (Fin hX × γ) (Laur E)) (e : Fin hX)
    (a c : γ) (l : Option ι) :
    (passiveContracted base letters sim e l).submatrix (fun i => (i, a)) (fun j => (j, c)) =
      contractedCoeffs (base.submatrix (fun i => (i, a)) (fun j => (j, c)))
        (fun k => (letters k).submatrix (fun i => (i, a)) (fun j => (j, c)))
        (sim.submatrix (fun i => (i, a)) (fun j => (j, c))) e l := by
  refine Matrix.ext fun i j => ?_
  cases l with
  | some l => rfl
  | none =>
    rw [contractedCoeffs, ← Matrix.diagonal_single, Matrix.add_apply, Matrix.diagonal_mul]
    by_cases h : i = e
    · subst i
      simp [passiveContracted]
    · simp [passiveContracted, h]

private theorem productLaurPencil_swap_isUnit
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (h : IsUnit (productLaurPencil C TX TY eX eY (x, y))) :
    IsUnit (productLaurPencil (swapProductCoeffs C) TY TX eY eX (y, x)) := by
  let e := Equiv.prodCongr (Equiv.refl (Fin s)) (productSwapIndex (hX := hX) (hY := hY) x y)
  have he := h.map (Matrix.reindexRingEquiv (Laur E) e.symm)
  change IsUnit ((productLaurPencil C TX TY eX eY (x, y)).submatrix e e) at he
  rwa [productLaurPencil_swap] at he

/-- At a passive table point, the contracted pencil and its two ends are read from
the original product's base, individual, and simultaneous values. -/
theorem productXFactor_assembly
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (bit : Option ι → Bool)
    (J : (Matrix (Fin (s * y.size hY) × Fin hX) (Fin (s * y.size hY) × Fin hX) (Laur E))ˣ)
    (hJ : J.val = tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (optLetter TX))
    (hOld : ∀ z, IsUnit (productLaurPencil C TX TY eX eY (z, y))) :
    let C₀ := productYCoeffs (swapProductCoeffs C) TY eY y
    let u₀ := fun a : y.Index hY => productYEnd y a u
    let v₀ := fun c : y.Index hY => productYEnd y c v
    let F := fun a => leftSlice eX (repeatRow (u₀ a) * (J⁻¹).val)
    let Q := fun c => rightSlice eX ((J⁻¹).val * repeatCol (v₀ c))
    let O := productLaurOutput C TX TY eX eY u v
    let base := xLaurentBase O y
    (passiveFactorLeft F *
        tensMat (fun l => piScale ((bit l).toNat : ℤ) (C₀ l)) (joinPointTuple TX eX x) *
        passiveFactorRight Q =
      passiveJoinSystem base (xLaurentIndividual O y) (xLaurentSimultaneous O y) eX bit
        (joinPointTuple TX eX x)) ∧
    passiveFactorLeft (β := x.Index hX) F * passiveEndpointRight v₀ = repeatPassiveCol base eX ∧
    passiveEndpointLeft (β := x.Index hX) u₀ * passiveFactorRight Q = repeatPassiveRow base eX := by
  let C₀ := productYCoeffs (swapProductCoeffs C) TY eY y
  let u₀ := fun a : y.Index hY => productYEnd y a u
  let v₀ := fun c : y.Index hY => productYEnd y c v
  let F := fun a => leftSlice eX (repeatRow (u₀ a) * (J⁻¹).val)
  let Q := fun c => rightSlice eX ((J⁻¹).val * repeatCol (v₀ c))
  let O := productLaurOutput C TX TY eX eY u v
  let base := xLaurentBase O y
  let letters := xLaurentIndividual O y
  let sim := xLaurentSimultaneous O y
  have hOld' (z : JoinPoint ι) := productLaurPencil_swap_isUnit C TX TY eX eY z y (hOld z)
  have hSwap (z : JoinPoint ι) (i j : z.Index hX) (a c : y.Index hY) :
      productLaurOutput (swapProductCoeffs C) TY TX eY eX u v (y, z) (a, i) (c, j) =
        O (z, y) (i, a) (j, c) :=
    congrArg (fun M : Matrix (y.Index hY × z.Index hX) (y.Index hY × z.Index hX) (Laur E) =>
      M (a, i) (c, j)) (productLaurOutput_swap C TX TY eX eY z y u v (hOld z)).symm
  have hBase (a c : y.Index hY) :
      repeatRow (u₀ a) * (J⁻¹).val * repeatCol (v₀ c) =
        base.submatrix (fun i => (i, a)) (fun j => (j, c)) := by
    have hs := productYSection_output (swapProductCoeffs C) TY TX eY eX y .base u v a c J
        hJ (hOld' .base)
    exact hs.trans (Matrix.ext fun i j => hSwap .base i j a c)
  have hLetters (a c : y.Index hY) (l : ι) :
      upperOutput J (tensMat C₀ (individual (some l) eX : _ → Matrix (Fin hX) (Fin hX) E))
        (u₀ a) (v₀ c) = (letters l).submatrix (fun i => (i, a)) (fun j => (j, c)) := by
    have hs := productYIndividual_upper (swapProductCoeffs C) TY TX eY eX y u v a c J hJ l
        (hOld' (.individual l))
    exact hs.symm.trans (Matrix.ext fun i j => hSwap (.individual l) (Sum.inl i) (Sum.inr j) a c)
  have hSim (a c : y.Index hY) :
      upperOutput J (tensMat C₀ (simultaneous TX eX)) (u₀ a) (v₀ c) =
        sim.submatrix (fun i => (i, a)) (fun j => (j, c)) := by
    have hs := productYSimultaneous_upper (swapProductCoeffs C) TY TX eY eX y u v a c J hJ
        (hOld' .simultaneous)
    exact hs.symm.trans (Matrix.ext fun i j => hSwap .simultaneous (Sum.inl i) (Sum.inr j) a c)
  refine passiveFactor_assembly base letters sim eX C₀ bit (joinPointTuple TX eX x) u₀
      v₀ F Q ?_ ?_ ?_
  · intro a c l
    rw [passiveContracted_section, ← hBase a c, ← hSim a c]
    have hL := funext (hLetters a c)
    rw [← hL]
    exact (contractedCoeffs_eq C₀ TX J hJ (u₀ a) (v₀ c) eX l).symm
  · intro a c i
    have he := leftSlice_mul_col (repeatRow (u₀ a) * (J⁻¹).val) (v₀ c) eX
    rw [hBase a c] at he
    exact congrArg (fun M : Matrix (Fin hX) Unit (Laur E) => M i ()) he
  · intro a c j
    have he := row_mul_rightSlice (u₀ a) ((J⁻¹).val * repeatCol (v₀ c)) eX
    rw [← Matrix.mul_assoc, hBase a c] at he
    exact congrArg (fun M : Matrix Unit (Fin hX) (Laur E) => M () j) he

end Counting.FixedJoin
