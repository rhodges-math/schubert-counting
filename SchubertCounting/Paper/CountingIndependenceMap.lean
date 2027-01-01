module

public import SchubertCounting.Paper.CountingDifferentialPoint
public import SchubertCounting.Paper.CountingLabelSpace

/-!
# Points of the three charts under ring homomorphisms

A ring homomorphism `f : R →+* S` applied to every block carries a point of the three charts
(`ChartPoint`) over `R` to one over `S` (`ChartPoint.map`), since the products (2.25) commute with
it (`factorProd_map_hom`). For a homomorphism `e : R →+* R[ε]` with constant part the identity,
such as `f ↦ f + ε ∂ f` for a derivation `∂`, the image of a point is a tangent point
(`isTangentAt_dual`): its target variation is `∂ g` and the right logarithmic variations of the
blocks of the list `Q` are `(∂ Q) Q⁻¹`. Thus the homomorphism `f ↦ f + ε ∂_i f` fixes `ℂ`, so the
resulting variations satisfy the linearized incidence and chart equations.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber

variable {n h : ℕ}

section Ring

variable {Q Q' : Type*} [Ring Q] [Ring Q'] (f : Q →+* Q')

/-- `P_σ` has the entries `0` and `1`, which ring homomorphisms fix. -/
theorem permBlock_map_hom (σ : Equiv.Perm (Fin n)) :
    (permBlock σ : Matrix (Fin n) (Fin n) Q).map f = permBlock σ := by
  ext r c
  simp only [Matrix.map_apply, permBlock_apply]
  split_ifs <;> simp

/-- **The products (2.25) commute with ring homomorphisms.** -/
theorem factorProd_map_hom (w : List (Fin (n - 1))) (ch : List Bool) (q : ℕ → Q) :
    (factorProd w ch q).map f = factorProd w ch fun j => f (q j) := by
  induction w generalizing ch q with
  | nil => simp [factorProd]
  | cons i w ih =>
    cases ch with
    | nil => simp [factorProd]
    | cons b ch =>
      cases b with
      | true => rw [factorProd, Matrix.map_mul, permBlock_map_hom, ih]; rfl
      | false => rw [factorProd, Matrix.map_mul, shear_map, ih]; rfl

/-- The chart (2.25) commutes with ring homomorphisms. -/
theorem chartMatrix_map_hom (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    (chartMatrix a z q).map f = chartMatrix a z fun j => f (q j) :=
  factorProd_map_hom f _ _ q

/-- Ring homomorphisms preserve lower triangular matrices. -/
theorem isLowerTri_map_hom {M : Matrix (Fin n) (Fin n) Q} (hM : IsLowerTri M) :
    IsLowerTri (M.map f) := fun i j hij => by simp [hM i j hij]

/-- Ring homomorphisms preserve upper triangular matrices. -/
theorem isUpper_map_hom {M : Matrix (Fin n) (Fin n) Q} (hM : IsUpper M) :
    IsUpper (M.map f) := fun i j hij => by simp [hM i j hij]

/-- Ring homomorphisms preserve `B⁺`. -/
theorem inUpperBorel_map_hom {M : Matrix (Fin n) (Fin n) Q} (hM : InUpperBorel M) :
    InUpperBorel (M.map f) := ⟨isUpper_map_hom f hM.1, fun k => (hM.2 k).map f⟩

/-- Ring homomorphisms preserve upper unitriangular matrices. -/
theorem isUpperUni_map_hom {M : Matrix (Fin n) (Fin n) Q} (hM : IsUpperUni M) :
    IsUpperUni (M.map f) := ⟨isUpper_map_hom f hM.1, fun k => by simp [hM.2 k]⟩

/-- Ring homomorphisms preserve block diagonal matrices with invertible blocks. -/
theorem isDiagUnit_map_hom {M : Matrix (Fin n) (Fin n) Q} (hM : IsDiagUnit M) :
    IsDiagUnit (M.map f) := ⟨fun r c hrc => by simp [hM.1 r c hrc], fun k => (hM.2 k).map f⟩

end Ring

variable {R S : Type*} [CommRing R] [CommRing S] {a a' z : Equiv.Perm (Fin n)}

/-- **A point of the three charts mapped by a ring homomorphism**, applied to every entry of
every block. -/
noncomputable def ChartPoint.map (f : R →+* S) (p : ChartPoint R n h a a' z) :
    ChartPoint S n h a a' z where
  x k := f.mapMatrix (p.x k)
  y k := f.mapMatrix (p.y k)
  ζ k := f.mapMatrix (p.ζ k)
  T := p.T.map f.mapMatrix
  U := p.U.map f.mapMatrix
  τ := p.τ.map f.mapMatrix
  V := p.V.map f.mapMatrix
  b := p.b.map f.mapMatrix
  c := p.c.map f.mapMatrix
  unit_x k := (p.unit_x k).map _
  unit_y k := (p.unit_y k).map _
  unit_ζ k := (p.unit_ζ k).map _
  lower := isLowerTri_map_hom _ p.lower
  borel_b := inUpperBorel_map_hom _ p.borel_b
  pair := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul, p.pair]
  upper_U := isUpperUni_map_hom _ p.upper_U
  diag_τ := isDiagUnit_map_hom _ p.diag_τ
  upper_V := isUpperUni_map_hom _ p.upper_V
  factor := by
    rw [p.factor, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, permBlock_map_hom]
  borel_c := inUpperBorel_map_hom _ p.borel_c
  third := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul,
      p.third]

/-- The blocks of the list `Q` of a mapped point are the mapped blocks. -/
theorem ChartPoint.outBlocks_map (f : R →+* S) (p : ChartPoint R n h a a' z)
    (i : Fin (outLen n a a' z)) :
    (p.map f).outBlocks i = f.mapMatrix (p.outBlocks i) := by
  simp only [ChartPoint.outBlocks, outList, diagBlocks, ChartPoint.map]
  split_ifs <;> simp

/-- The blocks of the list `Q` are invertible. -/
theorem ChartPoint.isUnit_outBlocks (p : ChartPoint R n h a a' z) (i : Fin (outLen n a a' z)) :
    IsUnit (p.outBlocks i) := by
  simp only [ChartPoint.outBlocks, outList, diagBlocks]
  split_ifs
  exacts [p.unit_y _, p.diag_τ.2 _, isUnit_one, p.unit_ζ _, p.unit_x _]

omit [CommRing R] in
/-- A block over `R[ε]` is determined by its value and its `ε`-part. -/
theorem blk_ext {M M' : Matrix (Fin h) (Fin h) (DualNumber R)} (h1 : fstBlk M = fstBlk M')
    (h2 : epsBlk M = epsBlk M') : M = M' := by
  ext x y
  · exact congrFun (congrFun h1 x) y
  · exact congrFun (congrFun h2 x) y

/-- **The tangent point of a homomorphism into the dual numbers**: for `e : R →+* R[ε]` with
constant part the identity, `∂ = (ε-part of e)`, the mapped point is a tangent point with target
variation `∂ g` and right logarithmic variations `(∂ Q) Q⁻¹` of the blocks of the list `Q`. -/
theorem isTangentAt_dual (e : R →+* DualNumber R) (he : ∀ r, TrivSqZeroExt.fst (e r) = r)
    (p : ChartPoint R n h a a' z) :
    IsTangentAt p (epsMat (p.T.map e.mapMatrix))
      (fun i => epsBlk (e.mapMatrix (p.outBlocks i)) * Ring.inverse (p.outBlocks i)) := by
  have hfst : ∀ M : Matrix (Fin h) (Fin h) R, fstBlk (e.mapMatrix M) = M := fun M => by
    ext x y; simp [fstBlk, he]
  have hfstM : ∀ M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      fstMat (M.map e.mapMatrix) = M := fun M => by
    ext i j : 2; simp only [fstMat, Matrix.map_apply, hfst]
  refine ⟨p.map e, hfstM _, rfl, hfstM _, hfstM _, hfstM _, hfstM _, hfstM _, fun i => ?_⟩
  rw [ChartPoint.outBlocks_map]
  have key : ∀ M : Matrix (Fin h) (Fin h) R, IsUnit M → e.mapMatrix M =
      varyParams (fun _ => M) (fun _ => epsBlk (e.mapMatrix M) * Ring.inverse M) 0 := fun M hM =>
    blk_ext (by rw [hfst, fstBlk_varyParams]) (by
      rw [epsBlk_varyParams, Matrix.mul_assoc, Ring.inverse_mul_cancel _ hM, Matrix.mul_one])
  exact key _ (p.isUnit_outBlocks i)

end Counting
