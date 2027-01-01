module

public import SchubertCounting.Paper.CountingAnchorPencilColConv
public import SchubertCounting.Paper.CountingAnchorPencilColBase
public import SchubertCounting.Paper.CountingOpTransferGeneric

/-!
# The common source of the two descriptions of `𝐌`

Let `K(q, 𝐗, 𝐘)` be the rational function field in `q` and the entries of the generic matrices
`𝐗_i, 𝐘_j`. It embeds into the field `K(q, 𝐗, 𝐘, T)` of Proposition 5.36 (`toOp`) and into the
field of central fractions in `(q, t)` over `K(𝐗, 𝖱, 𝐘)` of Lemma 6.10 (`toPencil`). Both carry
the operator incidence matrix `𝐌` of (5.34) and the operator anchor matrix `𝐌_𝒜` at the generic
`q, 𝐗, 𝐘`, as the images of the same matrices over `K(q, 𝐗, 𝐘)`.

* `baseIncidence`, `baseAnchor`: `𝐌` and `𝐌_𝒜` over `K(q, 𝐗, 𝐘)`.
* `opIncidence_gen`, `opIncidence_pencil`: the images of `𝐌` in the two fields.
* `isUnit_baseAnchor_iff_gen`: `𝐌_𝒜` is invertible over `K(q, 𝐗, 𝐘, T)` exactly when it is over
  `K(q, 𝐗, 𝐘)`.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Matrix MvPolynomial Incidence OpTransfer CentralMultivar GaussSeries SkewFields
  VectorValuation OrderPrice BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Idx" => ChartAnchorVar u v w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "TV" => TensorVars (Fin g) (Fin r) h h
local notation "TF₀" => TensorGenField K (Fin g) (Fin r) h h
local notation "TF" => TensorGenField K (Fin (g + M)) (Fin r) h h
local notation "F" => Frac TF Idx

/-- The indeterminates of `K(q, 𝐗, 𝐘)`: the coordinates of `q`, then the entries of the `𝐗_i`
and of the `𝐘_j`. -/
abbrev BaseVar := Fin d ⊕ TV

/-- The field `K(q, 𝐗, 𝐘)`. -/
abbrev BaseField := FractionRing (MvPolynomial (BaseVar u v w h) K)

/-- The generic `q`. -/
def baseQ (i : Fin d) : BaseField u v w K h :=
  algebraMap (MvPolynomial (BaseVar u v w h) K) _ (X (Sum.inl i))

/-- The generic `𝐗_i`. -/
def baseX (i : Fin g) : Matrix (Fin h) (Fin h) (BaseField u v w K h) :=
  fun b c => algebraMap (MvPolynomial (BaseVar u v w h) K) _ (X (Sum.inr (Sum.inl (i, b, c))))

/-- The generic `𝐘_j`. -/
def baseY (j : Fin r) : Matrix (Fin h) (Fin h) (BaseField u v w K h) :=
  fun b c => algebraMap (MvPolynomial (BaseVar u v w h) K) _ (X (Sum.inr (Sum.inr (j, b, c))))

/-- `𝐌` over `K(q, 𝐗, 𝐘)`. -/
def baseIncidence :
    Matrix (LowerPos n × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h)) (BaseField u v w K h) :=
  opIncidence α α′ ζ (baseQ u v w K h) (baseX u v w K h) (baseY u v w K h)

/-- `𝐌_𝒜` over `K(q, 𝐗, 𝐘)`. -/
def baseAnchor (L : Label n d) :
    Matrix (AllowedPos ζ × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h))
      (BaseField u v w K h) :=
  opAnchor α α′ ζ L (baseQ u v w K h) (baseX u v w K h) (baseY u v w K h)

/-- The indeterminates of `K(q, 𝐗, 𝐘)` among those of `K(q, 𝐗, 𝐘, T)`. -/
def inclOp : BaseVar u v w h → OpVar u v w h
  | .inl i => .inr (.inr (.inl i))
  | .inr (.inl x) => .inl x
  | .inr (.inr y) => .inr (.inl y)

/-- The variables `(q, 𝐗, 𝐘)` sit injectively among `(q, 𝐗, 𝐘, T)`. -/
theorem inclOp_injective : Function.Injective (inclOp u v w h) := by
  rintro (i | x | y) (i' | x' | y') hxy <;> simp_all [inclOp]

/-- The inclusion `K(q, 𝐗, 𝐘) → K(q, 𝐗, 𝐘, T)`. -/
def toOp : BaseField u v w K h →+* opField u v w h K := renameFrac (inclOp_injective u v w h)

/-- The inclusion into `K(q, 𝐗, 𝐘, T)` sends `q_i` to the generic `q_i`. -/
theorem toOp_baseQ (i : Fin d) : toOp u v w K h (baseQ u v w K h i) = genQ u v w h K i := by
  rw [toOp, baseQ, renameFrac_algebraMap, rename_X]
  rfl

/-- The inclusion into `K(q, 𝐗, 𝐘, T)` sends `𝐗_i` to the generic `𝐗_i`. -/
theorem toOp_baseX (i : Fin g) : (baseX u v w K h i).map (toOp u v w K h) = genX u v w h K i := by
  ext b c
  rw [Matrix.map_apply, toOp, baseX, renameFrac_algebraMap, rename_X]
  rfl

/-- The inclusion into `K(q, 𝐗, 𝐘, T)` sends `𝐘_j` to the generic `𝐘_j`. -/
theorem toOp_baseY (j : Fin r) : (baseY u v w K h j).map (toOp u v w K h) = genY u v w h K j := by
  ext b c
  rw [Matrix.map_apply, toOp, baseY, renameFrac_algebraMap, rename_X]
  rfl

/-- The entries of the `𝐗_i` among those of the `𝐗_i, 𝖱_a`. -/
def castFirst : TV → TensorVars (Fin (g + M)) (Fin r) h h :=
  Sum.map (fun x => (Fin.castAdd M x.1, x.2)) id

/-- The variables `(𝐗, 𝐘)` sit injectively among `(𝐗, 𝖱, 𝐘)`. -/
theorem castFirst_injective : Function.Injective (castFirst u v w h) := by
  rintro (⟨i, b⟩ | y) (⟨i', b'⟩ | y') hxy <;> simp_all [castFirst, Fin.castAdd_inj]

/-- The inclusion `K(𝐗, 𝐘) → K(𝐗, 𝖱, 𝐘)`. -/
def coeffEmbed : TF₀ →+* TF := renameFrac (castFirst_injective u v w h)

/-- Splitting the base polynomials, renaming the central indeterminates along `qIdx` and including
the coefficients by `coeffEmbed` is an injective map into `K(𝐗, 𝖱, 𝐘)(q, t)`. -/
theorem pencilPoly_injective :
    Function.Injective ((ofPoly : Polys TF Idx →+* F).comp
      ((AddMonoidAlgebra.mapRingHom (Idx →₀ ℕ) (coeffEmbed u v w K h)).comp
        ((rename (qIdx u v w)).toRingHom.comp
          (splitPoly (K := K) (σ := Fin d) (τ := TV))))) :=
  ofPoly_injective.comp ((AddMonoidAlgebra.map_injective _ (coeffEmbed u v w K h).injective).comp
    ((rename_injective _ (qIdx_injective u v w)).comp splitPoly_injective))

/-- The inclusion `K(q, 𝐗, 𝐘) → K(𝐗, 𝖱, 𝐘)(q, t)`: `q` goes to central indeterminates, the
entries of `𝐗, 𝐘` to constants. -/
def toPencil : BaseField u v w K h →+* F :=
  IsFractionRing.lift (A := MvPolynomial (BaseVar u v w h) K) (K := BaseField u v w K h) (L := F)
    (pencilPoly_injective u v w K h)

/-- On polynomials, the map to the pencil field is the splitting followed by renaming. -/
theorem toPencil_algebraMap (P : MvPolynomial (BaseVar u v w h) K) :
    toPencil u v w K h (algebraMap _ _ P) =
      ofPoly (AddMonoidAlgebra.mapRingHom (Idx →₀ ℕ) (coeffEmbed u v w K h)
        (rename (qIdx u v w) (splitPoly P))) :=
  IsFractionRing.lift_algebraMap (A := MvPolynomial (BaseVar u v w h) K)
    (K := BaseField u v w K h) (L := F) (pencilPoly_injective u v w K h) P

/-- The map to the pencil field sends `q_i` to `q_i`. -/
theorem toPencil_baseQ (i : Fin d) : toPencil u v w K h (baseQ u v w K h i) = qF u v w K h i := by
  rw [baseQ, toPencil_algebraMap, splitPoly_X_inl, rename_X]
  change ofPoly (AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single _ 1)) = _
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

private theorem toPencil_entry (x : TV) :
    toPencil u v w K h (algebraMap (MvPolynomial (BaseVar u v w h) K) _ (X (Sum.inr x))) =
      constantFraction (algebraMap (MvPolynomial (TensorVars (Fin (g + M)) (Fin r) h h) K) TF
        (X (castFirst u v w h x))) := by
  rw [toPencil_algebraMap, splitPoly_X_inr, rename_C]
  change ofPoly (AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single 0 _)) = _
  rw [AddMonoidAlgebra.mapRingHom_single, coeffEmbed, renameFrac_algebraMap, rename_X]
  rfl

/-- The map to the pencil field sends `𝐗_i` to `𝐗_i`. -/
theorem toPencil_baseX (i : Fin g) :
    (baseX u v w K h i).map (toPencil u v w K h) = XF u v w K h i := by
  ext b c
  rw [Matrix.map_apply, baseX, toPencil_entry]
  rfl

/-- The map to the pencil field sends `𝐘_j` to `𝐘_j`. -/
theorem toPencil_baseY (j : Fin r) :
    (baseY u v w K h j).map (toPencil u v w K h) = YF u v w K h j := by
  ext b c
  rw [Matrix.map_apply, baseY, toPencil_entry]
  rfl

/-- **`𝐌` of Proposition 5.36** is the image of `𝐌` over `K(q, 𝐗, 𝐘)`. -/
theorem opIncidence_gen :
    opIncidence α α′ ζ (genQ u v w h K) (genX u v w h K) (genY u v w h K) =
      (baseIncidence u v w K h).map (toOp u v w K h) := by
  rw [baseIncidence]
  refine Eq.trans ?_ (opIncidence_map α α′ ζ (baseQ u v w K h) (baseX u v w K h)
    (baseY u v w K h) (toOp u v w K h)).symm
  congr 1
  · funext i
    exact (toOp_baseQ u v w K h i).symm
  · funext i
    exact (toOp_baseX u v w K h i).symm
  · funext j
    exact (toOp_baseY u v w K h j).symm

/-- **`𝐌` of Lemma 6.10** is the image of `𝐌` over `K(q, 𝐗, 𝐘)`, entry by entry. -/
theorem opIncidence_pencil (x : LowerPos n × (Fin h × Fin h))
    (y : AllowedPos ζ × (Fin h × Fin h)) :
    opIncidence α α′ ζ (qF u v w K h) (XF u v w K h) (YF u v w K h) x y =
      toPencil u v w K h (baseIncidence u v w K h x y) := by
  have hmap := opIncidence_map (S := F) α α′ ζ (baseQ u v w K h) (baseX u v w K h)
    (baseY u v w K h) (toPencil u v w K h)
  have e := congrFun (congrFun hmap x) y
  rw [Matrix.map_apply] at e
  refine Eq.trans ?_ e.symm
  congr 1
  · funext i
    exact (toPencil_baseQ u v w K h i).symm
  · funext i
    exact (toPencil_baseX u v w K h i).symm
  · funext j
    exact (toPencil_baseY u v w K h j).symm

/-- `𝓜_𝒜` at the generic `(q, 𝐗, 𝐘)` is the image of `𝓜_𝒜` over `K(q, 𝐗, 𝐘)`. -/
theorem opAnchor_gen (L : Label n d) :
    opAnchor α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K) =
      (baseAnchor u v w K h L).map (toOp u v w K h) := by
  rw [opAnchor, opIncidence_gen, baseAnchor, opAnchor]
  rfl

/-- `𝓜_𝒜` is invertible at the generic `(q, 𝐗, 𝐘)` iff it is over `K(q, 𝐗, 𝐘)`. -/
theorem isUnit_baseAnchor_iff_gen (L : Label n d) :
    IsUnit (opAnchor α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K)) ↔
      IsUnit (baseAnchor u v w K h L) := by
  rw [opAnchor_gen]
  exact isUnit_matrix_map_divisionRing (toOp u v w K h) _

end

end Counting.AnchorColumn
