module

public import SchubertCounting.Paper.CountingPerturbScaledLow
public import SchubertCounting.Paper.CountingIndependenceRepeatDiff
public import SchubertCounting.Paper.CountingDifferentialUnique
public import SchubertCounting.Paper.CountingDifferentialPairDirs
public import SchubertCounting.Paper.CountingPerturbRepeat

/-! # The kernel of the pair tangent map along the scaled family

For the traces of logarithmic variations: the tangent map `(v₁, v₂) ↦ v₁ - g_* v₂` at `g(λ b)`.
It has trivial kernel (`PairInjective`) at a repeated scalar solution if it has at the
scalar solution (entrywise), at a point over the power series in `b` if it has at `b = 0` (the
lowest-order term of a kernel element lies in the kernel at `b = 0`), and over the fraction field
if it has over the power series (clearing denominators).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

section Ring

variable {R : Type*} [CommRing R]

/-- **The pair tangent map has trivial kernel** at `p`: chart directions `(ξ_x, ξ_y)` with
`δgA b - g δgB ∈ gA b 𝔟⁺` vanish. -/
def PairInjective (p : ChartPoint R n h a a' z) : Prop :=
  ∀ (ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (ξy : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)), IsUpper β →
    chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξy) =
      p.gA * p.b * β → ξx = 0 ∧ ξy = 0

/-- The pair tangent map is injective where it is an isomorphism. -/
theorem pairInjective_of_iso {p : ChartPoint R n h a a' z} (hp : PairTangentIso p) :
    PairInjective p := fun ξx ξy β hβ e => by
  have huniq := (hp 0 fun _ _ _ => rfl).unique (y₁ := (ξx, ξy)) (y₂ := (0, 0))
    ⟨β, hβ, by rw [e, Matrix.zero_mul, zero_add]⟩
    ⟨0, fun _ _ _ => rfl, by simp [extendZero_zero, chartDiff_zero]⟩
  exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩

/-- The chart differentials commute with ring homomorphisms. -/
theorem chartDiff_map_hom {S : Type*} [CommRing S] (f : R →+* S) (w : List (Fin (n - 1)))
    (ch : List Bool) (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    (chartDiff w ch q ξ).map f.mapMatrix =
      chartDiff w ch (fun j => f.mapMatrix (q j)) fun j => f.mapMatrix (ξ j) := by
  induction w generalizing ch q ξ with
  | nil => ext; simp [chartDiff]
  | cons i w ih =>
    cases ch with
    | nil => ext; simp [chartDiff]
    | cons b ch =>
      cases b with
      | true => simp only [chartDiff]; rw [Matrix.map_mul, permBlock_map_hom, ih]
      | false =>
        simp only [chartDiff]
        rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, ih, factorProd_map_hom,
          shear_map]
        congr 2
        ext r c : 2
        simp only [Matrix.map_apply, Matrix.single_apply]
        split_ifs <;> simp only [map_mul, map_zero]

/-- The chart differentials are homogeneous in the directions. -/
theorem chartDiff_smul (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) (t : R) :
    chartDiff w ch q (fun k => t • ξ k) = t • chartDiff w ch q ξ := by
  have e := chartDiff_lincomb w ch q ξ (fun _ => 0) t
  simpa [chartDiff_zero] using e

end Ring

section Series

variable {σ k : Type*} [CommRing k]

/-- Coefficients of an upper block matrix form an upper block matrix. -/
theorem isUpper_coeffMat (m : σ →₀ ℕ)
    {β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))} (hβ : IsUpper β) :
    IsUpper (coeffMat m β) := fun r c hrc => by rw [coeffMat_apply, hβ r c hrc, map_zero]

end Series

section Frac

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

end Frac

end Counting
