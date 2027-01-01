module

public import SchubertCounting.Paper.CountingIndependenceParams
public import SchubertCounting.Paper.CountingDifferentialKForm

/-!
# The reduction argument for independence at every solution

`eq_zero_of_relDual_pos` is the core of the proof of independence at every solution (the forms
in the identity `D R_g D* = 𝒦` are units for `h = 1`; reducing this identity shows that `D̄` is
invertible), in dual form: a constant covector `c` whose pullback `D*c` reduces to zero in
relative target coordinates vanishes. Indeed for every constant `ψ` the entries of `D*ψ` are
integral, so `⟨c, D R_g D* ψ⟩` reduces to zero (`val_btr_targetForm_pos`); by the identity
`D R_g D* = 𝒦` it equals `⟨c, 𝒦 ψ⟩`, which is constant at blocks of size `1` (`kForm_unitRows`),
hence zero; and `𝒦` is invertible. `linearIndependent_outBlocks` applies this to `c` with
`∑ c_j ν Q_j = 0`: then `⟨c, (∂_s Q) / Q⟩` reduces to zero for every Euler derivation, and
`L_Q = D L_g` with an integral right inverse of `L_g` gives that `D*c` reduces to zero. This
gives the independence of the values of the entries of `Q`.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n m : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The entries of the blocks of the list `Q` are nonzero. -/
theorem outBlocks_ne_zero {K : Type*} [Field K] (p : ChartPoint K n 1 a a' z)
    (j : Fin (outLen n a a' z)) : p.outBlocks j 0 0 ≠ 0 :=
  (unitEntry (p.isUnit_outBlocks j).unit).ne_zero

/-- **The reduction of the identity `D R_g D* = 𝒦`**: let `D` be the differential at a point
over a valued target with strictly Monge values, with `L_Q = D L_g` for an integral inverse of
`L_g`, and with the hypotheses of the identity `D R_g D* = 𝒦`. If the constant covector `c` (over
`ℂ`) has `D*c` reducing to zero in relative coordinates, then `c = 0`: for every constant `ψ`,
`⟨c, D R_g D* ψ⟩` reduces to zero, and it is the constant `⟨c, 𝒦 ψ⟩`. -/
theorem eq_zero_of_relDual_pos {ω : LowerPos n → Fin m → ℚ} (hM : IsStrictMonge ω)
    {T : Matrix (Fin n) (Fin n) (IterPuiseux m)} (hT : IsValuedTarget ω T)
    (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    (hpair : PairTangentIso p) (hupper : UpperTangentIso p) (hcover : ChartTangentCover p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    (hzC : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a)
    {D : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)) →
      Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) (IterPuiseux m)}
    (hD : IsDiff p D)
    {Linv : Matrix (Fin m) (Fin (numLower n)) (IterPuiseux m)}
    (hint : ∀ i k, Linv i k ∈ integers m)
    (hDe : ∀ e : LowerPos n, D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)))
      = fun j => ∑ i, Linv i ((lowerEquiv n).symm e) • eulerVar p i j)
    (c : Fin (outLen n a a' z) → ℂ)
    (hA : ∀ e : LowerPos n, 0 < val m
      (lpair (fun j => (algebraMap ℂ (IterPuiseux m)).mapMatrix
        (Matrix.scalar (Fin 1) (c j)))
        (D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)))))) :
    c = 0 := by
  classical
  have hK := hD.form_eq_kForm two_ne_zero hpair hupper hcover hzA hzB hzC
  -- The relative entries of `D*ψ` are integral for constant `ψ`.
  have hB : ∀ (ψ₀ : Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) ℂ) (e : LowerPos n),
      lpair (fun j => (algebraMap ℂ (IterPuiseux m)).mapMatrix (ψ₀ j))
        (D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)))) ∈
          integers m := fun ψ₀ e => by
    rw [hDe e, lpair_sum_smul]
    refine Subring.sum_mem _ fun s _ => Subring.mul_mem _ (hint _ _) ?_
    rw [lpair_fin_one]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (algebraMap_mem_integers _ _)
      (eulerVar_mem p s j)
  -- Hence `⟨c, 𝒦 ψ⟩` vanishes for every constant `ψ`.
  have hzero : ∀ ψ₀ : Fin (outLen n a a' z) → Matrix (Fin 1) (Fin 1) ℂ,
      lpair (fun j => Matrix.scalar (Fin 1) (c j)) (kForm (unitRows p.rows) ψ₀) = 0 :=
    fun ψ₀ => by
      obtain ⟨ηφ, hφ⟩ := hD.exists_rep fun j => (algebraMap ℂ (IterPuiseux m)).mapMatrix
        (Matrix.scalar (Fin 1) (c j))
      obtain ⟨ηψ, hψ⟩ := hD.exists_rep fun j => (algebraMap ℂ _).mapMatrix (ψ₀ j)
      have hpos := val_btr_targetForm_pos p hM hT hpT hφ hψ hA (hB ψ₀)
      rw [hD.form_eq hφ hψ, hK, kForm_unitRows, ← map_lpair] at hpos
      exact eq_zero_of_val_algebraMap_pos hpos
  -- `𝒦` is invertible, so `c = 0`.
  funext j0
  obtain ⟨ψ₀, hψ₀⟩ := (kForm_bijective (unitRows p.rows)).2
    (Pi.single j0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have e := hzero ψ₀
  rw [hψ₀, lpair_fin_one, Finset.sum_eq_single j0] at e
  · simp only [Pi.single_eq_same, Matrix.one_apply_eq, mul_one, scalar_fin_one_apply] at e
    exact e
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Matrix.zero_apply, mul_zero]
  · simp

/-- **Independence at a point of the three charts** (compare Theorem 4.5 (ii)): at a point over
a valued target with independent strictly Monge values, with the tangent isomorphisms at the local
solutions and the tangent form of the chart of `F`, the values of the `N` entries of the list `Q`
are linearly independent over `ℚ`. -/
theorem linearIndependent_outBlocks {ω : LowerPos n → Fin m → ℚ}
    (hω : LinearIndependent ℚ ω) (hM : IsStrictMonge ω)
    {T : Matrix (Fin n) (Fin n) (IterPuiseux m)} (hT : IsValuedTarget ω T)
    (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    (hpair : PairTangentIso p) (hupper : UpperTangentIso p) (hcover : ChartTangentCover p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    (hzC : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a) :
    LinearIndependent ℚ fun j => valVec m (p.outBlocks j 0 0) := by
  obtain ⟨D, hD, Linv, hint, hDe⟩ := exists_isDiff_euler p hω hT hpT hpair hupper
  rw [Fintype.linearIndependent_iff]
  intro c hc j0
  -- `⟨c, (∂_s Q) / Q⟩` reduces to `∑ c_j (ν Q_j)_s = 0`.
  have hEul : ∀ s, 0 < val m (lpair (fun j => (algebraMap ℂ (IterPuiseux m)).mapMatrix
      (Matrix.scalar (Fin 1) (c j : ℂ))) (eulerVar p s)) := fun s => by
    rw [lpair_fin_one]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, scalar_fin_one_apply, eulerVar_apply]
    refine val_pos_of_sum_euler _ _ (outBlocks_ne_zero p) s ?_
    have e := congrFun hc s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    exact_mod_cast e
  have h0 := eq_zero_of_relDual_pos hM hT p hpT hpair hupper hcover hzA hzB hzC hD hint hDe
    (fun j => (c j : ℂ)) fun e => by
      rw [hDe e, lpair_sum_smul]
      exact val_sum_pos _ _ fun s _ => by rw [mul_comm]; exact val_mul_pos (hEul s) (hint _ _)
  have e := congrFun h0 j0
  simp only [Pi.zero_apply] at e
  exact_mod_cast e

end Counting
