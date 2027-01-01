module

public import SchubertCounting.Paper.CountingIncMapMatrix

/-! # Lemmas 2.13 and 2.16: the incidence map in coordinates

Lemma 2.13 collects the injectivity of the incidence map `ι`, the invertibility of
`Inc^𝔄_{I_w}`, and the unique lift of a tuple through `lex_I`. Lemma 2.16 collects the blocks of
the incidence matrix `Inc` in a basis `ℬ` of a finite-dimensional algebra, `det Inc_{I_w} = 1`,
and the membership criterion (2.18).
-/

@[expose] public section

namespace Counting.IncMap

open Matrix Incidence

noncomputable section

variable {n : ℕ} {K 𝔄 : Type*} [Field K] [Ring 𝔄] [Algebra K 𝔄]
variable {z : Equiv.Perm (Fin n)} {LF LG : Matrix (Fin n) (Fin n) 𝔄}

/-- **Lemma 2.13.** Let `𝔄` be a unital associative `K`-algebra and `L_F, L_G ∈ Mat_n(𝔄)` lower
unitriangular. (i) The incidence map `ι` is injective and `Inc^𝔄_{I_w}` is an isomorphism.
(ii) If `I` is a family of `M` lower triangular positions for which `Inc^𝔄_I` is an isomorphism,
then for every `t ∈ 𝔄^M` there is a unique `g ∈ im(ι)` with `lex_I(g) = t`. -/
theorem incidence_coordinates (hF : IsLowerUni LF) (hG : IsLowerUni LG) :
    (Function.Injective (incMap K 𝔄 z LF LG hF hG) ∧
      Function.Bijective (incAOn K 𝔄 z LF LG (posW z))) ∧
    ∀ I : AllowedPos z → LowerPos n, Function.Bijective (incAOn K 𝔄 z LF LG I) →
      ∀ t : AllowedPos z → 𝔄, ∃! g : lowerSpace K 𝔄 n,
        g ∈ LinearMap.range (incMap K 𝔄 z LF LG hF hG) ∧ lexOn K 𝔄 I g = t :=
  ⟨⟨incMap_injective hF hG, incAOn_allowed_bijective hF hG⟩,
    fun I hI t => existsUnique_lexOn hF hG I hI t⟩

variable {β : Type*} [Fintype β] [DecidableEq β] (ℬ : Module.Basis β K 𝔄)

/-- **Lemma 2.16.** Let `𝔄` be a finite-dimensional unital associative `K`-algebra with basis
`ℬ`, let `L_F, L_G ∈ Mat_n(𝔄)` be lower unitriangular, and let `Inc` be the matrix of the
incidence map in the coordinates `coord_ℬ` (Definition 2.15).
(i) For each lower triangular position `(i, j)` and each `(a, b) ∈ I_w`, the block
`Inc_{(i,j),(a,b)}` is the matrix in `ℬ` of `s ↦ (L_F)_{ia} s (L_G⁻¹)_{bj}` (2.17).
(ii) The `M` positions of `I_w` give a square submatrix with `det Inc_{I_w} = 1`.
(iii) If `I` is a family of `M` lower triangular positions with `Inc_I` invertible, then
`g ∈ 𝔟⁻(𝔄)` lies in `im(ι)` if and only if
`coord_{ℬ,N}(lex(g)) = Inc Inc_I⁻¹ coord_{ℬ,M}(lex_I(g))` (2.18). -/
theorem allowed_positions (hF : IsLowerUni LF) (hG : IsLowerUni LG) :
    (∀ (e : LowerPos n) (f : AllowedPos z) (k l : β),
      incMatrix ℬ z LF LG (e, k) (f, l) =
        LinearMap.toMatrix ℬ ℬ (LinearMap.mulLeft K (LF e.row f.1.row) ∘ₗ
          LinearMap.mulRight K (Ring.inverse LG f.1.col e.col)) k l) ∧
      (incRows (posW z) (incMatrix ℬ z LF LG)).det = 1 ∧
      ∀ I : AllowedPos z → LowerPos n, IsUnit (incRows I (incMatrix ℬ z LF LG)).det →
        ∀ g : lowerSpace K 𝔄 n, g ∈ LinearMap.range (incMap K 𝔄 z LF LG hF hG) ↔
          coordB ℬ _ (lex K 𝔄 g) =
            (incMatrix ℬ z LF LG * (incRows I (incMatrix ℬ z LF LG))⁻¹) *ᵥ
              coordB ℬ _ (lexOn K 𝔄 I g) :=
  ⟨fun e f k l => incMatrix_block ℬ e f k l, det_incRows_allowed ℬ hF hG,
    fun I hI g => mem_range_incMap_iff ℬ hF hG I hI g⟩

end

end Counting.IncMap
