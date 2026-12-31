/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChowProjProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverMorphism

/-!
# The projections of the scheme-theoretic image in Chow's lemma are proper

## Main results

* `AlgebraicGeometry.Space.isProper_chowProj`: if `Y` is proper over `S`, then the projections
  `gᵢ : Z ⟶ Y` are proper.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)

/-- If `Y` is proper over `S`, then the projection `gᵢ : Z ⟶ Y` is proper. -/
theorem isProper_chowProj (i : Fin (n + 1))
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom)) :
    _root_.AlgebraicGeometry.IsProper (chowProj B S hS X Wch c hc hsep Yo j n V e i) := by
  have : ∀ _ : Fin (n + 1), _root_.AlgebraicGeometry.IsProper
    (B.inclusion.map Yo.hom) := fun _ ↦ hYo
  exact isProper_imageι_comp_overProdπ (fun _ : Fin (n + 1) ↦ B.inclusion.map Yo.hom)
    ((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)) i

end AlgebraicGeometry.Space

end
