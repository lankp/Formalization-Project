/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDiagonal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPerfectComparison

/-!
# The upper shriek of an étale morphism

Let `S` be a Noetherian scheme and `f : X ⟶ Y` an étale morphism of `AlgebraicGeometry.FTS S`. Then
`f^! ≅ f^*` on `D^+_QCoh(𝒪_Y)`.

## Main definitions

* `DCAG.Duality.etaleDiagonalOpen`: `X` as an open of `X ×_Y X` that contains the diagonal.
* `DCAG.Duality.upperShriekStructureSheafIsoOfEtale`: `f^!𝒪_Y ≅ 𝒪_X` for étale `f`.
* `DCAG.Duality.upperShriekCompareWithPullbackPlusIso`: `Lf^*K ⊗ᴸ f^!𝒪_Y ≅ f^!K` for perfect `f`,
  naturally in `K`.
* `DCAG.Duality.upperShriekIsoPullbackOfEtale`: `f^! ≅ f^*` for étale `f`.

## References

* [Stacks Project, Tag 0FWI](https://stacks.math.columbia.edu/tag/0FWI)
* [Stacks Project, Tag 0B6U](https://stacks.math.columbia.edu/tag/0B6U)
* [Stacks Project, Tag 0E9W](https://stacks.math.columbia.edu/tag/0E9W)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

open DerivedPushforward

/-- For a morphism `f : X ⟶ Y` whose diagonal is an open immersion, `X`, embedded in `X ×_Y X` by
the diagonal, as an open through which the diagonal factors as the closed immersion `𝟙_X`. -/
abbrev etaleDiagonalOpen {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion (pullback.diagonal f)] :
    f.DiagonalOpen where
  W := X
  ι := pullback.diagonal f
  isOpenImmersion := inferInstance
  diag := 𝟙 X
  isClosedImmersion := inferInstance
  fac := Category.id_comp _

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
  (j : CompactificationOf (Over.mk f.left))

/-- For an étale morphism `f` of `FTS S`, `f^!𝒪_Y ≅ 𝒪_X`, with `f^!` computed at any
compactification `j`. -/
def upperShriekStructureSheafIsoOfEtale [Etale f.left] :
    (schemeShriek f j).obj (derivedStructureSheaf Y.left) ≅ derivedStructureSheaf X.left :=
  ((quasiCoherentDerivedPullbackIdIsoOfComp X.left).app _).symm ≪≫
    ((quasiCoherentDerivedPullbackCongr (pullback.diagonal_fst f.left)).app _).symm ≪≫
    ((twistedInverseImageIdIso X.left
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X.left))).app _).symm ≪≫
    diagonalUpperShriekIso f j (etaleDiagonalOpen f.left)

/-- For a perfect morphism `f`, `Lf^*K ⊗ᴸ f^!𝒪_Y ≅ f^!K`, naturally in `K` in `D^+_QCoh(𝒪_Y)`
([Stacks, Tag 0B6U] (e)). -/
def upperShriekCompareWithPullbackPlusIso [Perfect f.left] :
    ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _) ⋙
        quasiCoherentDerivedPullback' f.left) ⋙
      (quasiCoherentDerivedTensor X.left).flip.obj
        ((schemeShriek f j).obj (derivedStructureSheaf Y.left)) ≅
    (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _) ⋙ schemeShriek f j :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ (upperShriekCompareWithPullbackCanonical f j K.obj)
      (isIso_upperShriekCompareWithPullback f j K.obj K.property))
    (fun {_ _} h ↦ upperShriekCompareWithPullbackCanonical_naturality f j
      ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _).map h))

/-- **[Stacks, Tag 0FWI].** Let `f : X ⟶ Y` be an étale morphism of `FTS S`. Then `f^! ≅ f^*` as
functors on `D^+_QCoh(𝒪_Y)`, with `f^!` computed at any compactification `j`. -/
@[stacks 0FWI]
def upperShriekIsoPullbackOfEtale [Etale f.left] :
    (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _) ⋙ schemeShriek f j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _) ⋙
        quasiCoherentDerivedPullback' f.left :=
  (upperShriekCompareWithPullbackPlusIso f j).symm ≪≫
    Functor.isoWhiskerLeft
      ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel Y.left ⥤ _) ⋙
        quasiCoherentDerivedPullback' f.left)
      ((quasiCoherentDerivedTensor X.left).flip.mapIso
          (upperShriekStructureSheafIsoOfEtale f j) ≪≫
        quasiCoherentDerivedTensorRightUnitor X.left) ≪≫
    Functor.rightUnitor _

end DCAG.Duality
