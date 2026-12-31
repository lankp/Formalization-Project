/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleIsoCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EquivalenceOfSites

/-!
# The small étale site under an isomorphism of presheaves

An isomorphism `e : F ≅ G` of presheaves on the big fppf site of `S` gives, by composition with `e`,
an equivalence of the small étale sites of `F` and `G` that preserves coverings in both directions.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.congr`: the equivalence.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.congr_functor_isContinuous`: it is continuous.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The composite of a scheme chart with an isomorphism is an étale chart if and only if the chart
is. -/
theorem isEtaleChart_comp_iso_iff {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    {V : BigFppfOver B S hS} (φ : yoneda.obj V ⟶ F) :
    IsEtaleChart B S hS G (CostructuredArrow.mk (φ ≫ e.hom)) ↔
      IsEtaleChart B S hS F (CostructuredArrow.mk φ) :=
  MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
    φ e.hom

/-- The étale charts of `F` are the scheme charts of `F` whose composite with `e` is an étale chart
of `G`. -/
theorem isEtaleChart_inverseImage_mapIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    (IsEtaleChart B S hS G).inverseImage (CostructuredArrow.mapIso e).functor =
      IsEtaleChart B S hS F := by
  funext X
  exact propext (isEtaleChart_comp_iso_iff B S hS e X.hom)

namespace SmallEtale

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)

/-- The equivalence of small étale sites given by composition with an isomorphism `e : F ≅ G`. -/
def congr : SmallEtale B S hS F ≌ SmallEtale B S hS G :=
  Equivalence.congrFullSubcategory (CostructuredArrow.mapIso e)
    (isEtaleChart_inverseImage_mapIso B S hS e)

/-- The equivalence of small étale sites preserves coverings. -/
theorem congr_functor_coverPreserving :
    CoverPreserving (topology B S hS F) (topology B S hS G) (congr B S hS e).functor :=
  coverPreserving_toGrothendieck_of_isCovering _ (precoverage B S hS F) (precoverage B S hS G)
    (IsCovering B S hS F) (IsCovering B S hS G) (fun _ _ ↦ mem_precoverage_iff B S hS F)
    (fun _ _ ↦ mem_precoverage_iff B S hS G) (fun _ _ h ↦ h)

/-- The inverse of the equivalence of small étale sites preserves coverings. -/
theorem congr_inverse_coverPreserving :
    CoverPreserving (topology B S hS G) (topology B S hS F) (congr B S hS e).inverse :=
  coverPreserving_toGrothendieck_of_isCovering _ (precoverage B S hS G) (precoverage B S hS F)
    (IsCovering B S hS G) (IsCovering B S hS F) (fun _ _ ↦ mem_precoverage_iff B S hS G)
    (fun _ _ ↦ mem_precoverage_iff B S hS F) (fun _ _ h ↦ h)

/-- The equivalence of small étale sites is an isomorphism of sites. -/
private theorem congr_isIsoOfSites :
    (congr B S hS e).IsIsoOfSites (topology B S hS F) (topology B S hS G) :=
  ⟨congr_functor_coverPreserving B S hS e, congr_inverse_coverPreserving B S hS e⟩

/-- The equivalence of small étale sites is continuous. -/
theorem congr_functor_isContinuous :
    (congr B S hS e).functor.IsContinuous (topology B S hS F) (topology B S hS G) :=
  (congr_isIsoOfSites B S hS e).functor_isContinuous

end SmallEtale

end AlgebraicGeometry.Space
