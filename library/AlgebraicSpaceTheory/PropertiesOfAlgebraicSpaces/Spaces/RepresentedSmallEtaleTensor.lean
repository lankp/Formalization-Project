/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedSmallEtaleTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# Tensor products on the small étale sites of a scheme and of the algebraic space it represents

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleModuleTensorIso`: the equivalence of the modules on
  the small étale sites of $U$ and of $h_U$ commutes with tensor products.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The category of sets has the limits which define the right Kan extension along the inverse of
the equivalence of the small étale sites of $U$ and $h_U$. -/
instance hasLimitsOfShape_structuredArrow_representedSmallEtaleEquivalence_inverse
    (W : (SmallEtale B S hS (yoneda.obj U))ᵒᵖ) :
    Limits.HasLimitsOfShape
      (StructuredArrow W (representedSmallEtaleEquivalence B S hS U).inverse.op) (Type u) :=
  have : EssentiallySmall.{u}
      (StructuredArrow W (representedSmallEtaleEquivalence B S hS U).inverse.op) :=
    inferInstance
  Limits.hasLimitsOfShape_of_essentiallySmall _ _

/-- The inverse of the equivalence of the small étale sites of $U$ and $h_U$ is a morphism of sites.
-/
instance isMorphismOfSites_representedSmallEtaleEquivalence_inverse :
    _root_.IsMorphismOfSites.{u} (representedSmallEtaleEquivalence B S hS U).inverse
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  IsMorphismOfSites.ofIsDenseSubsite _

/-- The structure sheaf on the small étale site of the scheme $U$, with values in commutative rings.
-/
noncomputable abbrev representedSchemeCommRingStructureSheaf :
    Sheaf (representedSchemeSmallEtaleTopology B S hS U) CommRingCat.{u} :=
  _root_.AlgebraicGeometry.SmallEtale.commRingStructureSheaf (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property

/-- The equivalence of the modules on the small étale sites of $U$ and of $h_U$ commutes with tensor
products. -/
def representedSmallEtaleModuleTensorIso
    (M N : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    (representedSmallEtaleModuleEquivalence B S hS U).functor.obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (representedSchemeCommRingStructureSheaf B S hS U)).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} (structureSheaf B S hS
        (yoneda.obj U) (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj M)).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj N) :=
  DCAG.SheafOfModules.reindexTensorIso (SmallEtale.topology B S hS (yoneda.obj U))
    (representedSmallEtaleEquivalence B S hS U)
    (representedSchemeCommRingStructureSheaf B S hS U) M N

end AlgebraicGeometry.Space
