/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorDimensionStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCertificate
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace

/-!
# Condition (2) of [Stacks, Tag 069C] for the genuine derived tensor product

Condition (2) of [Stacks, Tag 069C] for `f : X ⟶ S` is stated relative to a family of derived tensor
products on the open subspaces of `(X, f⁻¹𝒪_S)`. The family is genuine if each member is derived
from the tensor product of sheaves of modules. Any two genuine families give the same condition.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsGenuineRelativeTensorFamily` is the pinning condition on a
  family of certificates.

## References

* [Stacks, Tag 069C](https://stacks.math.columbia.edu/tag/069C)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]
  [∀ U : TopologicalSpace.Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    HasDerivedCategory.{d'}
      (OXMod.{u, u} ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict
        U.isOpenEmbedding))]

/-- A family of derived tensor products on the open subspaces of `(X, f⁻¹𝒪_S)` is genuine if each
member is derived from the tensor product of sheaves of modules ([Stacks, Tag 06YM]). -/
public def IsGenuineRelativeTensorFamily
    (D : ∀ U : TopologicalSpace.Opens
        (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      RingedSpace.CertifiedDerivedSheafTensoring.{d', u}
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding)) :
    Prop :=
  ∀ U : TopologicalSpace.Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    (D U).tensor = DCAG.SheafOfModules.Tensor.sheafTensor
      ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding).sheaf

end AlgebraicGeometry.Scheme.Hom
