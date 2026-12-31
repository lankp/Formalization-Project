/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedTensorHomDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeQuasiIso
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Preliminaries.DerivedCategories.ReindexCochainComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorUnitFactor
public import Preliminaries.CohomologyOnSites.KFlat.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalModels

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPseudoCoherent
import Preliminaries.Tags.StacksAttribute

/-!
# Derived tensor products and derived internal Homs of algebraic spaces

For complexes `K`, `L` and `M` on an algebraic space there is a map
`K ⊗ RHom(M, L) ⟶ RHom(M, K ⊗ L)`.

## Main results

* `AlgebraicGeometry.Space.isIso_derivedTensorHomDiagonal_of_isPerfect`: it is an isomorphism if `M`
  is perfect.
* `AlgebraicGeometry.Space.isIso_derivedTensorHomDiagonal_of_isPseudoCoherent`: it is an isomorphism
  if `M` is pseudo-coherent, `L` bounded below and `K` of finite Tor dimension.

## Implementation notes

The statements are on the model of the small étale site, `smallEtaleModelRingedSite`, since the
derived internal Hom needs a site whose objects, morphisms and sections lie in one universe.

## References

* [Stacks Project, Tag 0E4Q](https://stacks.math.columbia.edu/tag/0E4Q)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 0BYU](https://stacks.math.columbia.edu/tag/0BYU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingedSite.ringSheafSectionsCommRing
  RingedSite.presheafOfModulesMonoidalCategory
  RingedSite.curriedTensorPreservesZeroMorphisms
  RingedSite.curriedTensorObjPreservesZeroMorphisms

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
  [HasSheafify (smallEtaleModelRingedSite B S hS F hF).J AddCommGrpCat.{u}]
  [(smallEtaleModelRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : (smallEtaleModelRingedSite B S hS F hF).C,
    HasSheafify ((smallEtaleModelRingedSite B S hS F hF).J.over V) AddCommGrpCat.{u}]
  [∀ V : (smallEtaleModelRingedSite B S hS F hF).C,
    ((smallEtaleModelRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
      AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u} (smallEtaleModelRingedSite B S hS F hF).O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} (smallEtaleModelRingedSite B S hS F hF).O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
        (smallEtaleModelRingedSite B S hS F hF).O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (sheafTensor (smallEtaleModelRingedSite B S hS F hF).O) (ComplexShape.up ℤ)]

/-- Let `K`, `L` and `M` be complexes on an algebraic space with `M` perfect. Then `K ⊗ RHom(M, L) ⟶
RHom(M, K ⊗ L)` is an isomorphism. -/
@[stacks 0E4Q "case (1): M perfect"]
theorem isIso_derivedTensorHomDiagonal_of_isPerfect
    (K L M : DerivedCategory
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)))
    (hM : (smallEtaleModelRingedSite B S hS F hF).IsPerfect M) :
    IsIso (RingedSite.derivedTensorHomDiagonal
      (smallEtaleModelRingedSite B S hS F hF) K L M) :=
  RingedSite.isIso_derivedTensorHomDiagonal_of_isPerfect
    (smallEtaleModelRingedSite B S hS F hF) K L M hM

/-- Let `K`, `L` and `M` be complexes on an algebraic space with `M` pseudo-coherent, `L` bounded
below and `K` of finite Tor dimension. Then `K ⊗ RHom(M, L) ⟶ RHom(M, K ⊗ L)` is an isomorphism. -/
@[stacks 0E4Q "case (3): M pseudo-coherent, L bounded below, K of finite Tor dimension"]
theorem isIso_derivedTensorHomDiagonal_of_isPseudoCoherent
    (K L M : DerivedCategory
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)))
    (hM : (smallEtaleModelRingedSite B S hS F hF).IsPseudoCoherent M)
    (hL : DerivedCategoryB.IsBoundedBelow L)
    (hK : DCAG.SheafOfModules.DerivedTensorProduct.HasFiniteTorDimension
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS F hF)) K) :
    IsIso (RingedSite.derivedTensorHomDiagonal
      (smallEtaleModelRingedSite B S hS F hF) K L M) :=
  RingedSite.isIso_derivedTensorHomDiagonal_of_isPseudoCoherent
    (smallEtaleModelRingedSite B S hS F hF) K L M hM hL hK

end AlgebraicGeometry.Space

end
