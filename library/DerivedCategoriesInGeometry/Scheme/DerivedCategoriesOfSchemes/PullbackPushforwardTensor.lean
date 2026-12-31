/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardTensor.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Pullback followed by direct image along an affine morphism

Let `f : X ⟶ S` be an affine morphism of schemes and `H` a quasi-coherent `𝒪_S`-module. The
projection formula of [Stacks, Tag 0FZE] gives `f_*𝒪_X ⊗_{𝒪_S} H ≅ f_*f^*H`. With
`Rf_*((f^*H)[0]) ≅ (f_*f^*H)[0]` this is the case of [Stacks, Tag 08I9],
`Rf_* Lf^* E ≅ E ⊗^𝐋_{𝒪_S} f_*𝒪_X`, in which `E = H[0]` with `H` or `f` flat and the tensor product
is not derived. The general case is
`AlgebraicGeometry.AffineProjectionFormula.isIso_pullbackPushforwardTensorMap_unconditional`.

## Main definitions

* `derivedPullbackSingleIsoOfFlat`: `Lf^*(H[0]) ≅ (f^*H)[0]` for a flat `𝒪_S`-module `H` and an
  arbitrary morphism of schemes.
* `derivedPullbackSingleIsoOfExact`: the same for an arbitrary `H` if `f^*` is exact.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The derived pullback of a flat `𝒪_S`-module `H` in degree zero: `Lf^*(H[0]) ≅ (f^*H)[0]` for
every morphism of schemes `f : X ⟶ S`. -/
def derivedPullbackSingleIsoOfFlat (H : S.Modules)
    (hHflat : SheafOfModules.IsFlat.{u, u, u, u} (O := S.toRingedSpace.sheaf) H) :
    (DCAG.Duality.derivedPullback f).obj
        ((DerivedCategory.singleFunctor S.Modules 0).obj H) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj ((Scheme.Modules.pullback f).obj H) :=
  (DCAG.Duality.derivedPullback f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ S.Modules 0).app H) ≪≫
    DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat f.toLRSHom.toShHom
      ((CochainComplex.singleFunctor S.Modules 0).obj H)
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat
        S.toRingedSpace.sheaf H hHflat 0) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback f.toLRSHom.toShHom) (ComplexShape.up ℤ) 0).app H) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app
      ((Scheme.Modules.pullback f).obj H)).symm

/-- The derived pullback of a module in degree zero along a morphism `f` with `f^*` left exact:
`Lf^*(H[0]) ≅ (f^*H)[0]`. -/
def derivedPullbackSingleIsoOfExact [PreservesFiniteLimits (Scheme.Modules.pullback f)]
    (H : S.Modules) :
    (DCAG.Duality.derivedPullback f).obj
        ((DerivedCategory.singleFunctor S.Modules 0).obj H) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj ((Scheme.Modules.pullback f).obj H) :=
  haveI : PreservesFiniteColimits (Scheme.Modules.pullback f) :=
    AlgebraicGeometry.preservesFiniteColimits_modulesPullback f
  (DCAG.Duality.derivedPullbackMapDerivedIso f).app
      ((DerivedCategory.singleFunctor S.Modules 0).obj H) ≪≫
    ((Scheme.Modules.pullback f).mapDerivedCategorySingleFunctor 0).app H

end DCAG.AlgebraicGeometry.DerivedAffinePushforward
