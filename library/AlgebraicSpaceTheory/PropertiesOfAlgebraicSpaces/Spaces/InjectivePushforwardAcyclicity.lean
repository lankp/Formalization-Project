/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InjectivePushforwardAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
import Preliminaries.MoreOnAlgebra.Homology.ExtIso
import all Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective

/-!
# The direct image of an injective module along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `I` an injective `𝒪_X`-module on the small
étale site. Then `f_*I` is totally acyclic (Stacks 072Z), and so `H^p(Y, f_*I) = 0` for `p > 0`
(Stacks 0731, part (3)).

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardToSheafIso`: the direct image of modules is the direct
  image of abelian sheaves on underlying sheaves.

## Main results

* `AlgebraicGeometry.Space.isTotallyAcyclic_modulePushforward_of_injective`
* `AlgebraicGeometry.Space.acyclic_globalSectionsFunctor_modulePushforward_of_injective`

## References

* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Topos.AbelianPushforward

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtale
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtale
  AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtaleRingedSite
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtaleRingedSite
  AlgebraicGeometry.Space.enoughInjectives_modules AlgebraicGeometry.Space.hasExt_modules

variable {X Y : AlgebraicSpaces B S hS}

/-- The abelian sheaf underlying the direct image of a module is the direct image of its underlying
abelian sheaf. -/
def modulePushforwardToSheafIso (f : X ⟶ Y) :
    modulePushforward B S hS f ⋙ SheafOfModules.toSheaf _ ≅
      SheafOfModules.toSheaf _ ⋙ abelianPushforward (smallEtaleRingedSite B S hS X.1 X.2).J
        (smallToposMorphismTypeU B S hS f) := by
  have := modulePushforward_additive B S hS f
  have : HasZeroObject (Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{u}) :=
    hasZeroObject_of_hasTerminal_object
  have : HasZeroObject (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
    hasZeroObject_of_hasTerminal_object
  have : (Sites.abelianInverseImage (smallToposMorphismTypeU B S hS f)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : (Sites.abelianInverseImage (smallToposMorphismTypeU B S hS f)).Additive :=
    Functor.additive_of_preserves_binary_products _
  have h : (abelianPushforward (SmallEtale.topology B S hS X.1)
      (smallToposMorphismTypeU B S hS f)).Additive :=
    (abelianInverseImageAdjPushforward _ (smallToposMorphismTypeU B S hS f)).right_adjoint_additive
  have : (abelianPushforward (smallEtaleRingedSite B S hS X.1 X.2).J
      (K := (smallEtaleRingedSite B S hS Y.1 Y.2).J)
      (smallToposMorphismTypeU B S hS f)).Additive := h
  exact DCAG.Cohomology.abelianSheafNatIsoOfUnderlying
    (smallEtaleRingedSite B S hS Y.1 Y.2).J _ _ (Iso.refl _)

/-- For a morphism `f` of algebraic spaces and an injective `𝒪_X`-module `Z`, the abelian sheaf
underlying `f_*Z` is totally acyclic (Stacks 072Z). -/
theorem isTotallyAcyclic_modulePushforward_of_injective (f : X ⟶ Y)
    (Z : Modules.{u, u} B S hS X.1 X.2) [hZ : Injective Z] :
    DCAG.Cohomology.IsTotallyAcyclic (smallEtaleRingedSite B S hS Y.1 Y.2).J
      ((SheafOfModules.toSheaf _).obj ((modulePushforward B S hS f).obj Z)) := by
  intro K p hp
  refine subsingleton_ext_of_iso_right ((modulePushforwardToSheafIso B S hS f).app Z) p ?_
  exact DCAG.Cohomology.isTotallyAcyclic_abelianPushforward_of_injective
    (J := (smallEtaleRingedSite B S hS X.1 X.2).J) (K := (smallEtaleRingedSite B S hS Y.1 Y.2).J)
    (smallToposMorphismTypeU B S hS f) (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite
        B S hS X.1 X.2).O)
    Z K p hp

/-- For a morphism `f : X ⟶ Y` of algebraic spaces and an injective `𝒪_X`-module `Z`, one has
`H^p(Y, f_*Z) = 0` for `p > 0` (Stacks 0731, part (3)). -/
theorem acyclic_globalSectionsFunctor_modulePushforward_of_injective (f : X ⟶ Y)
    (Z : Modules.{u, u} B S hS X.1 X.2) [Injective Z] :
    have := enoughInjectives_modules B S hS Y.1 Y.2
    DCAG.RightDerivedComp.acyclic (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1,
      u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
      ((modulePushforward B S hS f).obj Z) := by
  intro _ n hn
  exact DCAG.Cohomology.isZero_rightDerived_globalSectionsFunctor_of_isTotallyAcyclic
    (smallEtaleRingedSite B S hS Y.1 Y.2).J _ _
    (isTotallyAcyclic_modulePushforward_of_injective B S hS f Z) n hn

end AlgebraicGeometry.Space

end
