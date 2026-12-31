/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/SpaceBaseDescentTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsRingHomComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Groupoids.PulledBackModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.Categories.Adjunction.TransportEquivalence
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsTensorUnit
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackTensorComp
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The comparison of iterated inverse images of modules, at a module

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces and a module `M` on `Z`,
`AlgebraicGeometry.Space.modulePullbackCompInv` is the comparison `(f ≫ g)^* M ⟶ f^* g^* M`, the
inverse of `AlgebraicGeometry.Space.modulePullbackCompIso` at `M`.  Its target is spelled as an
iterated inverse image, so that the kernel does not compare `(g^* ⋙ f^*).obj M` with
`f^*.obj (g^*.obj M)` inside a larger term.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The comparison `(f ≫ g)^*M ⟶ f^*g^*M` of inverse images at a module. -/
def modulePullbackCompInv {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS (f ≫ g)).obj M ⟶
      (modulePullback B S hS f).obj ((modulePullback B S hS g).obj M) :=
  (modulePullbackCompIso B S hS f g).inv.app M

end AlgebraicGeometry.Space

end
