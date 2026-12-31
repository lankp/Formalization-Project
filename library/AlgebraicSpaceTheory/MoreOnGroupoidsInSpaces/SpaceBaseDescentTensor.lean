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
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The canonical transition morphism of an inverse image is monoidal

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces over a scheme `S`.  The
inverse image of `𝒪`-modules of Stacks 03LU carries tensor products to tensor products
(`AlgebraicGeometry.Space.modulePullbackTensorIso`, Stacks 03EL), and the comparison
`f^*g^* ≅ (f ≫ g)^*` of iterated inverse images (`AlgebraicGeometry.Space.modulePullbackCompIso`)
is compatible with it: this is the composition law of Stacks 03EL for morphisms of algebraic
spaces.  As a consequence, the canonical transition morphism `t^*φ^*Y ⟶ s^*φ^*Y` of a module
pulled back to the object space of a groupoid (`AlgebraicGeometry.Space.spaceBaseDescent`,
the descent datum of Stacks 03M3) is compatible with tensor products.

## Implementation notes

The composition law is the four-field law
`DCAG.SheafOfModules.pullbackModulesCompIso_inv_app_comp_pullbackTensorIso_hom_app` read through
`AlgebraicGeometry.Space.modulePullbackCompIso_hom_eq`.  Its statement is spelled with the inverse
image of modules of the four-field morphism of small étale ringed topoi and with the tensor
product sheaf of the structure ring of the small étale ringed topos, while the statement here is
spelled with `AlgebraicGeometry.Space.modulePullback` and the structure sheaf of the algebraic
space.  The two spellings are definitionally equal argument by argument, but when the unifier
meets a projection such as `CategoryTheory.NatTrans.app` applied to the image of a morphism under
`DCAG.SheafOfModules.Tensor.sheafTensor` it tries to reduce that image to a constructor, which
unfolds sheafification and exhausts the recursion depth.  The tensor product sheaf, the
comparison of Stacks 03EL and the comparison of pullbacks are therefore made locally irreducible
for the proof of the composition law, so that the two spellings are compared argument by
argument; the computation itself is the abstract lemma `comp_tensor_of_readings`, instantiated
once.  Downstream, the comparisons of iterated inverse images are typed with the iterated
inverse image spelled out (`AlgebraicGeometry.Space.modulePullbackCompHom`,
`AlgebraicGeometry.Space.modulePullbackCompInv`), so that the kernel never compares
`(g^* ⋙ f^*).obj M` with `f^*.obj (g^*.obj M)` inside a larger term.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 084D](https://stacks.math.columbia.edu/tag/084D)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inverse comparison `(f ≫ g)^*M ⟶ f^*g^*M` of Stacks 03LU at a module. -/
def modulePullbackCompInv {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS (f ≫ g)).obj M ⟶
      (modulePullback B S hS f).obj ((modulePullback B S hS g).obj M) :=
  (modulePullbackCompIso B S hS f g).inv.app M

end AlgebraicGeometry.Space

end
