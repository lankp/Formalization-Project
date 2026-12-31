/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UniverseLiftDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor
public import Preliminaries.CohomologyOnSites.Cech.ComplexMapOfARefinement
public import Preliminaries.CohomologyOnSites.Cech.VanishingAlongAFunctor
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOnSites.HigherDirectImage.PushforwardVanishingOnACover
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.SitesAndSheaves.UniverseLiftColimits
public import Preliminaries.SitesAndSheaves.UniverseLiftSeparator
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors

/-!
# The universe lift of abelian sheaves commutes with right derived functors

The universe lift `L` of abelian sheaves on a site is exact, and under mild hypotheses it
preserves injective objects. So an isomorphism `G ⋙ L' ≅ L ⋙ G'`, with `L'` exact, gives
isomorphisms `Rᵠ G ⋙ L' ≅ L ⋙ Rᵠ G'` of right derived functors.

## Main results

* `CategoryTheory.Functor.rightDerivedIsoOfSquare`: right derived functors along such a square.
* `DCAG.Sheaves.UniverseLift.preservesInjectiveObjects_uliftSheafFunctor_smallEtale`: on the small
  étale site of a scheme the universe lift from `u` to `u + 1` preserves injective objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe z s t v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [HasInjectiveResolutions A] [HasInjectiveResolutions A']
  (L : A ⥤ A') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L.PreservesInjectiveObjects]
  (G : A ⥤ B) [G.Additive] (G' : A' ⥤ B') [G'.Additive]
  (L' : B ⥤ B') [L'.Additive] [L'.PreservesHomology]

/-- Let `L : A ⥤ A'` be exact and preserve injective objects, let `L' : B ⥤ B'` be exact, and let `G
: A ⥤ B` and `G' : A' ⥤ B'` be additive with `G ⋙ L' ≅ L ⋙ G'`. Then `Rᵠ G ⋙ L' ≅ L ⋙ Rᵠ G'`. -/
def rightDerivedIsoOfSquare (sq : G ⋙ L' ≅ L ⋙ G') (q : ℕ) :
    G.rightDerived q ⋙ L' ≅ L ⋙ G'.rightDerived q :=
  (G.rightDerivedCompIso L' q).symm ≪≫ rightDerivedIsoOfNatIso sq q ≪≫
    DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso L G' q

end CategoryTheory.Functor

namespace DCAG.Sheaves.UniverseLift

section Exactness

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)

/-- The universe lift of abelian sheaves is additive. -/
instance uliftSheafFunctor_additive : (uliftSheafFunctor.{s, t} J).Additive where
  map_add {_ _ _ _} := Sheaf.hom_ext (by ext; rfl)

variable [HasSheafify J AddCommGrpCat.{t}] [HasSheafify J AddCommGrpCat.{max t s}]

/-- The universe lift of abelian sheaves is left exact. -/
instance uliftSheafFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (uliftSheafFunctor.{s, t} J) := by
  have : PreservesFiniteLimits
      (uliftSheafFunctor.{s, t} J ⋙ sheafToPresheaf J AddCommGrpCat.{max t s}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{t} ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{s, t}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t s}]

/-- The universe lift of abelian sheaves is right exact. -/
instance uliftSheafFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (uliftSheafFunctor.{s, t} J) :=
  have := sheafCompose_uliftFunctor_preservesColimits.{u₁, v₁, t, s} (J := J)
  PreservesColimitsOfSize.preservesFiniteColimits _

end Exactness

section SmallEtale

variable (X : AlgebraicGeometry.Scheme.{u})

/-- Abelian sheaves in the universe `max (u + 1) z` on the small étale site of a scheme form a
Grothendieck abelian category. -/
private theorem isGrothendieckAbelian_sheaf_smallEtaleTopology_max :
    IsGrothendieckAbelian.{max (u + 1) z}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) z}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology _

/-- On the small étale site of a scheme the universe lift of abelian sheaves from `u` to `u + 1`
preserves injective objects. -/
instance preservesInjectiveObjects_uliftSheafFunctor_smallEtale :
    (uliftSheafFunctor.{u + 1, u} X.smallEtaleTopology).PreservesInjectiveObjects :=
  have : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}
  have : HasSeparator (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasSeparator.{u}
  have := isGrothendieckAbelian_sheaf_smallEtaleTopology_max.{u + 1, u} X
  preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{u + 1, u + 1, u} _

end SmallEtale

end DCAG.Sheaves.UniverseLift
