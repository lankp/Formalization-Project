/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UniverseLiftDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.BigSiteSheafCohomology
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors

public import Preliminaries.SitesAndSheaves.UniverseLiftSeparator

/-!
# The universe lift of abelian sheaves commutes with right derived functors

Let `L : Sheaf J AddCommGrpCat.{t} ⥤ Sheaf J AddCommGrpCat.{max t s}` be the universe lift of
abelian sheaves on a site. It is exact and, by
`DCAG.Sheaves.UniverseLift.preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator`, it
carries injective abelian sheaves to injective abelian sheaves. So for an additive functor `G`
out of abelian sheaves in the smaller universe and its counterpart `G'` in the larger universe,
related by `G ⋙ L' ≅ L ⋙ G'` for an exact `L'` on the targets, the right derived functors are
related in the same way: `Rᵠ G ⋙ L' ≅ L ⋙ Rᵠ G'`. Computing `Rᵠ G'` on the lift of an injective
resolution, which is an injective resolution, proves it.

The functors for which this is recorded are those built from the sites alone: direct image
along a continuous functor of sites, which on the small étale site is `j_*` and restriction to
an object `U`, and the global sections vanishing on a subobject, which on the small étale site
is `Γ_Z` for a closed subset `Z`.

## Main results

* `CategoryTheory.Functor.rightDerivedIsoOfSquare` — right derived functors along a square whose
  source side is exact and preserves injective objects and whose target side is exact.
* `DCAG.Sheaves.UniverseLift.preservesInjectiveObjects_uliftSheafFunctor_smallEtale` — on the
  small étale site of a scheme the universe lift from `u` to `u + 1` preserves injectives.

## Implementation notes

The square is stated with the lift on the *target* of `G` as an arbitrary exact functor `L'`,
so that a functor to abelian groups such as `Γ_Z` and a functor between sheaf categories such
as `j_*` are covered by one statement.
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

/-- **Right derived functors along a square.** For an exact functor `L : A ⥤ A'` preserving
injective objects, an exact functor `L' : B ⥤ B'` and additive functors `G : A ⥤ B`,
`G' : A' ⥤ B'` with `G ⋙ L' ≅ L ⋙ G'`, the right derived functors satisfy
`Rᵠ G ⋙ L' ≅ L ⋙ Rᵠ G'`. -/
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

/-- The universe lift of abelian sheaves is left exact: it is so on presheaves, where it acts
objectwise, and the forgetful functor from sheaves reflects the limits it preserves. -/
instance uliftSheafFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (uliftSheafFunctor.{s, t} J) := by
  have : PreservesFiniteLimits
      (uliftSheafFunctor.{s, t} J ⋙ sheafToPresheaf J AddCommGrpCat.{max t s}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{t} ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{s, t}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t s}]

/-- The universe lift of abelian sheaves is right exact, preserving all colimits of size `t`. -/
instance uliftSheafFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (uliftSheafFunctor.{s, t} J) :=
  have := sheafCompose_uliftFunctor_preservesColimits.{u₁, v₁, t, s} (J := J)
  PreservesColimitsOfSize.preservesFiniteColimits _

end Exactness

section SmallEtale

variable (X : AlgebraicGeometry.Scheme.{u})

/-- **On the small étale site of a scheme, the universe lift of abelian sheaves from `u` to
`u + 1` preserves injective objects.** -/
instance preservesInjectiveObjects_uliftSheafFunctor_smallEtale :
    (uliftSheafFunctor.{u + 1, u} X.smallEtaleTopology).PreservesInjectiveObjects :=
  have : HasSeparator (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    @IsGrothendieckAbelian.hasSeparator.{u} _ _ _
      (AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X
        AddCommGrpCat.{u})
  have := DCAG.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{u + 1, u + 1, u} _

end SmallEtale

end DCAG.Sheaves.UniverseLift
