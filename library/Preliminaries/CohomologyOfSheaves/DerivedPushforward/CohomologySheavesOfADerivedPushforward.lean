/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CohomologySheavesOfADerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology sheaves of an unbounded derived pushforward

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces and let `K` be an object of the
unbounded derived category `D(𝒪_X)`. Then the `i`-th cohomology sheaf of `Rf_* K` is the sheaf
associated to the presheaf

`V ↦ H^i(f⁻¹ V, K) = H^i(V, Rf_* K)`.

The presheaf is `derivedPreimageCohomologyPresheaf`, the degree-`i` cohomology of the derived
sections of `Rf_* K` over all opens of `Y`, with its restriction maps. All three statements below
are natural isomorphisms of functors on `D(𝒪_X)`.

## Main definitions

* `DCAG.Cohomology.UnboundedHigherDirectImage.derivedPreimageCohomologyPresheaf`: the presheaf
  `V ↦ H^i(f⁻¹ V, K)` on `Y`, with its restriction maps.

## Main results

* `DCAG.Cohomology.UnboundedHigherDirectImage.preimageCohomologyIso`: the displayed equality
  `H^i(f⁻¹ V, K) = H^i(V, Rf_* K)`, as a natural isomorphism in `K`.
* `DCAG.Cohomology.UnboundedHigherDirectImage.preimageCohomologyEvaluationIso`: the value of
  `derivedPreimageCohomologyPresheaf` on an open `V` is `H^i(f⁻¹ V, K)`.
* `DCAG.Cohomology.UnboundedHigherDirectImage.higherDirectImageIsoSheafifyPreimageCohomology`:
  the `i`-th cohomology sheaf of `Rf_* K` is the sheafification of that presheaf.

## References

* [Stacks Project, Tag 0D5X](https://stacks.math.columbia.edu/tag/0D5X)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0BKJ](https://stacks.math.columbia.edu/tag/0BKJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)
open DCAG.Cohomology.DerivedSectionsLeray
  (derivedSectionsOverOpen derivedPreimageSections derivedSectionsPushforwardIso)

namespace DCAG.Cohomology.UnboundedHigherDirectImage

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Sheaves of modules on a ringed space form a Grothendieck abelian category, in the module
universe of the space. -/
@[ega "0 12.4.1" "more general"]
local instance isGrothendieckAbelian_moduleSheaves (Y : RingedSpace.{u, u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing Y)) :=
  SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing Y)

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The presheaf `V ↦ H^i(f⁻¹ V, K)` on `Y`, together with its restriction maps: the degree-`i`
cohomology presheaf of `Rf_* K`. -/
abbrev derivedPreimageCohomologyPresheaf
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) (i : ℤ) :
    PresheafOfModules.{u} (structureSheafRing Y).obj :=
  (DerivedCategory.homologyFunctor (PresheafOfModules.{u} (structureSheafRing Y).obj) i).obj
    ((DCAG.Cohomology.HypercohomologyEdge.derivedSectionsPresheaf (structureSheafRing Y)).obj
      ((derivedPushforward f).obj K))

/-- Cohomology over the inverse image `f⁻¹ V` agrees with cohomology over `V` after derived
pushforward: `H^i(f⁻¹ V, K) = H^i(V, Rf_* K)`, naturally in `K`. -/
@[stacks 0D5X "preimage formula"]
def preimageCohomologyIso (V : Opens Y.carrier) (i : ℤ) :
    derivedPreimageSections f V ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i ≅
      derivedPushforward f ⋙ derivedSectionsOverOpen Y V ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i :=
  Functor.isoWhiskerRight (derivedSectionsPushforwardIso f V).symm
    (DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i)

/-- The value on an open `V ⊆ Y` of the presheaf `derivedPreimageCohomologyPresheaf` is the
hypercohomology `H^i(f⁻¹ V, K)` of `K` over the inverse image of `V`, naturally in `K`. -/
@[stacks 0D5X "values on opens"]
def preimageCohomologyEvaluationIso (V : Opens Y.carrier) (i : ℤ) :
    derivedPushforward f ⋙
        DCAG.Cohomology.HypercohomologyEdge.derivedSectionsPresheaf (structureSheafRing Y) ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u} (structureSheafRing Y).obj) i ⋙
        PresheafOfModules.evaluation (structureSheafRing Y).obj (op V) ≅
      derivedPreimageSections f V ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i :=
  Functor.isoWhiskerLeft (derivedPushforward f)
      (DCAG.Cohomology.HypercohomologyEdge.sectionsEvaluationIso (structureSheafRing Y) V i) ≪≫
    Functor.isoWhiskerRight (derivedSectionsPushforwardIso f V)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i)

/-- The `i`-th cohomology sheaf of `Rf_* K` is the sheaf associated to the presheaf
`V ↦ H^i(f⁻¹ V, K)`, naturally in `K`. -/
@[stacks 0D5X "associated sheaf"]
def higherDirectImageIsoSheafifyPreimageCohomology (i : ℤ) :
    derivedPushforward f ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i ≅
      derivedPushforward f ⋙
        DCAG.Cohomology.HypercohomologyEdge.derivedSectionsPresheaf (structureSheafRing Y) ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u} (structureSheafRing Y).obj) i ⋙
        PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj) :=
  (Functor.isoWhiskerLeft (derivedPushforward f)
    (DCAG.Cohomology.HypercohomologyEdge.sheafificationCohomologyPresheafIso
      (structureSheafRing Y) i)).symm

end DCAG.Cohomology.UnboundedHigherDirectImage

end
