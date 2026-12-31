/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsRingHomComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineChartBaseChangePresieve
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineHypercoverRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.SitesAndSheaves.GlobalSections.GlobalSectionsRingHomComposition
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic

/-!
# The ring map on global functions of a composite of morphisms of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces gives a ring map `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.  This is
functorial: the ring map of a composite is the composite of the ring maps.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardSetCompNatIso`: the isomorphism `f_* ⋙ g_* ≅ (f ≫ g)_*` for
  sheaves of sets on the small étale sites.
* `AlgebraicGeometry.Space.pushforwardModulesCompNatIso`: the same for modules.

## Main results

* `AlgebraicGeometry.Space.globalSectionsRingHomSite_comp`: the ring map of a composite.
* `AlgebraicGeometry.Space.globalSectionsRingHomSite_sq`: the ring maps of a commutative square.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (fSharpSet fSharpSetComp pushforwardModules
  pushforwardModulesCompIso moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The map `𝒪_Y ⟶ f_*𝒪_X` of the morphism of small étale ringed topoi is, on sheaves of sets,
`structureSharpSet`. -/
theorem fSharpSet_smallEtaleRingedToposModulesHom (f : X ⟶ Y) :
    fSharpSet (smallEtaleRingedToposModulesHom B S hS f) = structureSharpSet B S hS f :=
  (AlgebraicGeometry.RingedToposHom.ringFsharp_forget
    (smallEtaleRingedToposHom B S hS f)).trans (forgetRing_map_fSharp B S hS f)

/-- The isomorphism `f_* ⋙ g_* ≅ (f ≫ g)_*` for sheaves of sets on the small étale sites. -/
noncomputable def pushforwardSetCompNatIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforward ⋙
        (smallEtaleRingedToposModulesHom B S hS g).toToposHom.pushforward ≅
      (smallEtaleRingedToposModulesHom B S hS (f ≫ g)).toToposHom.pushforward :=
  smallToposMorphismTypeUComp B S hS f g

/-- The composite `𝒪_Z ⟶ g_*𝒪_Y ⟶ g_*f_*𝒪_X` for the morphisms of small étale ringed topoi, in terms
of `structureSharpSet`. -/
theorem fSharpSetComp_eq_structureSharpSet (f : X ⟶ Y) (g : Y ⟶ Z) :
    fSharpSetComp (smallEtaleRingedToposModulesHom B S hS f)
        (smallEtaleRingedToposModulesHom B S hS g) =
      structureSharpSet B S hS g ≫
        (smallEtaleDirectImage B S hS g).map (structureSharpSet B S hS f) :=
  congrArg₂ (fun a b ↦ a ≫ (smallEtaleDirectImage B S hS g).map b)
    (fSharpSet_smallEtaleRingedToposModulesHom B S hS g)
    (fSharpSet_smallEtaleRingedToposModulesHom B S hS f)

/-- The composite `𝒪_Z ⟶ g_*𝒪_Y ⟶ g_*f_*𝒪_X ≅ (f ≫ g)_*𝒪_X` is the map of `f ≫ g`. -/
theorem fSharpSetComp_smallEtaleRingedToposModulesHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    fSharpSetComp (smallEtaleRingedToposModulesHom B S hS f)
          (smallEtaleRingedToposModulesHom B S hS g) ≫
        (pushforwardSetCompNatIso B S hS f g).hom.app
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedTopos B S hS X).O).ringSheaf =
      fSharpSet (smallEtaleRingedToposModulesHom B S hS (f ≫ g)) :=
  (congrArg (fun m ↦ m ≫ (smallToposMorphismTypeUComp B S hS f g).hom.app
      (structureSetSheaf B S hS X)) (fSharpSetComp_eq_structureSharpSet B S hS f g)).trans
    (((Category.assoc _ _ _).trans (structureSharpSet_comp B S hS f g)).trans
      (fSharpSet_smallEtaleRingedToposModulesHom B S hS (f ≫ g)).symm)

/-- The isomorphism `f_* ⋙ g_* ≅ (f ≫ g)_*` for modules on the small étale ringed topoi. -/
noncomputable def pushforwardModulesCompNatIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardModules (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposModulesHom B S hS f) ⋙
        pushforwardModules (X := smallEtaleRingedTopos B S hS Y)
          (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposModulesHom B S hS g) ≅
      pushforwardModules (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposModulesHom B S hS (f ≫ g)) :=
  pushforwardModulesCompIso (smallEtaleRingedToposModulesHom B S hS f)
    (smallEtaleRingedToposModulesHom B S hS g)
    (smallEtaleRingedToposModulesHom B S hS (f ≫ g))
    (pushforwardSetCompNatIso B S hS f g)
    (fSharpSetComp_smallEtaleRingedToposModulesHom B S hS f g)

/-- The ring map `Γ(Z, 𝒪_Z) ⟶ Γ(X, 𝒪_X)` of `f ≫ g` is the composite of the ring maps of `g` and
`f`. -/
theorem globalSectionsRingHomSite_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    globalSectionsRingHomSite B S hS (f ≫ g) =
      (globalSectionsRingHomSite B S hS f).comp (globalSectionsRingHomSite B S hS g) :=
  DCAG.Cohomology.SiteModules.globalSectionsRingHom_natTrans
    (smallEtaleRingedToposModulesHom B S hS f) (smallEtaleRingedToposModulesHom B S hS g)
    (smallEtaleRingedToposModulesHom B S hS (f ≫ g))
    (pushforwardSetCompNatIso B S hS f g).hom
    (pushforwardModulesCompNatIso B S hS f g).hom
    (fun N ↦ moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
        (smallEtaleRingedToposModulesHom B S hS f)
        (smallEtaleRingedToposModulesHom B S hS g)
        (smallEtaleRingedToposModulesHom B S hS (f ≫ g))
        (pushforwardSetCompNatIso B S hS f g)
        (fSharpSetComp_smallEtaleRingedToposModulesHom B S hS f g) N)

/-- The two composites of a commutative square of algebraic spaces give the same ring map on global
functions. -/
theorem globalSectionsRingHomSite_sq {X' Y' : AlgebraicSpaces B S hS} (g' : X' ⟶ X)
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (w : g' ≫ f = f' ≫ g) :
    (globalSectionsRingHomSite B S hS g').comp (globalSectionsRingHomSite B S hS f) =
      (globalSectionsRingHomSite B S hS f').comp (globalSectionsRingHomSite B S hS g) :=
  ((globalSectionsRingHomSite_comp B S hS g' f).symm.trans
      (congrArg (globalSectionsRingHomSite B S hS (X := X') (Y := Y)) w)).trans
    (globalSectionsRingHomSite_comp B S hS f' g)

end AlgebraicGeometry.Space
