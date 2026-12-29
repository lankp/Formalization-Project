/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.BoundedComplex
public import Preliminaries.CohomologyOfSheaves.CyclesLift
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentLocal
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentTriangle
public import Preliminaries.CohomologyOfSheaves.RestrictPseudoCoherent
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# `m`-pseudo-coherence descends along an fppf covering

Let `{f_i : X_i ⟶ X}` be an fppf covering of schemes, let `E` be an object of `D(𝒪_X)` and let
`m` be an integer. Stacks 09UF says that `E` is `m`-pseudo-coherent if and only if every derived
pullback `Lf_i^*E` is.

## Main results

* `AlgebraicGeometry.RingedSpace.derivedPullbackRestrictIso`: for a commuting square of a flat
  morphism of ringed spaces with two open immersions, the derived pullback of a restriction is the
  restriction of the derived pullback.

## Implementation notes

The derived categories are the standard ones, fixed by a local instance of priority `2000`: the
locally small model is a global instance at the default priority.

## References

* [Stacks Project, Lemma 36.12.3 (Tag 09UF)](https://stacks.math.columbia.edu/tag/09UF)
* [Stacks Project, Lemma 20.47.3 (Tag 09U7)](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Lemma 20.47.9 (Tag 08DN)](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks Project, Lemma 35.7.2 (Tag 09UB)](https://stacks.math.columbia.edu/tag/09UB)
* [Stacks Project, Lemma 20.46.6 (Tag 08CD)](https://stacks.math.columbia.edu/tag/08CD)
* [Stacks Project, Definition 20.46.4 (Tag 08CB)](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TopologicalSpace DCAG.Cohomology.HigherDirectImage
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u v

attribute [local instance 2000] _root_.HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u, u}}

/-! ### Restriction and pullback across a square of open immersions -/

/-- Degreewise pullback along a morphism between two open subspaces is additive. -/
public instance pullbackBetweenOpenSubspaces_additive {U : Opens X.carrier}
    {V : Opens Y.carrier} (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (modulePullback g).Additive :=
  modulePullback_additive g

/-- Degreewise pullback along a morphism between two open subspaces, passed to homotopy
categories, has a left derived functor. -/
public instance hasLeftDerivedFunctor_pullbackOnHomotopy_openSubspaces {U : Opens X.carrier}
    {V : Opens Y.carrier} (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (pullbackOnHomotopy g).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing (restrictToOpen X U)))
        (ComplexShape.up ℤ)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy g

/-- Restriction to an open subspace followed by pullback along a morphism of open subspaces is
additive. -/
public theorem restrictCompPullback_additive (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (restrictModules.{u, u} X U ⋙ modulePullback g).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _ (restrictModules.{u, u} X U)
    (restrictModules_additive X U) _ _ _ (modulePullback g) (modulePullback_additive g)

/-- Pullback along a morphism of ringed spaces followed by restriction to an open subspace is
additive. -/
public theorem pullbackCompRestrict_additive (f : Y ⟶ X) (V : Opens Y.carrier) :
    (modulePullback f ⋙ restrictModules.{u, u} Y V).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _ (modulePullback f) (modulePullback_additive f) _ _ _
    (restrictModules.{u, u} Y V) (restrictModules_additive Y V)

/-- **Restriction commutes with pullback across a commuting square of open immersions.** Let
`f : Y ⟶ X` be a morphism of ringed spaces, let `U` be an open of `X`, let `V` be an open of `Y`
and let `g : Y|_V ⟶ X|_U` be a morphism with `g ≫ j_U = j_V ≫ f`. Then restricting an
`𝒪_X`-module to `U` and pulling it back along `g` agrees with pulling it back along `f` and
restricting to `V`, naturally in the module. -/
public def restrictPullbackSquareIso (f : Y ⟶ X) (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f) :
    restrictModules.{u, u} X U ⋙ modulePullback g ≅
      modulePullback f ⋙ restrictModules.{u, u} Y V :=
  Functor.isoWhiskerRight (KFlatDerivedPullback.restrictModulesIsoPullback X U)
      (modulePullback g) ≪≫
    DCAG.DerivedPullback.Composition.modulePullbackComp g (openSubspaceInclusion X U) ≪≫
    eqToIso (congrArg (fun m : restrictToOpen Y V ⟶ X => modulePullback m) hsq) ≪≫
    (DCAG.DerivedPullback.Composition.modulePullbackComp
      (openSubspaceInclusion Y V) f).symm ≪≫
    Functor.isoWhiskerLeft (modulePullback f)
      (KFlatDerivedPullback.restrictModulesIsoPullback Y V).symm

/-- **Restriction commutes with pullback across a square of open immersions, degreewise on
complexes.** This is `AlgebraicGeometry.RingedSpace.restrictPullbackSquareIso` carried through
`CategoryTheory.NatIso.mapHomologicalComplex` and evaluated at the complex. -/
public def restrictComplexPullbackSquareIso (f : Y ⟶ X) (U : Opens X.carrier)
    (V : Opens Y.carrier) (g : restrictToOpen Y V ⟶ restrictToOpen X U)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f)
    (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    ((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (restrictComplex K U) ≅
      restrictComplex
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) V :=
  (@NatIso.mapHomologicalComplex ℤ _ _ _ _ _ _ _ _
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (restrictCompPullback_additive U V g))
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (pullbackCompRestrict_additive f V))
    (restrictPullbackSquareIso f U V g hsq) (ComplexShape.up ℤ)).app K

/-! ### The derived pullback along a flat morphism -/

/-- **Along a flat morphism the derived pullback of a complex is its degreewise pullback.** -/
public def derivedPullbackQIso (f : Y ⟶ X) (hf : AlgebraicGeometry.IsFlat f)
    (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (derivedPullback f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  letI : PreservesFiniteLimits (modulePullback f) :=
    preservesFiniteLimits_modulePullback_of_isFlat f hf
  letI : PreservesFiniteColimits (modulePullback f) := preservesFiniteColimits_modulePullback f
  (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso f).app (DerivedCategory.Q.obj K) ≪≫
    ((modulePullback f).mapDerivedCategoryFactors).app K

/-- **The derived pullback of a derived restriction is the derived restriction of the derived
pullback**, across a commuting square of a flat morphism `f : Y ⟶ X` with the open immersions of
an open `U` of `X` and an open `V` of `Y`, the morphism `g : Y|_V ⟶ X|_U` being flat as well:
`Lg^*(E|_U) ≅ (Lf^*E)|_V`. -/
public def derivedPullbackRestrictIso (f : Y ⟶ X) (hf : AlgebraicGeometry.IsFlat f)
    (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U) (hg : AlgebraicGeometry.IsFlat g)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f)
    (E : DerivedCategory (OXMod.{u, u} X)) :
    (derivedPullback g).obj ((derivedRestrictModules X U).obj E) ≅
      (derivedRestrictModules Y V).obj ((derivedPullback f).obj E) :=
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := Functor.objObjPreimageIso DerivedCategory.Q E
  (derivedPullback g).mapIso ((derivedRestrictModules X U).mapIso e.symm) ≪≫
    (derivedPullback g).mapIso (derivedRestrictModulesObjQIso X U K) ≪≫
    derivedPullbackQIso g hg (restrictComplex K U) ≪≫
    DerivedCategory.Q.mapIso (restrictComplexPullbackSquareIso f U V g hsq K) ≪≫
    (derivedRestrictModulesObjQIso Y V
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    (derivedRestrictModules Y V).mapIso (derivedPullbackQIso f hf K).symm ≪≫
    (derivedRestrictModules Y V).mapIso ((derivedPullback f).mapIso e)

end AlgebraicGeometry.RingedSpace

namespace DCAG.Cohomology.PseudoCoherence.FlatDescent

open AlgebraicGeometry.RingedSpace

variable {X Y : Scheme.{u}}

/-! ### A flat, surjective morphism of schemes locally of finite presentation -/

/-- A flat morphism of schemes is flat as a morphism of ringed spaces. -/
public theorem isFlat_toShHom (f : Y ⟶ X) [Flat f] :
    AlgebraicGeometry.IsFlat f.toLRSHom.toShHom := fun x => Flat.stalkMap f x

/-- The restriction `f|_U : f^{-1}(U) ⟶ U` of a surjective morphism of schemes to an open
subscheme of its target is surjective. -/
public instance surjective_morphismRestrict (f : Y ⟶ X) [Surjective f] (U : X.Opens) :
    Surjective (f ∣_ U) :=
  ⟨fun y => by
    obtain ⟨x, hx⟩ := f.surjective y.1
    exact ⟨⟨x, show f x ∈ U from hx ▸ y.2⟩,
      Subtype.ext ((morphismRestrict_base_coe f U _).trans hx)⟩⟩

/-- The morphism of ringed spaces underlying `f.resLE U V hVU`, followed by the inclusion of
`U`, is the inclusion of `V` followed by `f`. -/
public theorem resLE_square (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hVU : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V hVU).toLRSHom.toShHom ≫ openSubspaceInclusion X.toRingedSpace U =
      openSubspaceInclusion Y.toRingedSpace V ≫ f.toLRSHom.toShHom :=
  congrArg (fun h : V.toScheme ⟶ X => h.toLRSHom.toShHom) (f.resLE_comp_ι hVU)

end DCAG.Cohomology.PseudoCoherence.FlatDescent

end
