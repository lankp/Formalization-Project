/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/LowerShriekCovariance.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.LowerShriekAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeCategory
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine

/-!
# The pullback of bounded coherent complexes along a flat morphism

Let `h : U ⟶ X` be a flat morphism of schemes with `U` locally Noetherian. The derived pullback
along `h` maps `D^b_{Coh}(𝒪_X)` into `D^b_{Coh}(𝒪_U)`.

## Main definitions

* `AlgebraicGeometry.boundedCoherentPullback`: `h^* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_U)` for `h` flat.
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.uliftCategory

universe v u u₁ u₂ u₃ u₄ u₅ u₆

namespace AlgebraicGeometry

open DCAG.Duality DCAG.Duality.TwistedInverseImageDuality
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 10000] CategoryTheory.Functor.hasLeftKanExtension_of_type
  CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_type
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] DCAG.AssociatedSheaf.abelianModulesRingSheaf

variable {S : Scheme.{u}} [IsNoetherian S] {U X Y : FTS S}

section Flat

variable {U' X' : Scheme.{u}} (h : U' ⟶ X') [Flat h]

attribute [local instance] preservesFiniteLimits_modulesPullback_of_flat
  preservesFiniteColimits_modulesPullback

/-- Flat pullback preserves `D^b_{Coh}`. -/
theorem mem_boundedCoherentDerived_pullback [IsLocallyNoetherian U']
    (L : DerivedCategory X'.Modules)
    (hL : boundedCoherentDerived X' L) :
    boundedCoherentDerived U' ((Scheme.Modules.pullback h).mapDerivedCategory.obj L) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hL
  have e := fun i ↦ ((Scheme.Modules.pullback h).mapDerivedCategoryHomologyIso i).app L
  refine ⟨⟨⟨a, fun i hi ↦ ?_⟩, ⟨b, fun i hi ↦ ?_⟩⟩, fun i ↦ ?_⟩
  · exact ((Scheme.Modules.pullback h).map_isZero (ha i hi)).of_iso (e i)
  · exact ((Scheme.Modules.pullback h).map_isZero (hb i hi)).of_iso (e i)
  · have : ((DerivedCategory.homologyFunctor X'.Modules i).obj L).IsCoherent := hc i
    exact (coherentInModules U').prop_of_iso (e i).symm (isCoherent_pullback h _)

/-- `h^* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_U)` for a flat morphism `h : U ⟶ X` with `U` locally
Noetherian: the exact pullback of modules, on derived categories. -/
abbrev boundedCoherentPullback [IsLocallyNoetherian U'] :
    BoundedCoherentDerived X' ⥤ BoundedCoherentDerived U' :=
  (boundedCoherentDerived U').lift
    ((boundedCoherentDerived X').ι ⋙ (Scheme.Modules.pullback h).mapDerivedCategory)
    fun L ↦ mem_boundedCoherentDerived_pullback h L.obj L.property

/-- For `h` flat, `Lh^*` is `h^*` on `D^b_{Coh}`, at the standard model. -/
def boundedCoherentPullbackPullIso [IsLocallyNoetherian U'] :
    (boundedCoherentDerived X').ι ⋙ pull h ≅
      boundedCoherentPullback h ⋙ (boundedCoherentDerived U').ι :=
  haveI : PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback h.toLRSHom.toShHom) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.pullback h))
  haveI : PreservesFiniteColimits
      (RingedSpaceModuleAdjunction.modulePullback h.toLRSHom.toShHom) :=
    inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.pullback h))
  Functor.isoWhiskerLeft (boundedCoherentDerived X').ι
    (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso h.toLRSHom.toShHom)

end Flat

end AlgebraicGeometry
