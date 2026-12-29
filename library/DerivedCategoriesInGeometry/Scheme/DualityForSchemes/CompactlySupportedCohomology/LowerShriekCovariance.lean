/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/LowerShriekCovariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Monotone.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ShriekTrianglesData
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.LowerShriekAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompactificationMap
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward

/-!
# Covariance of compactly supported cohomology for open immersions and étale morphisms

In Situation [Stacks, Tag 0F42] let `f : X ⟶ Y` be a morphism of `FTS_S`.

* For an open `U ⊆ X` and `g = f|_U` there is a canonical morphism `Rg_!(K|_U) ⟶ Rf_! K`,
  functorial in `K` in `D^b_{Coh}(𝒪_X)` ([Stacks, Tag 0G56]).
* More generally, for an étale `h : U ⟶ X` and `g = f ∘ h` there is a canonical morphism
  `Rg_!(h^* K) ⟶ Rf_! K`, functorial in `K` ([Stacks, Tag 0G57]).

Both are defined as in the source: a morphism of pro-objects into which every `L` of
`D^b_{Coh}(𝒪_Y)` maps is the same as a transformation of the functors `Hom(-, L)` ([Stacks, Tag
0G2X]), and by [Stacks, Tag 0G51] the transformation is

`Hom(Rf_! K, L) = Hom_X(K, f^! L) ⟶ Hom_U(h^* K, h^* f^! L) = Hom_U(h^* K, g^! L)
  = Hom(Rg_!(h^* K), L)`,

with `g^! = j^* ∘ f^!` by the construction of `f^!` for an open immersion `j`, and
`h^* f^! = h^! f^! = g^!` by [Stacks, Tag 0FWI] and [Stacks, Tag 0ATX] for `h` étale.

## Main definitions

* `AlgebraicGeometry.boundedCoherentPullback`: `h^* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_U)` for `h`
  flat.

## References

* [Stacks Project, Tag 0G56](https://stacks.math.columbia.edu/tag/0G56)
* [Stacks Project, Tag 0G57](https://stacks.math.columbia.edu/tag/0G57)
* [Stacks Project, Tag 0G51](https://stacks.math.columbia.edu/tag/0G51)
* [Stacks Project, Tag 0G2X](https://stacks.math.columbia.edu/tag/0G2X)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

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

/-- **Flat pullback preserves `D^b_{Coh}`**: `h^*` is exact, so it commutes with the cohomology
sheaves; it preserves vanishing and carries coherent modules to coherent modules
([Stacks, Tag 0EBF]). -/
theorem mem_boundedCoherentDerived_pullback [IsLocallyNoetherian U']
    (L : DerivedCategory X'.Modules)
    (hL : boundedCoherentDerived X' L) :
    boundedCoherentDerived U' ((Scheme.Modules.pullback h).mapDerivedCategory.obj L) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hL
  have e := fun i => ((Scheme.Modules.pullback h).mapDerivedCategoryHomologyIso i).app L
  refine ⟨⟨⟨a, fun i hi => ?_⟩, ⟨b, fun i hi => ?_⟩⟩, fun i => ?_⟩
  · exact ((Scheme.Modules.pullback h).map_isZero (ha i hi)).of_iso (e i)
  · exact ((Scheme.Modules.pullback h).map_isZero (hb i hi)).of_iso (e i)
  · have : ((DerivedCategory.homologyFunctor X'.Modules i).obj L).IsCoherent := hc i
    exact (coherentInModules U').prop_of_iso (e i).symm (isCoherent_pullback h _)

/-- **`h^* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_U)`** for a flat morphism `h : U ⟶ X` with `U` locally
Noetherian: the exact pullback of modules, on derived categories. -/
abbrev boundedCoherentPullback [IsLocallyNoetherian U'] :
    BoundedCoherentDerived X' ⥤ BoundedCoherentDerived U' :=
  (boundedCoherentDerived U').lift
    ((boundedCoherentDerived X').ι ⋙ (Scheme.Modules.pullback h).mapDerivedCategory)
    fun L => mem_boundedCoherentDerived_pullback h L.obj L.property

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
