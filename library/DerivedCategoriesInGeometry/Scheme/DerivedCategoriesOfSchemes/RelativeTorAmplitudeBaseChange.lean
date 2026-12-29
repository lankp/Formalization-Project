/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Perfect.BaseChangeStalkCartesian
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude over the base, and Tor-independent base change

Let `f : X ⟶ S` be a morphism of schemes. An object `E` of `D(𝒪_X)` has *Tor amplitude in
`[a,b]` over `S`* when, at every point `x` of `X`, the stalk complex of a representative of `E`
has Tor amplitude in `[a,b]` as a complex of modules over the local ring `𝒪_{S,f(x)}`. This is
the stalkwise reading of Tor amplitude as a complex of `f⁻¹𝒪_S`-modules.

For a cartesian square of schemes whose two morphisms to the base are Tor independent, derived
pullback preserves Tor amplitude over the base, and the derived pullback of an `𝒪_X`-module flat
over the base is its ordinary pullback.

## Main definitions

* `AlgebraicGeometry.relativeStalkComplex`: the stalk complex of a complex of `𝒪_X`-modules at a
  point, read as a complex of modules over the local ring of the base.
* `AlgebraicGeometry.HasTorAmplitudeOver`: Tor amplitude over the base.

## Implementation notes

Tor amplitude of a single stalk complex is `DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift`,
the canonical Tor amplitude of the lift of the complex to the next module universe; that is the
form in which the ring-level transfer across a Tor-independent square of local rings is stated,
and `AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_moduleLift` and
`..._of_moduleLift` pass between it and the one-universe statement.

The predicate asks for *some* complex representing `E` whose stalk complexes have the bound;
`relativeStalkAmplitude_of_derivedIso` shows this does not depend on the representative, since
the stalk functor and restriction of scalars are both exact and therefore descend to the derived
categories compatibly with `DerivedCategory.Q`.

The proof of the base-change statement replaces the given representative by a K-flat one, on
which derived pullback is degreewise pullback
(`DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat`)
and whose stalk complexes are K-flat over the local rings
(`AlgebraicGeometry.kFlat_modulesStalkFunctor`). At a point `x'` upstairs the stalk of the
degreewise pullback is the extension of scalars of the stalk downstairs along the germ map
(`DCAG.ModuleSkyscraper.pullbackStalkIso`, Stacks 0098), and the ring-level transfer across the
square of local rings is
`AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_stalk_of_cartesian`.

For a module flat over the base the same K-flat resolution is used, and the content is that it
stays a resolution after pullback: that is checked at the stalks, where it is
`RingTheory.TorIndependence.quasiIso_extendScalars_of_flat_of_flat`, with the flat `T`-algebra
supplied by `AlgebraicGeometry.BaseChangeStalk.cartesian_stalk_tensor_flat`. Invertibility of
the comparison then propagates from the resolution to the module.

## References

* [Stacks Project, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- The stalk at `x` of a complex of `𝒪_X`-modules, read degreewise as a complex of modules over
the local ring of the base at `f(x)` along the germ map of `f`. -/
public noncomputable def relativeStalkComplex {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    CochainComplex (ModuleCat.{u} (S.presheaf.stalk (f.base x))) ℤ :=
  ((ModuleCat.restrictScalars (f.stalkMap x).hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)

/-- **Tor amplitude in `[a,b]` over the base.** An object of `D(𝒪_X)` has Tor amplitude in
`[a,b]` relative to `f : X ⟶ S` when it is represented by a complex all of whose stalk
complexes, viewed over the local rings of `S`, have Tor amplitude in `[a,b]`. -/
public def HasTorAmplitudeOver {X S : Scheme.{u}} (f : X ⟶ S)
    (E : DerivedCategory X.Modules) (a b : ℤ) : Prop :=
  ∃ K : CochainComplex X.Modules ℤ,
    Nonempty (DerivedCategory.Q.obj K ≅ E) ∧
      ∀ x : X, HasTorAmplitudeCanonicalLift.{u, u, u}
        (DerivedCategory.Q.obj (relativeStalkComplex f K x)) a b

/-- Tor amplitude over the base is a property of the isomorphism class: the representing complex
is unchanged and its comparison isomorphism is composed with the given one. -/
public theorem hasTorAmplitudeOver_of_iso {X S : Scheme.{u}} {f : X ⟶ S}
    {E E' : DerivedCategory X.Modules} (e : E ≅ E') (a b : ℤ)
    (hE : HasTorAmplitudeOver f E a b) : HasTorAmplitudeOver f E' a b := by
  obtain ⟨K, ⟨eK⟩, hK⟩ := hE
  exact ⟨K, ⟨eK ≪≫ e⟩, hK⟩

/-- Restriction of scalars along the germ map of `f` is exact, so it descends to the derived
categories compatibly with `DerivedCategory.Q`: the relative stalk complex of `K` at `x` is the
restriction of scalars of the stalk complex of `K` at `x`. -/
public noncomputable def relativeStalkRestrictIso {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    DerivedCategory.Q.obj (relativeStalkComplex f K x) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
  ((ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategoryFactors.app
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)).symm

/-- The image of `relativeStalkComplex f K x` in the derived category is the value at
`DerivedCategory.Q.obj K` of the derived functor induced by the stalk functor followed by
restriction of scalars. Both functors are exact, so each descends to derived categories
compatibly with `DerivedCategory.Q`. -/
public noncomputable def relativeStalkComplexDerivedIso {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    DerivedCategory.Q.obj (relativeStalkComplex f K x) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategory.obj
          (DerivedCategory.Q.obj K)) :=
  relativeStalkRestrictIso f K x ≪≫
    (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.mapIso
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.app K).symm

/-- Tor amplitude of the relative stalk complexes does not depend on the complex chosen to
represent an object of `D(𝒪_X)`. -/
public theorem relativeStalkAmplitude_of_derivedIso {X S : Scheme.{u}} (f : X ⟶ S) (a b : ℤ)
    {K₀ K : CochainComplex X.Modules ℤ}
    (e : DerivedCategory.Q.obj K₀ ≅ DerivedCategory.Q.obj K)
    (hK₀ : ∀ x : X, HasTorAmplitudeCanonicalLift.{u, u, u}
      (DerivedCategory.Q.obj (relativeStalkComplex f K₀ x)) a b) :
    ∀ x : X, HasTorAmplitudeCanonicalLift.{u, u, u}
      (DerivedCategory.Q.obj (relativeStalkComplex f K x)) a b := by
  intro x
  refine hasTorAmplitudeCanonical_of_iso
    ((moduleLift.{u, u, u} (S.presheaf.stalk (f.base x))).mapDerivedCategory.mapIso
      (relativeStalkComplexDerivedIso f K₀ x ≪≫
        (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.mapIso
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategory.mapIso e) ≪≫
        (relativeStalkComplexDerivedIso f K x).symm)) a b (hK₀ x)

/-- **Stacks 0098 degreewise, in the local-ring spelling.** Taking a complex of `𝒪_X`-modules
degreewise to its pullback along `g' : X' ⟶ X` and then to its stalk complex at `x'` is taking
its stalk complex at `g'(x')` and then extending scalars along the germ map of `g'`. -/
public noncomputable def pullbackRelativeStalkComplexIso {X' X : Scheme.{u}} (g' : X' ⟶ X)
    (x' : X') :
    (Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (DCAG.ModuleSkyscraper.modulesStalkFunctor X' x').mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      (DCAG.ModuleSkyscraper.modulesStalkFunctor X (g'.base x')).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        (ModuleCat.extendScalars (g'.stalkMap x').hom).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
    NatIso.mapHomologicalComplex (DCAG.ModuleSkyscraper.pullbackStalkIso g' x').symm
      (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm

/-- `pullbackRelativeStalkComplexIso` evaluated at a complex. -/
public noncomputable def pullbackRelativeStalkObjIso {X' X : Scheme.{u}} (g' : X' ⟶ X)
    (x' : X') (K : CochainComplex X.Modules ℤ) :
    ((DCAG.ModuleSkyscraper.modulesStalkFunctor X' x').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((ModuleCat.extendScalars (g'.stalkMap x').hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((DCAG.ModuleSkyscraper.modulesStalkFunctor X (g'.base x')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  (pullbackRelativeStalkComplexIso g' x').app K

end AlgebraicGeometry

end
