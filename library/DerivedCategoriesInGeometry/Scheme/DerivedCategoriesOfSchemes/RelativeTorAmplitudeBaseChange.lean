/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude

/-!
# Tor amplitude over a base

Let `f : X ⟶ S` be a morphism of schemes. An object of `D(𝒪_X)` has Tor amplitude in `[a, b]` over
`S` if it is given by a complex whose stalks, as complexes of modules over the local rings of `S`,
have Tor amplitude in `[a, b]`.

## Main definitions

* `AlgebraicGeometry.relativeStalkComplex`: the stalk of a complex as a complex of modules over the
  local ring of the base.
* `AlgebraicGeometry.HasTorAmplitudeOver`: Tor amplitude in `[a, b]` over the base.
* `AlgebraicGeometry.pullbackRelativeStalkObjIso`: the stalk of the pullback of a complex is the
  extension of scalars of the stalk.

## Main results

* `AlgebraicGeometry.hasTorAmplitudeOver_of_iso`: Tor amplitude over the base is invariant under
  isomorphism.
* `AlgebraicGeometry.relativeStalkAmplitude_of_derivedIso`: it does not depend on the complex.

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- The stalk at `x` of a complex of `𝒪_X`-modules, as a complex of modules over the local ring of
`S` at `f(x)`. -/
noncomputable def relativeStalkComplex {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    CochainComplex (ModuleCat.{u} (S.presheaf.stalk (f.base x))) ℤ :=
  ((ModuleCat.restrictScalars (f.stalkMap x).hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)

/-- An object of `D(𝒪_X)` has Tor amplitude in `[a, b]` over `S` if it is given by a complex whose
stalks have Tor amplitude in `[a, b]` over the local rings of `S`. -/
def HasTorAmplitudeOver {X S : Scheme.{u}} (f : X ⟶ S)
    (E : DerivedCategory X.Modules) (a b : ℤ) : Prop :=
  ∃ K : CochainComplex X.Modules ℤ,
    Nonempty (DerivedCategory.Q.obj K ≅ E) ∧
      ∀ x : X, HasTorAmplitudeCanonicalLift.{u, u, u}
        (DerivedCategory.Q.obj (relativeStalkComplex f K x)) a b

/-- Tor amplitude over the base is invariant under isomorphism. -/
theorem hasTorAmplitudeOver_of_iso {X S : Scheme.{u}} {f : X ⟶ S}
    {E E' : DerivedCategory X.Modules} (e : E ≅ E') (a b : ℤ)
    (hE : HasTorAmplitudeOver f E a b) : HasTorAmplitudeOver f E' a b := by
  obtain ⟨K, ⟨eK⟩, hK⟩ := hE
  exact ⟨K, ⟨eK ≪≫ e⟩, hK⟩

/-- In the derived category `relativeStalkComplex f K x` is the restriction of scalars of the stalk
of `K` at `x`. -/
noncomputable def relativeStalkRestrictIso {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    DerivedCategory.Q.obj (relativeStalkComplex f K x) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
  ((ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategoryFactors.app
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)).symm

/-- In the derived category `relativeStalkComplex f K x` is the restriction of scalars of the
derived stalk at `x` of the class of `K`. -/
noncomputable def relativeStalkComplexDerivedIso {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) (x : X) :
    DerivedCategory.Q.obj (relativeStalkComplex f K x) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategory.obj
          (DerivedCategory.Q.obj K)) :=
  relativeStalkRestrictIso f K x ≪≫
    (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.mapIso
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.app K).symm

/-- Let the complexes `K₀` and `K` be isomorphic in `D(𝒪_X)`. If the stalks of `K₀` have Tor
amplitude in `[a, b]` over the local rings of `S`, then so have those of `K`. -/
theorem relativeStalkAmplitude_of_derivedIso {X S : Scheme.{u}} (f : X ⟶ S) (a b : ℤ)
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

/-- The stalk at `x'` of the pullback of a complex along `g'` is the extension of scalars of the
stalk at `g'(x')`, naturally in the complex. -/
noncomputable def pullbackRelativeStalkComplexIso {X' X : Scheme.{u}} (g' : X' ⟶ X)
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

/-- The stalk at `x'` of `g'^* K` is the extension of scalars of the stalk of `K` at `g'(x')`. -/
noncomputable def pullbackRelativeStalkObjIso {X' X : Scheme.{u}} (g' : X' ⟶ X)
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
