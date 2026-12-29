/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/TorIndependentDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackGeometricFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RelativeTorAmplitudeDerivedStalks
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Sheaf.StalkBaseChangeMate
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceUniverseChange
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparisonPullback
import Preliminaries.Tags.StacksAttribute

/-!
# Tor-independent base change of algebraic spaces and the derived pullback

Let `S` be a scheme and let

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

be a cartesian square of algebraic spaces over `S` with `g` and `f` Tor independent.  Stacks
0DKD says:

1. if `E ∈ D(𝒪_X)` has Tor amplitude in `[a, b]` as a complex of `f⁻¹𝒪_Y`-modules, then
   `L(g')^*E` has Tor amplitude in `[a, b]` as a complex of `f'⁻¹𝒪_{Y'}`-modules;
2. if `𝒢` is an `𝒪_X`-module flat over `Y`, then `L(g')^*𝒢 = (g')^*𝒢`.

## Main results

* `hasTorAmplitude_derivedScalarRestriction_smallEtaleDerivedModulePullback`, in the namespace
  `AlgebraicGeometry.Space`: **Stacks 0DKD (1)**.

## Implementation notes

The proof is the source's: Tor amplitude and flatness are read at the geometric points of `X'`
(Stacks 0DJJ and 04K5).  `E` has cohomology in degrees at most `b`, so it is represented by a
bounded above complex `P` of flat `𝒪_X`-modules, which computes `L(g')^*` (Stacks 06YY) and has
K-flat stalk complexes.  At a geometric point `x̄'` of `X'` over `x̄` the stalk of `(g')^*P` is
`P_{x̄} ⊗ 𝒪_{X', x̄'}` (Stacks 05V5), the stalk of `f⁻¹𝒪_Y` is `𝒪_{Y, ȳ}`, and the ring-level
statements for the Tor-independent square of stalk rings — Stacks 0661 and 066L — finish the
argument.  Those ring-level statements need the stalk rings of the four corners in one
universe, so the square of rings is the square of stalks of the structure sheaves at the points
of the small étale sites, in the universe of the schemes; the Tor independence of Stacks 08IP
and the cartesian flatness `AlgebraicGeometry.Space.cartesian_etaleStalk_tensor_flat` are stated
for the étale local rings of Stacks 04KG, one universe up, and are transported along
`AlgebraicGeometry.Space.pointStalkRingEquiv`.

Tor amplitude over `f⁻¹𝒪_Y` is measured against an arbitrary derived tensor product datum on the
ringed site `(X_étale, f⁻¹𝒪_Y)`, as everywhere in this development; by Stacks 08G1 it does not
depend on the datum.  Flatness over `Y` is Stacks 05VV, which the source defines for
quasi-coherent modules; the geometric-point statement needs no quasi-coherence.

## References

* [Stacks Project, Tag 0DKD](https://stacks.math.columbia.edu/tag/0DKD)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 066L](https://stacks.math.columbia.edu/tag/066L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
  CategoryTheory.sheafCompose

/- The base's
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RelativeTorAmplitudeDerivedStalks`,
imported for `AlgebraicGeometry.Space.scalarRestrictionStalkIso`, brings the global instance
`DCAG.Cohomology.SiteModules.moduleSheavesAbelian` into scope; it gives `Abelian` for these
categories of modules at a universe join that is never the one used here, so it is switched off
as in that file. -/
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section RelativeStalk

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The stalk of `f⁻¹𝒪_Y` at the point of the small étale site of `X` given by `x̄`. -/
abbrev relativeStalkRing : CommRingCat.{u} :=
  DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2) (inverseImageRingedSite B S hS f).O.obj

/-- The stalk at `x̄` of the structure map `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
abbrev relativeStalkMap :
    relativeStalkRing f x →+*
      DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj :=
  DCAG.SitePointBaseChange.stalkRingHom (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
    (etaleSitePoint B S hS X.1 x X.2)

/-- The stalk of `f⁻¹𝒪_Y` at `x̄` is the étale local ring of `Y` at `f ∘ x̄`. -/
def relativeStalkRingEquiv :
    relativeStalkRing f x ≃+* etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x) :=
  ((smallEtaleInverseImageFiberRingIso B S hS f x).app
      (smallEtaleRingedTopos B S hS Y).O).symm.commRingCatIsoToRingEquiv.trans
    (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x))

/-- Read on the étale local rings, the stalk of `f⁻¹𝒪_Y ⟶ 𝒪_X` at `x̄` is the canonical
homomorphism of Stacks 04NG. -/
theorem pointStalkRingEquiv_relativeStalkMap (r : relativeStalkRing f x) :
    pointStalkRingEquiv B S hS X x (relativeStalkMap f x r) =
      etaleLocalRingMap X.2 f.hom x (relativeStalkRingEquiv f x r) := by
  rw [← stalkStructureMapAsEtaleLocalRingMap_eq]
  let e := (smallEtaleInverseImageFiberRingIso B S hS f x).app (smallEtaleRingedTopos B S hS Y).O
  change _ = pointStalkRingEquiv B S hS X x ((stalkStructureMap B S hS f x).hom
    ((pointStalkRingEquiv B S hS Y _).symm (pointStalkRingEquiv B S hS Y _ (e.inv.hom r))))
  have h1 : (pointStalkRingEquiv B S hS Y _).symm
      (pointStalkRingEquiv B S hS Y _ (e.inv.hom r)) = e.inv.hom r :=
    RingEquiv.symm_apply_apply _ _
  refine congrArg (pointStalkRingEquiv B S hS X x) ?_
  refine Eq.trans ?_ (congrArg (stalkStructureMap B S hS f x).hom h1).symm
  have h2 : e.inv ≫ stalkStructureMap B S hS f x =
      ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := CommRingCat.{u})).map
        (smallEtaleRingedToposHom B S hS f).fSharpInverseImage :=
    e.inv_hom_id_assoc _
  exact (congrArg (fun φ => φ.hom r) h2).symm

end RelativeStalk

section Square

variable {X' X Y' Y : AlgebraicSpaces B S hS} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) (x' : GeometricPoint B S hS X'.1)

/-- The homomorphism `(f⁻¹𝒪_Y)_{x̄} ⟶ (f'⁻¹𝒪_{Y'})_{x̄'}` of the bottom row of the square of
stalk rings at `x̄'`: the canonical homomorphism `𝒪_{Y, ȳ} ⟶ 𝒪_{Y', ȳ'}` of Stacks 04NG,
read through `relativeStalkRingEquiv`.  Only the commutativity `w` of the square is used. -/
def relativeBaseStalkMap (w : g' ≫ f = f' ≫ g) :
    relativeStalkRing f (geometricPointMap g'.hom x') →+* relativeStalkRing f' x' :=
  (relativeStalkRingEquiv f' x').symm.toRingHom.comp
    (((eqToHom (congrArg (etaleLocalRing B S hS Y.1)
        (congrArg (fun k : X' ⟶ Y => geometricPointMap k.hom x') w)) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom).comp
      (relativeStalkRingEquiv f (geometricPointMap g'.hom x')).toRingHom)

/-- Read through `relativeStalkRingEquiv`, `relativeBaseStalkMap` is the canonical homomorphism
`𝒪_{Y, ȳ} ⟶ 𝒪_{Y', ȳ'}` of étale local rings. -/
theorem relativeStalkRingEquiv_relativeBaseStalkMap (w : g' ≫ f = f' ≫ g)
    (r : relativeStalkRing f (geometricPointMap g'.hom x')) :
    relativeStalkRingEquiv f' x' (relativeBaseStalkMap g' f' f g x' w r) =
      (eqToHom (congrArg (etaleLocalRing B S hS Y.1)
        (congrArg (fun k : X' ⟶ Y => geometricPointMap k.hom x') w)) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom
        (relativeStalkRingEquiv f (geometricPointMap g'.hom x') r) :=
  RingEquiv.apply_symm_apply _ _

end Square

section ModuleStalks

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The stalk complex at `x̄` of a complex of `𝒪_X`-modules, over `(𝒪_X)_{x̄}`. -/
abbrev stalkComplex (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    CochainComplex (ModuleCat.{u} (DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O.obj)) ℤ :=
  ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The stalk complex at `x̄` of a complex read over `f⁻¹𝒪_Y` is the restriction of scalars of
its stalk complex along the stalk of `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
def scalarRestrictionRelativeStalkComplexIso
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (inverseImageRingedSite B S hS f).O
    ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
        (inverseImageRingedSite B S hS f).O).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((scalarRestriction B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((ModuleCat.restrictScalars (relativeStalkMap f x)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (stalkComplex x K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (scalarRestrictionStalkIso _ _ _ f x).app (K.X i))
    (fun i j _ => by
      simp only [Functor.mapHomologicalComplex_obj_d, Iso.app_hom]
      exact ((scalarRestrictionStalkIso _ _ _ f x).hom.naturality (K.d i j)).symm)

/-- The derived stalk at `x̄` of a complex read over `f⁻¹𝒪_Y` is the restriction of scalars of
its stalk complex along the stalk of `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
def derivedRelativeStalkIso (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    (DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
        (inverseImageRingedSite B S hS f).O).obj
        ((derivedScalarRestriction B S hS f).obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (relativeStalkMap f x)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (stalkComplex x K)) :=
  (DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
      (inverseImageRingedSite B S hS f).O).mapIso
      ((derivedScalarRestrictionFactors B S hS f).app K) ≪≫
    (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (inverseImageRingedSite B S hS f).O).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso (scalarRestrictionRelativeStalkComplexIso f x K)

end ModuleStalks

section PullbackStalks

variable {X' X : AlgebraicSpaces B S hS} (g' : X' ⟶ X) (x' : GeometricPoint B S hS X'.1)

/-- The pullback of modules from which the derived pullback of Stacks 06YY is built is the
pullback of modules `AlgebraicGeometry.Space.modulePullback` of Stacks 03LU. -/
theorem pullbackModules_smallEtaleRingedToposHom :
    (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules = modulePullback B S hS g' :=
  RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
    (smallEtaleRingedToposHom B S hS g')

/-- **Stacks 05V5 at a geometric point**, for the pullback of modules the derived pullback is
built from. -/
def pullbackStalkFunctorIso :
    (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules ⋙
        DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
          (smallEtaleRingedTopos B S hS X').O ≅
      DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2)
          (smallEtaleRingedTopos B S hS X).O ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g' x') :=
  eqToIso (congrArg (· ⋙ _) (pullbackModules_smallEtaleRingedToposHom g')) ≪≫
    modulePullbackFiberIso B S hS g' x'

/-- **Stacks 05V5 for complexes, at a geometric point**, naturally in the complex. -/
def pullbackStalkComplexNatIso :
    haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
      (smallEtaleRingedTopos B S hS X').O
    haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing
      (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2)
      (smallEtaleRingedTopos B S hS X).O
    (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules.mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
        (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
          (smallEtaleRingedTopos B S hS X').O).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2)
          (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.extendScalars
          (smallEtaleStalkPullbackRingMap B S hS g' x')).mapHomologicalComplex
            (ComplexShape.up ℤ) :=
  haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
    (smallEtaleRingedTopos B S hS X').O
  haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2) (smallEtaleRingedTopos B S hS X).O
  Functor.mapHomologicalComplexCompIso (pullbackStalkFunctorIso g' x') _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2)
        (smallEtaleRingedTopos B S hS X).O ⋙
      ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g' x'))) _).symm

/-- **Stacks 05V5 for complexes, at a geometric point.** The stalk complex at `x̄'` of the
degreewise pullback of a complex along `g'` is the extension of scalars of its stalk complex at
`g' ∘ x̄'`. -/
def pullbackStalkComplexIso (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    stalkComplex x'
        (((smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      ((ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g' x')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (stalkComplex (geometricPointMap g'.hom x') K) :=
  (pullbackStalkComplexNatIso g' x').app K

end PullbackStalks

section Main

open DCAG.SheafOfModules.DerivedTensorProduct DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude (hasTorAmplitudeCanonical_of_iso)

variable {X' X Y' Y : AlgebraicSpaces B S hS} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g)

/-- The stalk complex of a bounded above complex of flat modules is K-flat. -/
theorem kFlat_stalkComplex (x : GeometricPoint B S hS X.1)
    (P : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (b : ℤ) (hP : P.IsStrictlyLE b)
    (hflat : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (P.X i)) :
    (stalkComplex x P).KFlat := by
  have : (stalkComplex x P).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O).map_isZero (P.isZero_of_isStrictlyLE b i hi)
  have : ∀ n, Module.Flat (DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O.obj) ((stalkComplex x P).X n) := fun n =>
    DCAG.isFlatModuleStalk_of_isFlat_freeUniverse (smallEtaleRingedTopos B S hS X).O (P.X n)
      (etaleSitePoint B S hS X.1 x X.2) (hflat n)
  exact CochainComplex.KFlat.kFlat_of_flat.{u, u} (stalkComplex x P) b

end Main

end AlgebraicGeometry.Space
