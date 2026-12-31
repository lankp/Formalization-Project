/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/TorIndependentDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackGeometricFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RelativeTorAmplitudeDerivedStalks
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# Stalks of complexes relative to a morphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `x` a geometric point of `X`.

## Main definitions

* `relativeStalkRingEquiv`: the stalk of `f⁻¹𝒪_Y` at `x` is the étale local ring of `Y` at `f(x)`.
* `derivedRelativeStalkIso`: the stalk at `x` of a complex of `𝒪_X`-modules, as a complex of
  modules over the stalk of `f⁻¹𝒪_Y`.
* `pullbackStalkComplexIso`: the stalk of the pullback of a complex is the base change of the stalk.

## Main results

* `kFlat_stalkComplex`: the stalk of a bounded above complex of flat modules is K-flat.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03LU, 04NG, 05V5, 06YY
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
  CategoryTheory.sheafCompose

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The stalk of `f⁻¹𝒪_Y` at the geometric point `x` of `X`. -/
abbrev relativeStalkRing : CommRingCat.{u} :=
  DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2) (inverseImageRingedSite B S hS f).O.obj

/-- The stalk at `x` of the map `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
abbrev relativeStalkMap :
    relativeStalkRing f x →+*
      DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj :=
  DCAG.SitePointBaseChange.stalkRingHom (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
    (etaleSitePoint B S hS X.1 x X.2)

/-- The stalk of `f⁻¹𝒪_Y` at `x` is the étale local ring of `Y` at `f(x)`. -/
def relativeStalkRingEquiv :
    relativeStalkRing f x ≃+* etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x) :=
  ((smallEtaleInverseImageFiberRingIso B S hS f x).app
      (smallEtaleRingedTopos B S hS Y).O).symm.commRingCatIsoToRingEquiv.trans
    (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x))

/-- The stalk at `x` of `f⁻¹𝒪_Y ⟶ 𝒪_X` is the homomorphism of étale local rings of `f` at `x`. -/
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
  exact (congrArg (fun φ ↦ φ.hom r) h2).symm

end

section

variable {X' X Y' Y : AlgebraicSpaces B S hS} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (g : Y' ⟶ Y) (x' : GeometricPoint B S hS X'.1)

/-- For a commutative square `g' ≫ f = f' ≫ g` and a geometric point `x'` of `X'`, the homomorphism
from the stalk of `f⁻¹𝒪_Y` to that of `f'⁻¹𝒪_{Y'}` given by the homomorphism of étale local rings of
`g`. -/
def relativeBaseStalkMap (w : g' ≫ f = f' ≫ g) :
    relativeStalkRing f (geometricPointMap g'.hom x') →+* relativeStalkRing f' x' :=
  (relativeStalkRingEquiv f' x').symm.toRingHom.comp
    (((eqToHom (congrArg (etaleLocalRing B S hS Y.1)
        (congrArg (fun k : X' ⟶ Y ↦ geometricPointMap k.hom x') w)) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom).comp
      (relativeStalkRingEquiv f (geometricPointMap g'.hom x')).toRingHom)

/-- The homomorphism `relativeBaseStalkMap` is the homomorphism of étale local rings of `g`. -/
theorem relativeStalkRingEquiv_relativeBaseStalkMap (w : g' ≫ f = f' ≫ g)
    (r : relativeStalkRing f (geometricPointMap g'.hom x')) :
    relativeStalkRingEquiv f' x' (relativeBaseStalkMap g' f' f g x' w r) =
      (eqToHom (congrArg (etaleLocalRing B S hS Y.1)
        (congrArg (fun k : X' ⟶ Y ↦ geometricPointMap k.hom x') w)) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom (geometricPointMap f'.hom x'))).hom
        (relativeStalkRingEquiv f (geometricPointMap g'.hom x') r) :=
  RingEquiv.apply_symm_apply _ _

end

section

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The stalk at `x` of a complex of `𝒪_X`-modules. -/
abbrev stalkComplex (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    CochainComplex (ModuleCat.{u} (DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O.obj)) ℤ :=
  ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The stalk at `x` of a complex of `𝒪_X`-modules, as a complex of `f⁻¹𝒪_Y`-modules, is the
restriction of scalars of its stalk along `relativeStalkMap`. -/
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
    (fun i ↦ (scalarRestrictionStalkIso _ _ _ f x).app (K.X i))
    (fun i j _ ↦ by
      simp only [Functor.mapHomologicalComplex_obj_d, Iso.app_hom]
      exact ((scalarRestrictionStalkIso _ _ _ f x).hom.naturality (K.d i j)).symm)

/-- The derived stalk at `x` of a complex of `𝒪_X`-modules, as an object of `D(f⁻¹𝒪_Y)`, is the
restriction of scalars of its stalk along `relativeStalkMap`. -/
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

end

section

variable {X' X : AlgebraicSpaces B S hS} (g' : X' ⟶ X) (x' : GeometricPoint B S hS X'.1)

/-- The stalk at `x'` of the pullback of a module along `g'` is the base change of its stalk at
`g'(x')`. -/
def pullbackStalkFunctorIso :
    (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules ⋙
        DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
          (smallEtaleRingedTopos B S hS X').O ≅
      DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS X.1 (geometricPointMap g'.hom x') X.2)
          (smallEtaleRingedTopos B S hS X).O ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g' x') :=
  eqToIso (congrArg (· ⋙ _)
      (RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS g') :
      (smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules =
        modulePullback B S hS g')) ≪≫
    modulePullbackFiberIso B S hS g' x'

/-- The stalk at `x'` of the pullback of a complex along `g'` is the base change of its stalk at
`g'(x')`, functorially in the complex. -/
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

/-- The stalk at `x'` of the pullback of a complex along `g'` is the base change of its stalk at
`g'(x')`. -/
def pullbackStalkComplexIso (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) :
    stalkComplex x'
        (((smallEtaleRingedToposHom B S hS g').toModulesHom.pullbackModules.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      ((ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS g' x')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (stalkComplex (geometricPointMap g'.hom x') K) :=
  (pullbackStalkComplexNatIso g' x').app K

end

section

variable {X : AlgebraicSpaces B S hS}

/-- The stalk of a bounded above complex of flat modules is K-flat. -/
theorem kFlat_stalkComplex (x : GeometricPoint B S hS X.1)
    (P : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (b : ℤ) (hP : P.IsStrictlyLE b)
    (hflat : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (P.X i)) :
    (stalkComplex x P).KFlat := by
  have : (stalkComplex x P).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O).map_isZero (P.isZero_of_isStrictlyLE b i hi)
  have : ∀ n, Module.Flat (DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O.obj) ((stalkComplex x P).X n) := fun n ↦
    DCAG.isFlatModuleStalk_of_isFlat_freeUniverse (smallEtaleRingedTopos B S hS X).O (P.X n)
      (etaleSitePoint B S hS X.1 x X.2) (hflat n)
  exact CochainComplex.KFlat.kFlat_of_flat.{u, u} (stalkComplex x P) b

end

end AlgebraicGeometry.Space
