/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeStalkTensorBoundProof.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorTorAmplitudeOver
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatTorIndependent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChangeTorAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseOpen
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectOpenLocality
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# The stalk projection formula

Let `f : Y ⟶ X` be a morphism of schemes, `T` a derived tensor product on `Y`, `M ∈ D(𝒪_Y)`,
`K ∈ D(𝒪_X)` and `y : Y`. The stalk of `M ⊗ᴸ Lf^*K` at `y`, read over the local ring `𝒪_{X, f y}`,
is `M_y ⊗ᴸ_{𝒪_{X, f y}} K_{f y}`.

## Main results

* `CochainComplex.DerivedTensor.restrictScalarsTensorExtendScalarsIso`: the projection formula
  for a ring map, at K-flat representatives ([Stacks, Tag 06Y6]).
* `AlgebraicGeometry.Scheme.Hom.stalkDerivedTensorDerivedPullbackIso`: the stalk projection
  formula.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0B66](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Lemma 48.28.11 (Tag 0E30)](https://stacks.math.columbia.edu/tag/0E30)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory StrictlyPerfect TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace CochainComplex.DerivedTensor

variable {A : Type u} [CommRing A]

/-- The canonical derived tensor product with a K-flat right factor. If `P` is K-flat, the
derived tensor product of `X` and `P` is computed by the total tensor complex `X ⊗ P`, for any
`X`: a K-flat resolution `X' ⟶ X` stays a quasi-isomorphism after tensoring with `P`. -/
def canonicalTensorQIsoOfKFlatRight (X P : CochainComplex (ModuleCat.{u} A) ℤ) (hP : P.KFlat) :
    ((canonicalDerivedTensorProduct A).tensor.obj (DerivedCategory.Q.obj X)).obj
      (DerivedCategory.Q.obj P) ≅ DerivedCategory.Q.obj (X ⊗ P) :=
  let h := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} X
  let X' := h.choose
  let q : X' ⟶ X := h.choose_spec.choose
  have hX' : X'.KFlat := h.choose_spec.choose_spec.1
  have hq : QuasiIso q := h.choose_spec.choose_spec.2.2.1
  have hqP : QuasiIso (q ▷ P) := DCAG.TorAmplitude.quasiIso_tensorRight_map hP q
  have h₁ : IsIso (DerivedCategory.Q.map q) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact hq
  have h₂ : IsIso (DerivedCategory.Q.map (q ▷ P)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact hqP
  ((canonicalDerivedTensorProduct A).tensor.mapIso
      (@asIso _ _ _ _ (DerivedCategory.Q.map q) h₁).symm).app _ ≪≫
    (canonicalDerivedTensorProduct A).comparison X' P hX' hP ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map (q ▷ P)) h₂

/-- Restriction of scalars along a ring homomorphism is additive. -/
local instance (priority := 10000) additive_restrictScalars_stalkTensor
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    (ModuleCat.restrictScalars.{u} φ).Additive :=
  ⟨fun {_ _} {_ _} ↦ rfl⟩

/-- Restriction of scalars along a ring homomorphism preserves finite limits. -/
local instance (priority := 10000) preservesFiniteLimits_restrictScalars_stalkTensor
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits φ

/-- Restriction of scalars along a ring homomorphism preserves finite colimits. -/
local instance (priority := 10000) preservesFiniteColimits_restrictScalars_stalkTensor
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits φ

variable {B : Type u} [CommRing B] (φ : A →+* B)

/-- The projection formula at K-flat representatives. For a ring homomorphism
`φ : A →+* B`, a K-flat complex `L` of `B`-modules and a K-flat complex `P` of `A`-modules,
restriction of scalars carries `L ⊗ᴸ_B (B ⊗_A P)` to `L ⊗ᴸ_A P`. -/
def restrictScalarsTensorExtendScalarsIso (L : CochainComplex (ModuleCat.{u} B) ℤ)
    (hL : L.KFlat) (P : CochainComplex (ModuleCat.{u} A) ℤ) (hP : P.KFlat) :
    (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
      (((canonicalDerivedTensorProduct B).tensor.obj (DerivedCategory.Q.obj L)).obj
        (DerivedCategory.Q.obj ((CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P))) ≅
    ((canonicalDerivedTensorProduct A).tensor.obj
      ((ModuleCat.restrictScalars φ).mapDerivedCategory.obj (DerivedCategory.Q.obj L))).obj
        (DerivedCategory.Q.obj P) :=
  (ModuleCat.restrictScalars φ).mapDerivedCategory.mapIso
      ((canonicalDerivedTensorProduct B).comparison L _ hL
        (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars φ P hP)) ≪≫
    (ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso (CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso φ P L) ≪≫
    (canonicalTensorQIsoOfKFlatRight _ P hP).symm ≪≫
    ((canonicalDerivedTensorProduct A).tensor.mapIso
      ((ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app L).symm).app _

end CochainComplex.DerivedTensor

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] DCAG.StalkTensor.commRingStalk

section StalkSpellings

variable {Z : Scheme.{u}} (z : Z)

/-- The stalk over the local ring `𝒪_{Z,z}`, with scalars restricted along
`ringCatStalkRingEquiv`, is the stalk over the `RingCat`-valued stalk of the ring sheaf:
`AlgebraicGeometry.restrictScalarsStalkObjIso` read through the equivalence of module categories
of the ring isomorphism. -/
def restrictScalarsModulesStalkIso :
    DCAG.ModuleSkyscraper.modulesStalkFunctor Z z ⋙
        ModuleCat.restrictScalars (AlgebraicGeometry.ringCatStalkRingEquiv z).toRingHom ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor Z.ringCatSheaf z :=
  Functor.isoWhiskerRight
      (NatIso.ofComponents (AlgebraicGeometry.restrictScalarsStalkObjIso z) (fun _ ↦ rfl)).symm
      _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (AlgebraicGeometry.ringCatStalkRingEquiv z).symm).unitIso.symm ≪≫
    Functor.rightUnitor _

end StalkSpellings

/-- Extension of scalars along the inverse of a ring isomorphism is restriction of scalars along
the isomorphism: both are left adjoint to restriction of scalars along the inverse. -/
def extendScalarsSymmIsoRestrictScalars {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') :
    ModuleCat.extendScalars.{u, u, u} e.symm.toRingHom ≅
      ModuleCat.restrictScalars.{u} e.toRingHom :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} e.symm.toRingHom).leftAdjointUniq
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).toAdjunction

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y)

/-- The ring map `𝒪_{X, f y} ⟶ 𝒪_{Y,y}` landing in the `RingCat`-valued stalk of `𝒪_Y`. -/
abbrev stalkMapRingCat : ToType (X.presheaf.stalk (f.base y)) →+*
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (Y.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) y) :=
  (SemilinearStalk.commStalkRingEquiv Y.presheaf y).symm.toRingHom.comp (f.stalkMap y).hom

/-- Stacks 0098 over the `RingCat`-valued stalk. The stalk at `y` of the pullback of an
`𝒪_X`-module, over the `RingCat`-valued stalk of `𝒪_Y`, is the base change of its stalk over the
local ring `𝒪_{X, f y}` along `stalkMapRingCat`. -/
def pullbackStalkRingCatIso :
    Scheme.Modules.pullback f ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor X (f.base y) ⋙
        ModuleCat.extendScalars.{u, u, u} (stalkMapRingCat f y) :=
  Functor.isoWhiskerLeft _ (restrictScalarsModulesStalkIso y).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.ModuleSkyscraper.pullbackStalkIso f y).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft _ (extendScalarsSymmIsoRestrictScalars
          (AlgebraicGeometry.ringCatStalkRingEquiv y)).symm ≪≫
        (ModuleCat.extendScalarsComp (f.stalkMap y).hom
          (AlgebraicGeometry.ringCatStalkRingEquiv y).symm.toRingHom).symm)

section ProjectionFormula

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : Scheme.{u}}

/-- A K-flat complex of `𝒪_X`-modules representing an object of `D(𝒪_X)`. -/
def kFlatRep (K : DerivedCategory X.Modules) : CochainComplex X.Modules ℤ :=
  (DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution X.toSheafedSpace
    (DerivedCategory.Q.objPreimage K)).choose

/-- `kFlatRep K` is K-flat. -/
theorem kFlatComplex_kFlatRep (K : DerivedCategory X.Modules) :
    DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex X.toSheafedSpace (kFlatRep K) :=
  (DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution X.toSheafedSpace
    (DerivedCategory.Q.objPreimage K)).choose_spec.choose_spec.1

/-- `kFlatRep K` represents `K`. -/
def kFlatRepIso (K : DerivedCategory X.Modules) : DerivedCategory.Q.obj (kFlatRep K) ≅ K :=
  let h := (DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution X.toSheafedSpace
    (DerivedCategory.Q.objPreimage K)).choose_spec
  @asIso _ _ _ _ (DerivedCategory.Q.map h.choose)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h.choose_spec.2.2.1) ≪≫
    DerivedCategory.Q.objObjPreimageIso K

variable {Y : Scheme.{u}} (f : Y ⟶ X) (y : Y)

/-- The derived stalk of a derived pullback, over the `RingCat`-valued stalk. At a K-flat
representative `P` of `K`, the stalk at `y` of `Lf^*K` is the base change along
`stalkMapRingCat` of the stalk complex of `P` at `f y` over the local ring. -/
def derivedStalkDerivedPullbackRingCatIso (K : DerivedCategory X.Modules) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y).mapDerivedCategory.obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          f.toLRSHom.toShHom).obj K) ≅
      DerivedCategory.Q.obj ((CochainComplex.extendScalarsLarge.{u, u, u} (stalkMapRingCat f y)).obj
        (((DCAG.ModuleSkyscraper.modulesStalkFunctor X (f.base y)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (kFlatRep K))) :=
  letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive Y.ringCatSheaf y
  letI : (ModuleCat.extendScalars.{u, u, u} (stalkMapRingCat f y)).Additive :=
    haveI := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (stalkMapRingCat f y)).isLeftAdjoint
    CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
      (by change PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} (stalkMapRingCat f y))
          infer_instance)
  (AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y).mapDerivedCategory.mapIso
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          f.toLRSHom.toShHom).mapIso (kFlatRepIso K).symm ≪≫
        @asIso _ _ _ _ (AlgebraicGeometry.pullbackComparisonOnComplex f (kFlatRep K))
          (AlgebraicGeometry.isIso_pullbackComparisonOnComplex_of_kFlat f (kFlatRep K)
            (kFlatComplex_kFlatRep K))) ≪≫
    (AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y).mapDerivedCategoryFactors.app
      _ ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (pullbackStalkRingCatIso f y).app ((kFlatRep K).X i))
      (fun i j _ ↦ ((pullbackStalkRingCatIso f y).hom.naturality ((kFlatRep K).d i j)).symm))

/-- The stalk complex of `kFlatRep K` at `x` over the local ring is, in the derived category, the
derived stalk of `K` over the `RingCat`-valued stalk read along `commStalkRingEquiv`. -/
def kFlatRepStalkIso (K : DerivedCategory X.Modules) (x : X) :
    DerivedCategory.Q.obj (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (kFlatRep K)) ≅
      (ModuleCat.restrictScalars.{u}
          (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj K) :=
  DerivedCategory.Q.mapIso (AlgebraicGeometry.stalkComplexIso x (kFlatRep K)).symm ≪≫
    ((ModuleCat.restrictScalars.{u}
      (SemilinearStalk.commStalkRingEquiv
        X.presheaf x).symm.toRingHom).mapDerivedCategoryFactors.app _).symm ≪≫
    (ModuleCat.restrictScalars.{u}
      (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom).mapDerivedCategory.mapIso
      (((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategoryFactors.app
            (kFlatRep K)).symm ≪≫
        (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.mapIso (kFlatRepIso K))

/-- The stalk projection formula. For a morphism of schemes `f : Y ⟶ X`, any derived tensor
product `T` on `Y`, `M ∈ D(𝒪_Y)`, `K ∈ D(𝒪_X)` and `y : Y`, the stalk at `y` of `M ⊗ᴸ Lf^*K`, read
over `𝒪_{X, f y}`, is `M_y ⊗ᴸ_{𝒪_{X, f y}} K_{f y}`. -/
def stalkDerivedTensorDerivedPullbackIso
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Y.toRingedSpace.sheaf)
    (M : DerivedCategory (OXMod.{u, u} Y.toRingedSpace))
    (K : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    (ModuleCat.restrictScalars.{u}
        ((SemilinearStalk.commStalkRingEquiv Y.presheaf y).symm.toRingHom.comp
          (f.stalkMap y).hom)).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} Y.toRingedSpace) y).mapDerivedCategory.obj
            ((T.tensor.obj M).obj
              ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
                f.toLRSHom.toShHom).obj K))) ≅
      ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          (ToType (X.presheaf.stalk (f.base y)))).tensor.obj
        ((ModuleCat.restrictScalars.{u}
          ((SemilinearStalk.commStalkRingEquiv Y.presheaf y).symm.toRingHom.comp
            (f.stalkMap y).hom)).mapDerivedCategory.obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} Y.toRingedSpace) y).mapDerivedCategory.obj M))).obj
        ((ModuleCat.restrictScalars.{u}
            (SemilinearStalk.commStalkRingEquiv X.presheaf
              (f.base y)).symm.toRingHom).mapDerivedCategory.obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} X.toRingedSpace) (f.base y)).mapDerivedCategory.obj K)) :=
  have hLm := (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf
    (kFlatRep M)).1 (kFlatComplex_kFlatRep M) y
  have hP' := AlgebraicGeometry.kFlat_modulesStalkFunctor (f.base y) (kFlatRep K)
    (kFlatComplex_kFlatRep K)
  let eM :=
    (AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y).mapDerivedCategory.mapIso
        (kFlatRepIso M).symm ≪≫
    (AlgebraicGeometry.SheafOfModules.stalkFunctor Y.ringCatSheaf y).mapDerivedCategoryFactors.app
      (kFlatRep M)
  (ModuleCat.restrictScalars.{u} (stalkMapRingCat f y)).mapDerivedCategory.mapIso
      (DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoOfDerivedTensorProduct
          Y.toRingedSpace.sheaf y T M
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
            f.toLRSHom.toShHom).obj K) ≪≫
        ((DCAG.SheafOfModules.DerivedTensorStalk.stalkDerivedTensor
            Y.toRingedSpace.sheaf y).mapIso eM).app _ ≪≫
        ((DCAG.SheafOfModules.DerivedTensorStalk.stalkDerivedTensor
            Y.toRingedSpace.sheaf y).obj _).mapIso
          (derivedStalkDerivedPullbackRingCatIso f y K)) ≪≫
    CochainComplex.DerivedTensor.restrictScalarsTensorExtendScalarsIso (stalkMapRingCat f y)
      _ hLm _ hP' ≪≫
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
        (ToType (X.presheaf.stalk (f.base y)))).tensor.mapIso
      ((ModuleCat.restrictScalars.{u} (stalkMapRingCat f y)).mapDerivedCategory.mapIso
        eM.symm)).app _ ≪≫
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
        (ToType (X.presheaf.stalk (f.base y)))).tensor.obj _).mapIso (kFlatRepStalkIso K (f.base y))

end ProjectionFormula

end AlgebraicGeometry.Scheme.Hom
