/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/
ExactSupportDerivedInternalHomBifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportKInjective
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportSheafHomComplex
public import Preliminaries.Categories.Localization.ExtendFromResolutions
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom from a direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of ringed spaces with `𝒪_Z` a quotient of `i⁻¹𝒪_X`. For `M` in
`D(𝒪_Z)` there is an isomorphism `Rℋom_X(i_* M, -) ≅ i_* Rℋom_Z(M, Rℋom(𝒪_Z, -))` of functors on
`D(𝒪_X)`. For `M = 𝒪_Z` it is `Rℋom_X(i_* 𝒪_Z, -) ≅ i_* Rℋom(𝒪_Z, -)`. At K-injective complexes both
sides are computed by complexes, and the isomorphism of these extends to `D(𝒪_X)` by functorial
K-injective resolutions.

## Main definitions

All names but the first are in the namespace
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

* `RingedSpaceModuleAdjunction.sheafHomComplexHomMap`: the morphism of internal Hom complexes given
  by two morphisms of complexes.
* `derivedSheafHomPushforwardNatIso`: the isomorphism of functors.
* `derivedSheafHomExactSupportPushforwardNatIso`: the case `M = 𝒪_Z`.

## Main results

* `derivedSheafHomPushforwardModelIso_natural`: the isomorphism at K-injective complexes is natural.

## Implementation notes

The local reducibility attributes identify the forms in which the structure sheaf appears.

## References

* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

attribute [local instance] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

universe u

namespace RingedSpaceModuleAdjunction

/-- Two commuting squares compose to a commuting square. -/
private theorem comp_naturality_step {C : Type*} [Category C] {a a' b b' z : C}
    {f : a ⟶ a'} {u : a ⟶ b} {u' : a' ⟶ b'} {g : b ⟶ b'} {t' : b' ⟶ z} {t : b ⟶ z}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ t' = t) : f ≫ u' ≫ t' = u ≫ t := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- A commuting square with two isomorphisms gives one with their inverses. -/
private theorem inv_comp_eq_of_comp_hom_eq {C : Type*} [Category C] {X Y X' Y' : C}
    {e : X ≅ Y} {e' : X' ≅ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The morphism of internal Hom complexes given by `g : A' ⟶ A` and `f : I ⟶ J`. -/
def sheafHomComplexHomMap (W : AlgebraicGeometry.RingedSpace.{u, u})
    {A A' I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    (g : A' ⟶ A) (f : I ⟶ J) :
    (DCAG.SheafOfModules.sheafHomComplex W.sheaf A I).obj ⟶
      (DCAG.SheafOfModules.sheafHomComplex W.sheaf A' J).obj :=
  RingedSite.homMap (DCAG.SheafOfModules.ringedSite W.sheaf) g f

/-- The isomorphism of `Rℋom(A, I)` with the class of `ℋom^•(A, I)`, for K-injective `I`, is natural
in `A` and `I`. -/
theorem derivedSheafHomComparison_naturality (W : AlgebraicGeometry.RingedSpace.{u, u})
    {A A' I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (g : A' ⟶ A) (f : I ⟶ J) :
    ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).map
            (DerivedCategory.Q.map g).op).app (DerivedCategory.Q.obj I) ≫
        ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj
            (op (DerivedCategory.Q.obj A'))).map (DerivedCategory.Q.map f) ≫
          (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A' J).hom =
      (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A I).hom ≫
        DerivedCategory.Q.map (sheafHomComplexHomMap W g f) :=
  RingedSite.derivedSheafHomComparison_naturality
    (DCAG.SheafOfModules.ringedSite W.sheaf) g f

/-- The isomorphism of `Rℋom(A, I)` with the class of `ℋom^•(A, I)`, for K-injective `I`, is natural
in `I`. -/
theorem derivedSheafHomComparison_naturality_target (W : AlgebraicGeometry.RingedSpace.{u, u})
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ)
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj
          (op (DerivedCategory.Q.obj A))).map (DerivedCategory.Q.map f) ≫
        (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A J).hom =
      (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A I).hom ≫
        DerivedCategory.Q.map (sheafHomComplexHomMap W (𝟙 A) f) := by
  simpa only [CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.id_comp]
    using derivedSheafHomComparison_naturality W (𝟙 A) f

namespace ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The functor `ℋom(𝒪_Z, -)` preserves K-injective complexes, for `𝒪_Z`-modules in the form
`StructureSheafModules`. -/
instance isKInjective_sheafHomExactSupport_structureSheafModules
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (C := DCAG.SheafOfModules.StructureSheafModules S.Z.sheaf)
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  S.isKInjective_sheafHomExactSupport I

/-- The functor `Rℋom_X(i_* M, -)`. -/
abbrev derivedSheafHomPushforward
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) :=
  (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
    (op ((modulePushforward S.i).mapDerivedCategory.obj M))

/-- The functor `i_* Rℋom_Z(M, Rℋom(𝒪_Z, -))`. -/
abbrev pushforwardDerivedSheafHomExactSupport
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) :=
  S.derivedSheafHomExactSupport ⋙
    (DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj (op M) ⋙
      (modulePushforward S.i).mapDerivedCategory

/-- The isomorphism of `Rℋom_X(i_* M, -)` with its value at a complex that represents `M`. -/
def derivedSheafHomPushforwardRepresentative
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    S.derivedSheafHomPushforward M ≅
      S.derivedSheafHomPushforward (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage M)) :=
  (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).mapIso
    (Iso.op ((modulePushforward S.i).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso M)))

/-- The isomorphism of `i_* Rℋom_Z(M, Rℋom(𝒪_Z, -))` with its value at a complex that represents
`M`. -/
def pushforwardDerivedSheafHomExactSupportRepresentative
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    S.pushforwardDerivedSheafHomExactSupport M ≅
      S.pushforwardDerivedSheafHomExactSupport
        (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage M)) :=
  Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
    (Functor.isoWhiskerRight
      ((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).mapIso
        (Iso.op (DerivedCategory.Q.objObjPreimageIso M)))
      (modulePushforward S.i).mapDerivedCategory)

/-- For a K-injective complex `I`, the isomorphism of `Rℋom_X(i_* M, I)` with
`i_* Rℋom_Z(M, Rℋom(𝒪_Z, I))` given by that of complexes. -/
def derivedSheafHomPushforwardModelIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    (S.derivedSheafHomPushforward (DerivedCategory.Q.obj M)).obj (DerivedCategory.Q.obj I) ≅
      (S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M)).obj
        (DerivedCategory.Q.obj I) :=
  ((DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).mapIso
        ((modulePushforward S.i).mapDerivedCategoryFactors.app M).symm.op).app
      (DerivedCategory.Q.obj I) ≪≫
    DCAG.SheafOfModules.derivedSheafHomComparison S.X.sheaf
        (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I ≪≫
      (DerivedCategory.Q.mapIso (S.pushforwardSheafHomComplexIso M I)).symm ≪≫
        ((modulePushforward S.i).mapDerivedCategoryFactors.app
            (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
              ((S.sheafHomExactSupport.mapHomologicalComplex
                (ComplexShape.up ℤ)).obj I)).obj).symm ≪≫
          (modulePushforward S.i).mapDerivedCategory.mapIso
              (DCAG.SheafOfModules.derivedSheafHomComparison S.Z.sheaf M
                ((S.sheafHomExactSupport.mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj I)).symm ≪≫
            (modulePushforward S.i).mapDerivedCategory.mapIso
              (((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj
                  (op (DerivedCategory.Q.obj M))).mapIso
                (S.derivedSheafHomExactSupportKInjectiveIso I).symm)

/-- The isomorphism `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I)) ≅ ℋom^•_X(i_* M, I)` is natural in `I`. -/
private theorem sheafHomComplexHomMap_comp_pushforwardIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (f : I ⟶ J) :
    ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (sheafHomComplexHomMap S.Z (𝟙 M)
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (S.pushforwardSheafHomComplexIso M J).hom =
      (S.pushforwardSheafHomComplexIso M I).hom ≫
        sheafHomComplexHomMap S.X
          (𝟙 (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) f :=
  S.pushforwardSheafHomComplexIso_natural_right_homMap M f

/-- The isomorphism `derivedSheafHomPushforwardModelIso` is natural in `I`. -/
theorem derivedSheafHomPushforwardModelIso_natural
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    (S.derivedSheafHomPushforward (DerivedCategory.Q.obj M)).map (DerivedCategory.Q.map f) ≫
        (derivedSheafHomPushforwardModelIso S M J).hom =
      (derivedSheafHomPushforwardModelIso S M I).hom ≫
        (S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M)).map
          (DerivedCategory.Q.map f) := by
  have h1 := ((DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).map
    ((modulePushforward S.i).mapDerivedCategoryFactors.app M).symm.op.hom).naturality
      (DerivedCategory.Q.map f)
  have h2 := derivedSheafHomComparison_naturality_target S.X
    (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) f
  have h3c := inv_comp_eq_of_comp_hom_eq (S.sheafHomComplexHomMap_comp_pushforwardIso M f)
  have h4 := (modulePushforward S.i).mapDerivedCategoryFactors.inv.naturality
    (sheafHomComplexHomMap S.Z (𝟙 M)
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  have h5i := inv_comp_eq_of_comp_hom_eq (derivedSheafHomComparison_naturality_target S.Z M
    ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  have h6i := inv_comp_eq_of_comp_hom_eq (S.derivedSheafHomExactSupportKInjectiveIso_natural f)
  have h3 := congrArg (fun φ ↦ DerivedCategory.Q.map φ) h3c
  have h5 := congrArg (fun φ ↦ (modulePushforward S.i).mapDerivedCategory.map φ) h5i
  have h6 := congrArg (fun φ ↦ (modulePushforward S.i).mapDerivedCategory.map
    (((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj
      (op (DerivedCategory.Q.obj M))).map φ)) h6i
  simp only [Functor.map_comp] at h3 h5 h6
  dsimp only [derivedSheafHomPushforwardModelIso, derivedSheafHomPushforward,
    pushforwardDerivedSheafHomExactSupport, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom, Functor.comp_map]
  simp only [Category.assoc]
  exact comp_naturality_step h1 (comp_naturality_step h2 (comp_naturality_step h3
    (comp_naturality_step h4 (comp_naturality_step h5 h6))))

/-- There is an isomorphism of functors on `D(𝒪_X)` that is `derivedSheafHomPushforwardModelIso` at
K-injective complexes. -/
theorem exists_derivedSheafHomPushforwardCochainNatIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ) :
    ∃ e : S.derivedSheafHomPushforward (DerivedCategory.Q.obj M) ≅
        S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M),
      ∀ (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective],
        e.hom.app (DerivedCategory.Q.obj I) = (S.derivedSheafHomPushforwardModelIso M I).hom := by
  have hiso (c : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) :
      IsIso (DerivedCategory.Q.map
        ((DCAG.Injectives.kInjectiveResolutionInclusion
          (SheafOfModules.{u} (structureSheafRing S.X))).app c)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  exact exists_natIso_of_isoOnResolutions DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))
    (DCAG.Injectives.kInjectiveResolutionFunctor (SheafOfModules.{u} (structureSheafRing S.X)))
    (DCAG.Injectives.kInjectiveResolutionInclusion (SheafOfModules.{u} (structureSheafRing S.X)))
    (fun I ↦ I.IsKInjective)
    (fun c ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective
      (SheafOfModules.{u} (structureSheafRing S.X)) c)
    _ _ (fun c _ ↦ S.derivedSheafHomPushforwardModelIso M c)
    (fun _ _ g ↦ S.derivedSheafHomPushforwardModelIso_natural M g)

/-- The isomorphism `Rℋom_X(i_* M, -) ≅ i_* Rℋom_Z(M, Rℋom(𝒪_Z, -))` for a complex `M`. -/
def derivedSheafHomPushforwardCochainNatIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ) :
    S.derivedSheafHomPushforward (DerivedCategory.Q.obj M) ≅
      S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M) :=
  (exists_derivedSheafHomPushforwardCochainNatIso S M).choose

/-- The isomorphism `Rℋom_X(i_* M, -) ≅ i_* Rℋom_Z(M, Rℋom(𝒪_Z, -))` for `M` in `D(𝒪_Z)`. -/
@[stacks 0E2I "in the derived category"]
def derivedSheafHomPushforwardNatIso
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
        (op ((modulePushforward S.i).mapDerivedCategory.obj M)) ≅
      S.derivedSheafHomExactSupport ⋙
        (DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj (op M) ⋙
          (modulePushforward S.i).mapDerivedCategory :=
  S.derivedSheafHomPushforwardRepresentative M ≪≫
    derivedSheafHomPushforwardCochainNatIso S (DerivedCategory.Q.objPreimage M) ≪≫
      (S.pushforwardDerivedSheafHomExactSupportRepresentative M).symm

/-- The isomorphism `i_* Rℋom(𝒪_Z, -) ≅ Rℋom_X(i_* 𝒪_Z, -)`. -/
@[stacks 0A77]
def derivedSheafHomExactSupportPushforwardNatIso :
    S.derivedSheafHomExactSupport ⋙ (modulePushforward S.i).mapDerivedCategory ≅
      (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
        (op ((modulePushforward S.i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite S.Z.sheaf)))) :=
  (Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
      (Functor.leftUnitor (modulePushforward S.i).mapDerivedCategory)).symm ≪≫
    (Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
        (Functor.isoWhiskerRight
          (RingedSite.derivedStructureSheafHomNatIso
            (DCAG.SheafOfModules.ringedSite S.Z.sheaf))
          (modulePushforward S.i).mapDerivedCategory)).symm ≪≫
      (derivedSheafHomPushforwardNatIso S
        (RingedSite.derivedStructureSheaf
          (DCAG.SheafOfModules.ringedSite S.Z.sheaf))).symm

end ClosedQuotientMorphismOfRingedSpaces

end RingedSpaceModuleAdjunction

end
