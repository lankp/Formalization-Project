/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforwardQcoh
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentWeakSerre
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# The equivalence of `D_QCoh(𝒪_S)` with its small étale counterpart

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  The
functor `ε^* : D_QCoh(𝒪_S) ⥤ D_QCoh(S_étale, 𝒪)` is an equivalence, with quasi-inverse `Rε_*`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.qcohOnSite`: quasi-coherence of modules on `S_étale`
* `AlgebraicGeometry.SmallEtale.derivedAssociatedModule`: `ε^* : D_QCoh(𝒪_S) ⥤ D_QCoh(S_étale, 𝒪)`
* `AlgebraicGeometry.SmallEtale.derivedRestrictModuleQcoh`: `Rε_*` in the other direction
* `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleQcohAdjunction`: `ε^* ⊣ Rε_*`
* `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleEquivalenceQcoh`: the equivalence

## Main results

* `AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence`
* `AlgebraicGeometry.SmallEtale.isWeakSerreClass_qcohOnSite`
* `AlgebraicGeometry.SmallEtale.isTriangulated_derivedQcohOnSite`

## Implementation notes

The `HasDerivedCategory` instances are variables: `CategoryTheory.HasDerivedCategory.standard` puts
the morphisms of `D(𝒪_S)` one universe above its objects.

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

/-! ### The derived functor of a composite of exact functors -/

namespace DCAG.DerivedQCoh

section Generic

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The functor on derived categories that an exact functor isomorphic to `F ⋙ G` induces is the
composite of those that the exact functors `F` and `G` induce. -/
def mapDerivedCategoryCompIso
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₁ ⥤ C₃) (e : F ⋙ G ≅ H)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) DerivedCategory.Q)

end Generic

end DCAG.DerivedQCoh

namespace AlgebraicGeometry.SmallEtale

open DCAG.DerivedQCoh

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Quasi-coherence of modules on the small étale site of `S`, as an object property. -/
abbrev qcohOnSite : ObjectProperty (SheafOfModules.{u} (structureSheaf B S hS)) :=
  SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (structureSheaf B S hS)

/-! ### `QCoh(S_étale, 𝒪)` as a weak Serre subcategory -/

section WeakSerre

/-- The quasi-coherent modules on the small étale site of `S` are closed under kernels, cokernels
and extensions. -/
instance isWeakSerreClass_qcohOnSite : (qcohOnSite B S hS).IsWeakSerreClass where

/-- The inclusion `QCoh(S_étale, 𝒪) ⥤ Mod(S_étale, 𝒪)` is left exact. -/
instance preservesFiniteLimits_ι_qcohOnSite :
    PreservesFiniteLimits (qcohOnSite B S hS).ι :=
  preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion `QCoh(S_étale, 𝒪) ⥤ Mod(S_étale, 𝒪)` is right exact. -/
instance preservesFiniteColimits_ι_qcohOnSite :
    PreservesFiniteColimits (qcohOnSite B S hS).ι :=
  preservesFiniteColimits_ι_of_isWeakSerreClass _

/-- In an exact sequence of five modules on the small étale site of `S` whose outer four are
quasi-coherent, the middle one is quasi-coherent. -/
theorem isWeakSerre_qcohOnSite : WeakSerre.IsWeakSerre (qcohOnSite B S hS) := by
  refine ⟨inferInstance, (qcohOnSite B S hS).exists_prop_of_isWeakSerreClass,
    fun E h₀ h₁ h₃ h₄ ↦ ?_⟩
  exact prop_mid_of_exact₄ ((qcohOnSite B S hS).prop_obj₂_of_exact)
    E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

end WeakSerre

/-! ### `D_QCoh(S_étale, 𝒪)` and its comparison with `D(QCoh(S_étale, 𝒪))` -/

section Comparison

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- `D_QCoh(S_étale, 𝒪)` is a triangulated subcategory of `D(S_étale, 𝒪)`. -/
instance isTriangulated_derivedQcohOnSite :
    (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isWeakSerre_qcohOnSite B S hS)

end Comparison

/-! ### Quasi-coherent modules on the two sites -/

section Abelian

/-- The functor `ε^* : QCoh(𝒪_S) ⥤ QCoh(S_étale, 𝒪)` is additive. -/
instance additive_associatedModuleQcohOnSite :
    (associatedModuleQcohOnSite B S hS).Additive :=
  have h : (associatedModuleQcoh B S hS).Additive := inferInstance
  have : (associatedModuleQcohOnSite B S hS ⋙ (qcohOnSite B S hS).ι).Additive := h
  Functor.additive_of_comp_faithful _ (qcohOnSite B S hS).ι

end Abelian

/-! ### `ε^*` on the derived categories with quasi-coherent cohomology -/

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- The functor `ε^*` takes `D_QCoh(𝒪_S)` to `D_QCoh(S_étale, 𝒪)`. -/
theorem derivedAssociatedModule_mem
    (K : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent S.ringCatSheaf)).FullSubcategory) :
    DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj K.obj) := fun n ↦
  (qcohOnSite B S hS).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (associatedModuleOfSheaf B S hS) n).app K.obj).symm
    (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B S hS
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} S.ringCatSheaf) n).obj K.obj) (K.property n))

/-- The functor `ε^* : D_QCoh(𝒪_S) ⥤ D_QCoh(S_étale, 𝒪)`. -/
def derivedAssociatedModule :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).lift
    ((DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)).ι ⋙
      (associatedModuleOfSheaf B S hS).mapDerivedCategory)
    (derivedAssociatedModule_mem B S hS)

end Derived

/-! ### The equivalence -/

section Unconditional

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- The functor `Rε_* : D_QCoh(S_étale, 𝒪) ⥤ D_QCoh(𝒪_S)`. -/
def derivedRestrictModuleQcoh :
    (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf)).lift
    ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).ι ⋙ derivedRestrictModule B S hS)
    (fun E n ↦ isQuasicoherent_homology_derivedRestrictModule B S hS
      E.obj E.property n)

/-- The adjunction `ε^* ⊣ Rε_*` between `D_QCoh(𝒪_S)` and `D_QCoh(S_étale, 𝒪)`. -/
def derivedAssociatedModuleQcohAdjunction :
    derivedAssociatedModule.{w} B S hS ⊣ derivedRestrictModuleQcoh.{w} B S hS :=
  (derivedAssociatedModuleAdjunction B S hS).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm

/-- The unit of `ε^* ⊣ Rε_*` on `D_QCoh(𝒪_S)` is an isomorphism. -/
instance isIso_derivedAssociatedModuleQcohAdjunction_unit_app
    (X : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent S.ringCatSheaf)).FullSubcategory) :
    IsIso ((derivedAssociatedModuleQcohAdjunction.{w} B S hS).unit.app X) := by
  have : IsIso ((DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent S.ringCatSheaf)).ι.map
        ((derivedAssociatedModuleQcohAdjunction.{w} B S hS).unit.app X)) := by
    refine (congrArg (fun f ↦ IsIso f) (Adjunction.map_restrictFullyFaithful_unit_app
      (derivedAssociatedModuleAdjunction B S hS) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (ObjectProperty.liftCompιIso _ _ _).symm
      (ObjectProperty.liftCompιIso _ _ _).symm X)).mpr ?_
    refine IsIso.comp_isIso' (isIso_derivedAssociatedModuleAdjunction_unit_app B S hS X.obj
      X.property) (IsIso.comp_isIso' ?_ ?_)
    · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom (Iso.app
        ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).liftCompιIso
        ((DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf)).ι ⋙
          (associatedModuleOfSheaf B S hS).mapDerivedCategory)
          (derivedAssociatedModule_mem B S hS)).symm X))
    · exact Iso.isIso_hom (Iso.app
        ((DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent S.ringCatSheaf)).liftCompιIso
        ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).ι ⋙ derivedRestrictModule B S hS)
        (fun E n ↦
          isQuasicoherent_homology_derivedRestrictModule B S hS E.obj E.property n)).symm _)
  exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map _

/-- The counit of `ε^* ⊣ Rε_*` on `D_QCoh(S_étale, 𝒪)` is an isomorphism. -/
instance isIso_derivedAssociatedModuleQcohAdjunction_counit_app
    (E : (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).FullSubcategory) :
    IsIso ((derivedAssociatedModuleQcohAdjunction.{w} B S hS).counit.app E) := by
  have : IsIso ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).ι.map
      ((derivedAssociatedModuleQcohAdjunction.{w} B S hS).counit.app E)) := by
    refine (congrArg (fun f ↦ IsIso f) (Adjunction.map_restrictFullyFaithful_counit_app
      (derivedAssociatedModuleAdjunction B S hS) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (ObjectProperty.liftCompιIso _ _ _).symm
      (ObjectProperty.liftCompιIso _ _ _).symm E)).mpr ?_
    refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_
      (isIso_derivedAssociatedModuleAdjunction_counit_app B S hS E.obj E.property))
    · exact Iso.isIso_inv (Iso.app
        ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).liftCompιIso
        ((DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf)).ι ⋙
          (associatedModuleOfSheaf B S hS).mapDerivedCategory)
          (derivedAssociatedModule_mem B S hS)).symm _)
    · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_inv (Iso.app
        ((DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent S.ringCatSheaf)).liftCompιIso
        ((DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).ι ⋙ derivedRestrictModule B S hS)
        (fun E n ↦
          isQuasicoherent_homology_derivedRestrictModule B S hS E.obj E.property n)).symm E))
  exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map _

/-- For a scheme `S`, the functor `ε^* : D_QCoh(𝒪_S) ⥤ D_QCoh(S_étale, 𝒪)` is an equivalence. -/
@[stacks 071Q]
theorem derivedAssociatedModule_isEquivalence :
    (derivedAssociatedModule.{w} B S hS).IsEquivalence :=
  (derivedAssociatedModuleQcohAdjunction.{w} B S hS).toEquivalence.isEquivalence_functor

/-- The equivalence `D_QCoh(𝒪_S) ≌ D_QCoh(S_étale, 𝒪)` with functor `ε^*` and inverse `Rε_*`. -/
def derivedAssociatedModuleEquivalenceQcoh :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)).FullSubcategory ≌
      (DerivedCategoryB.derivedCategoryB (qcohOnSite B S hS)).FullSubcategory :=
  (derivedAssociatedModuleQcohAdjunction.{w} B S hS).toEquivalence

/-- The functor of `derivedAssociatedModuleEquivalenceQcoh` is `ε^*`. -/
@[simp]
lemma derivedAssociatedModuleEquivalenceQcoh_functor :
    (derivedAssociatedModuleEquivalenceQcoh.{w} B S hS).functor =
      derivedAssociatedModule.{w} B S hS :=
  rfl

/-- The inverse of `derivedAssociatedModuleEquivalenceQcoh` is `Rε_*`. -/
@[simp]
lemma derivedAssociatedModuleEquivalenceQcoh_inverse :
    (derivedAssociatedModuleEquivalenceQcoh.{w} B S hS).inverse =
      derivedRestrictModuleQcoh.{w} B S hS :=
  rfl

end Unconditional

end AlgebraicGeometry.SmallEtale
