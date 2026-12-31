/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPushforwardSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareSubmodules
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareLiftCounts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalkMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage

/-!
# The derived direct image and supports

Let `f : Y ⟶ X` be a morphism of algebraic spaces and `T` a closed subset of `|X|`. If the
cohomology of `E` in `D(𝒪_Y)` is supported on the inverse image of `T`, then that of `Rf_* E` is
supported on `T`.

## Main definitions

* `AlgebraicGeometry.Space.preimageOpenSubspaceHom`: the projection `f⁻¹ U ⟶ U`.

## Main results

* `AlgebraicGeometry.Space.isPullback_preimageOpenSubspace`: `f⁻¹ U` is the fibre product `Y ×_X U`.
* `AlgebraicGeometry.Space.derivedCategoryB_supportedModules_derivedPushforward`: the theorem, for
  every right derived functor of the direct image.

## References

* [Stacks Project, Tag 0AFJ](https://stacks.math.columbia.edu/tag/0AFJ)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inverse image of an open subspace as a fibre product -/

section Preimage

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (U : Subfunctor X.1)
  (hU : IsOpenSubspace B S hS U)

/-- The projection `f⁻¹ U ⟶ U` from the inverse image of an open subspace. -/
def preimageOpenSubspaceHom :
    openSubspaceSpace B S hS (U.preimage f.hom)
        (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU) ⟶
      openSubspaceSpace B S hS U hU :=
  ObjectProperty.homMk (U.fromPreimage f.hom)

/-- The inverse image of an open subspace `U` of `X` along `Y ⟶ X` is the fibre product `Y ×_X U`.
-/
theorem isPullback_preimageOpenSubspace :
    IsPullback
      (openSubspaceHom B S hS (U.preimage f.hom)
        (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU))
      (preimageOpenSubspaceHom B S hS f U hU) f (openSubspaceHom B S hS U hU) :=
  IsPullback.of_map (ObjectProperty.ι _)
    (ObjectProperty.hom_ext _ (Subfunctor.isPullback_preimage f.hom U).w.symm)
    (Subfunctor.isPullback_preimage f.hom U).flip

end Preimage

/-- A point of the inverse image of `U` maps to a point of `U`. -/
theorem pointsMap_preimage_mem_range {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ X)
    (U : Subfunctor X) (v : points B S hS (U.preimage f).toFunctor) :
    pointsMap B S hS Y f (pointsMap B S hS _ (U.preimage f).ι v) ∈
      Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  have e1 := pointsMap_comp_apply B S hS (U.fromPreimage f) U.ι v
  have e2 := pointsMap_comp_apply B S hS (U.preimage f).ι f v
  rw [Subfunctor.fromPreimage_ι] at e1
  exact ⟨_, e1.symm.trans e2⟩

/-! ### Supports -/

section Support

variable {X : AlgebraicSpaces B S hS}

/-- Isomorphic modules have the same support. -/
theorem supportOfSheaf_toSheaf_eq_of_iso {M N : Modules.{u, u} B S hS X.1 X.2} (e : M ≅ N) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) =
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj N) :=
  supportOfSheaf_eq_of_iso B S hS X e

/-- The support of the `n`-th cohomology of a complex is that of its image in the derived category.
-/
private theorem supportOfSheaf_homologyFunctor_eq {X : AlgebraicSpaces B S hS}
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    {A : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    {K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ} (e : A ≅ DerivedCategory.Q.obj K)
    (n : ℤ) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj A)) =
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj (K.homology n)) :=
  supportOfSheaf_toSheaf_eq_of_iso B S hS
    ((DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app _)

end Support

section Pushforward

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- An additive functor maps an acyclic K-injective complex to an acyclic complex. -/
private theorem isZero_homology_map_of_isKInjective {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] (J : CochainComplex C ℤ) [J.IsKInjective]
    (hJ : J.Acyclic) (n : ℤ) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n) := by
  have hJ₀ : IsZero ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj J) := by
    rw [IsZero.iff_id_eq_zero, ← (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_id]
    exact (HomotopyCategory.quotient_map_eq_zero_iff (𝟙 J)).2
      (CochainComplex.IsKInjective.nonempty_homotopy_zero (𝟙 J) hJ)
  exact ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor _ (ComplexShape.up ℤ) n).map_isZero hJ₀).of_iso
      ((HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) n).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)).symm

/-- Let `U` be an open subspace of `X` and `I` a complex on `Y` whose cohomology is supported
outside of `f⁻¹ U`. Then the restriction of `I` to `f⁻¹ U` is acyclic. -/
private theorem acyclic_restrict_preimage (U : Subfunctor X.1) (hU : IsOpenSubspace B S hS U)
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ)
    (hI : ∀ n, supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj (I.homology n)) ⊆
      pointsMap B S hS Y.1 f.hom ⁻¹' (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ) :
    letI i := openSubspaceHom B S hS (U.preimage f.hom)
      (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU)
    letI hi := isEtale_openSubspaceHom B S hS (U.preimage f.hom)
      (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU)
    letI := etaleModulePullback_additive.{u, u} B S hS i hi
    (((etaleModulePullback.{u, u} B S hS i hi).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).Acyclic := by
  let i := openSubspaceHom B S hS (U.preimage f.hom)
    (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU)
  let hi := isEtale_openSubspaceHom B S hS (U.preimage f.hom)
    (isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU)
  have := etaleModulePullback_additive.{u, u} B S hS i hi
  have := preservesFiniteLimits_etaleModulePullback B S hS i hi
  have := preservesFiniteColimits_etaleModulePullback B S hS i hi
  intro m
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine IsZero.of_iso ((supportOfSheaf_eq_empty_iff_isZero B S hS _ _).1
    (Set.eq_empty_of_forall_notMem fun v hv => ?_))
    (((etaleModulePullback.{u, u} B S hS i hi).mapHomologicalComplexHomologyIso
      (ComplexShape.up ℤ) m).app I)
  exact hI m ((Set.ext_iff.1 (supportOfSheaf_toSheaf_etaleModulePullback B S hS i hi
    (I.homology m)) v).1 hv) (pointsMap_preimage_mem_range B S hS f.hom U v)

/-- Let `U` be an open subspace of `X` and `I` a K-injective complex on `Y` whose cohomology is
supported outside of `f⁻¹ U`. Then the restriction of the cohomology of `f_* I` to `U` is zero. -/
private theorem isZero_restrict_homology_modulePushforward (U : Subfunctor X.1)
    (hU : IsOpenSubspace B S hS U) (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ)
    (hI : CochainComplex.IsKInjective I)
    (hIU : ∀ n, supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj (I.homology n)) ⊆
      pointsMap B S hS Y.1 f.hom ⁻¹' (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ) (n : ℤ) :
    IsZero ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU)
      (isEtale_openSubspaceHom B S hS U hU)).obj
        ((((modulePushforward B S hS f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology n)) := by
  let j := openSubspaceHom B S hS U hU
  let hj := isEtale_openSubspaceHom B S hS U hU
  let hV := isOpenSubspace_preimage B S hS f.hom U X.2 Y.2 hU
  let i := openSubspaceHom B S hS (U.preimage f.hom) hV
  let hi := isEtale_openSubspaceHom B S hS (U.preimage f.hom) hV
  let f' := preimageOpenSubspaceHom B S hS f U hU
  have sq := isPullback_preimageOpenSubspace B S hS f U hU
  have := etaleModulePullback_additive.{u, u} B S hS j hj
  have := preservesFiniteLimits_etaleModulePullback B S hS j hj
  have := preservesFiniteColimits_etaleModulePullback B S hS j hj
  have := etaleModulePullback_additive.{u, u} B S hS i hi
  let J := ((etaleModulePullback.{u, u} B S hS i hi).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  have : CochainComplex.IsKInjective J := isKInjective_etaleModulePullback B S hS i hi
    (etaleModuleLowerShriekAdjunction B S hS i hi) I hI
  let e := ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (modulePushforward B S hS f ⋙ etaleModulePullback.{u, u} B S hS j hj))
      (ComplexShape.up ℤ)).app I).symm ≪≫
    ((NatIso.mapHomologicalComplex (modulePushforwardEtaleBaseChangeIso B S hS i f' f j sq hj)
      (ComplexShape.up ℤ)).app I).symm ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (etaleModulePullback.{u, u} B S hS i
      (isEtale_of_isPullback B S hS f' i j f sq.flip hj) ⋙ modulePushforward B S hS f'))
      (ComplexShape.up ℤ)).app I
  exact (isZero_homology_map_of_isKInjective (modulePushforward B S hS f') J
    (acyclic_restrict_preimage B S hS f U hU I hIU) n).of_iso
    ((((etaleModulePullback.{u, u} B S hS j hj).mapHomologicalComplexHomologyIso
      (ComplexShape.up ℤ) n).app _).symm ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso e)

/-- Let `I` be a K-injective complex of modules on `Y` whose cohomology is supported on the inverse
image of the closed subset `T`. Then the cohomology of `f_* I` is supported on `T`. -/
theorem supportOfSheaf_homology_modulePushforward_subset (T : Set (points B S hS X.1))
    (hT : IsClosed T) (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ)
    (hI : CochainComplex.IsKInjective I)
    (hIT : ∀ n, supportOfSheaf B S hS Y.1
      ((SheafOfModules.toSheaf _).obj (I.homology n)) ⊆ pointsMap B S hS Y.1 f.hom ⁻¹' T)
    (n : ℤ) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
      ((((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n))
      ⊆ T := by
  let W := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  have hW : Set.range (pointsMap B S hS W.1.toFunctor W.1.ι) = Tᶜ := by
    rw [← openSubspacesOrderIso_apply B S hS X.1 X.2 W]
    simp [W]
  have hZ := isZero_restrict_homology_modulePushforward B S hS f W.1 W.2 I hI
    (by simpa only [hW, compl_compl] using hIT) n
  intro x hx
  by_contra hxT
  obtain ⟨w, rfl⟩ : x ∈ Set.range (pointsMap B S hS W.1.toFunctor W.1.ι) := hW ▸ hxT
  have hw := (Set.ext_iff.1 (supportOfSheaf_toSheaf_etaleModulePullback B S hS
    (openSubspaceHom B S hS W.1 W.2) (isEtale_openSubspaceHom B S hS W.1 W.2) _) w).2 hx
  rwa [(supportOfSheaf_eq_empty_iff_isZero B S hS _ _).2 hZ] at hw

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces, `T` a closed subset of `|X|` and `Rf` a right
derived functor of the direct image. If the cohomology of `E` in `D(𝒪_Y)` is supported on the
inverse image of `T`, then that of `Rf E` is supported on `T`. -/
theorem derivedCategoryB_supportedModules_derivedPushforward
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (Rf : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (αf : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (hE : DerivedCategoryB.derivedCategoryB
      (supportedModules B S hS Y (pointsMap B S hS Y.1 f.hom ⁻¹' T)) E) :
    DerivedCategoryB.derivedCategoryB (supportedModules B S hS X T) (Rf.obj E) := by
  obtain ⟨I, g, hI, hg⟩ := exists_quasiIso_isKInjective_modules B S hS Y.1 Y.2
    (DerivedCategory.Q.objPreimage E)
  have eE : E ≅ DerivedCategory.Q.obj I :=
    (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫ asIso (DerivedCategory.Q.map g)
  have hα := isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh Rf αf I hI
  have eR : Rf.obj E ≅ DerivedCategory.Q.obj
      (((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    Rf.mapIso (eE ≪≫ ((DerivedCategory.quotientCompQhIso _).app I).symm) ≪≫
      (asIso (αf.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
      (DerivedCategory.quotientCompQhIso _).app _
  intro n
  change supportOfSheaf B S hS X.1 _ ⊆ T
  rw [supportOfSheaf_homologyFunctor_eq B S hS eR]
  refine supportOfSheaf_homology_modulePushforward_subset B S hS f T hT I hI (fun m => ?_) n
  have h := hE m
  change supportOfSheaf B S hS Y.1 _ ⊆ _ at h
  rwa [supportOfSheaf_homologyFunctor_eq B S hS eE] at h

end Pushforward

end AlgebraicGeometry.Space

end
