/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/QuasiIsoToDerivedCechCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Preliminaries.DerivedCategories.Resolution.NatHorseshoe
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.SitesAndSheaves.CechComplex

/-!
# Injective resolutions and right derived functors

This file proves the general lemmas for the functorial quasi-isomorphism of [Stacks, Tag 01EN]
between the Čech complex of a presheaf of modules and the total right derived functor of `Ȟ⁰`: the
augmentation of an injective resolution, and the naturality of the comparison of a resolution with
the right derived functor.

## Main definitions

* `DCAG.Cohomology.CechTotalComparison.resolutionAug`: the augmentation of an injective resolution,
  with degrees in `ℤ`.
* `DCAG.Cohomology.CechTotalComparison.resolutionMap`: the map of injective resolutions induced by a
  morphism.

## Main results

* `DCAG.Cohomology.CechTotalComparison.isIso_kernelLift_resolutionAug`: the augmentation is the
  kernel of the first differential.
* `DCAG.Cohomology.CechTotalComparison.resolutionDerivedComparison_naturality`: the comparison of
  the values of a functor on a resolution with its total right derived functor is natural.

## References

* [Stacks Project, Tag 01EN](https://stacks.math.columbia.edu/tag/01EN)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
* [Stacks Project, Tag 01EJ](https://stacks.math.columbia.edu/tag/01EJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

open DCAG.Cohomology.HigherDirectImagePresheaf

universe u

namespace DCAG.Cohomology.CechTotalComparison

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-! ### Kernels -/

/-- If `0 ⟶ T ⟶ A ⟶ A'` is exact, then `T` is the kernel of `A ⟶ A'`. -/
theorem isIso_kernelLift_of_mono_of_exact {B : Type*} [Category* B] [Abelian B]
    {T A A' : B} (f : T ⟶ A) (g : A ⟶ A') (hf : f ≫ g = 0) [Mono f]
    (hex : (ShortComplex.mk f g hf).Exact) :
    IsIso (kernel.lift g f hf) :=
  have : Mono (kernel.lift g f hf) := mono_of_mono_fac (kernel.lift_ι g f hf)
  have : Epi (kernel.lift g f hf) :=
    (ShortComplex.mk f g hf).exact_iff_epi_kernel_lift.1 hex
  isIso_of_mono_of_epi _

/-- A quasi-isomorphism `ψ : F[0] ⟶ K` is an isomorphism on cycles of degree zero if `K` is zero in
degree `-1`. -/
private lemma isIso_cyclesMap_of_quasiIso_single {B : Type*} [Category* B] [Abelian B] {F : B}
    {K : CochainComplex B ℤ} (hK : IsZero (K.X (-1)))
    (ψ : (HomologicalComplex.single B (up ℤ) 0).obj F ⟶ K) [QuasiIso ψ] :
    IsIso (HomologicalComplex.cyclesMap ψ 0) := by
  have : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).homologyπ 0) :=
    ((HomologicalComplex.single B (up ℤ) 0).obj F).isIso_homologyπ (-1) 0 (by simp)
      (HomologicalComplex.single_obj_d _ _ _ _ _)
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) (hK.eq_of_src _ _)
  have : IsIso (HomologicalComplex.homologyMap ψ 0) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ 0).1 inferInstance
  have : IsIso (HomologicalComplex.cyclesMap ψ 0 ≫ K.homologyπ 0) := by
    rw [← HomologicalComplex.homologyπ_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (K.homologyπ 0)

/-- If `ψ : F[0] ⟶ K` is a quasi-isomorphism and `K` is zero in degree `-1`, then `F` is the kernel
of the differential `K⁰ ⟶ K¹`. -/
lemma isIso_kernelLift_of_quasiIso_single {B : Type*} [Category* B] [Abelian B] {F : B}
    {K : CochainComplex B ℤ} (hK : IsZero (K.X (-1)))
    (ψ : (HomologicalComplex.single B (up ℤ) 0).obj F ⟶ K) [QuasiIso ψ] (ξ : F ⟶ K.X 0)
    (hξ : (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫ ξ = ψ.f 0)
    (hz : ξ ≫ K.d 0 1 = 0) :
    IsIso (kernel.lift (K.d 0 1) ξ hz) := by
  have hS : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0) :=
    ((HomologicalComplex.single B (up ℤ) 0).obj F).isIso_iCycles 0 1 (by simp)
      (HomologicalComplex.single_obj_d _ _ _ _ _)
  have hcyc := isIso_cyclesMap_of_quasiIso_single hK ψ
  let hker := K.cyclesIsKernel 0 1 (by simp)
  let e : K.cycles 0 ≅ kernel (K.d 0 1) :=
    IsLimit.conePointUniqueUpToIso hker (limit.isLimit _)
  have he : e.hom ≫ kernel.ι (K.d 0 1) = K.iCycles 0 :=
    IsLimit.conePointUniqueUpToIso_hom_comp hker (limit.isLimit _) WalkingParallelPair.zero
  have heq : HomologicalComplex.cyclesMap ψ 0 ≫ e.hom =
      ((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
          kernel.lift (K.d 0 1) ξ hz := by
    apply (cancel_mono (kernel.ι (K.d 0 1))).mp
    simp only [Category.assoc, he, kernel.lift_ι, HomologicalComplex.cyclesMap_i]
    rw [hξ]
  have h₁ : IsIso (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0 ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
        kernel.lift (K.d 0 1) ξ hz) := by
    rw [← heq]; infer_instance
  have h₂ : IsIso ((HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom ≫
      kernel.lift (K.d 0 1) ξ hz) :=
    IsIso.of_isIso_comp_left (((HomologicalComplex.single B (up ℤ) 0).obj F).iCycles 0) _
  exact IsIso.of_isIso_comp_left (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).hom _

/-- The isomorphism of a term of a complex with the term of its extension by zero is natural. -/
lemma extendXIso_naturality {B : Type*} [Category* B] [Abelian B] {K L : CochainComplex B ℕ}
    (φ : K ⟶ L) {i : ℕ} {i' : ℤ} (h : embeddingUpNat.f i = i') :
    (HomologicalComplex.extendMap φ embeddingUpNat).f i' ≫
        (L.extendXIso embeddingUpNat h).hom =
      (K.extendXIso embeddingUpNat h).hom ≫ φ.f i := by
  rw [HomologicalComplex.extendMap_f φ embeddingUpNat h]
  simp

/-! ### The augmentation of an injective resolution -/

/-- The augmentation `F ⟶ J⁰` of an injective resolution, with degrees in `ℤ`. -/
def resolutionAug {B : Type*} [Category* B] [Abelian B] {F : B} (J : InjectiveResolution F) :
    F ⟶ J.cochainComplex.X 0 :=
  (HomologicalComplex.singleObjXSelf (up ℤ) 0 F).inv ≫ J.ι'.f 0

/-- The augmentation of a resolution composed with the first differential is zero. -/
lemma resolutionAug_comp_d {B : Type*} [Category* B] [Abelian B] {F : B}
    (J : InjectiveResolution F) : resolutionAug J ≫ J.cochainComplex.d 0 1 = 0 := by
  have hd : ((CochainComplex.singleFunctor B 0).obj F).d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (up ℤ) 0 F 0 1
  dsimp only [resolutionAug]
  rw [Category.assoc, J.ι'.comm 0 1, hd, zero_comp, comp_zero]

/-- The augmentation of an injective resolution is the kernel of the first differential. -/
lemma isIso_kernelLift_resolutionAug {B : Type*} [Category* B] [Abelian B] {F : B}
    (J : InjectiveResolution F) :
    IsIso (kernel.lift (J.cochainComplex.d 0 1) (resolutionAug J) (resolutionAug_comp_d J)) :=
  isIso_kernelLift_of_quasiIso_single
    (CochainComplex.isZero_of_isStrictlyGE J.cochainComplex 0 (-1) (by lia)) J.ι'
    (resolutionAug J) (by simp [resolutionAug]) (resolutionAug_comp_d J)

/-! ### Naturality of the comparison with the total right derived functor -/

/-- A functor preserves commutative squares. -/
private theorem map_comp_eq_map_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {W Y Z T : C} {a : W ⟶ Y} {b : Y ⟶ T} {c : W ⟶ Z} {d : Z ⟶ T} (h : a ≫ b = c ≫ d) :
    G.map a ≫ G.map b = G.map c ≫ G.map d := by
  rw [← G.map_comp, ← G.map_comp, h]

/-- A commutative square with two opposite sides isomorphisms gives one with their inverses. -/
lemma comp_iso_inv_eq {C : Type*} [Category* C] {W Y Z T : C} (a : W ≅ Y) (b : Y ⟶ T)
    (c : W ⟶ Z) (d : Z ≅ T) (h : a.hom ≫ b = c ≫ d.hom) : b ≫ d.inv = a.inv ≫ c := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]

/-- The statement of `comp_iso_inv_eq` for morphisms that are isomorphisms. -/
lemma comp_inv_eq_inv_comp {C : Type*} [Category* C] {W Y Z T : C} (a : W ⟶ Y) (b : Y ⟶ T)
    (c : W ⟶ Z) (d : Z ⟶ T) [IsIso a] [IsIso d] (h : a ≫ b = c ≫ d) :
    b ≫ inv d = inv a ≫ c := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h]

/-- The isomorphism in `D⁺` of an object with its injective resolution is natural. -/
lemma resolutionDerivedIso_naturality {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (resolutionDerivedIso I).hom ≫ DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map
          (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
            resolutionCochainPlus I ⟶ resolutionCochainPlus J)) =
      (DerivedCategory.Plus.singleFunctor A 0).map f ≫ (resolutionDerivedIso J).hom := by
  have hnat : resolutionSinglePlusHom I ≫
      (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
        resolutionCochainPlus I ⟶ resolutionCochainPlus J) =
      (singleCochainPlusFunctor (A := A)).map f ≫ resolutionSinglePlusHom J :=
    ObjectProperty.hom_ext _ (resolutionSingleHom_naturality I J f ψ hψ).symm
  have hC := map_comp_eq_map_comp (HomotopyCategory.Plus.quotient A ⋙ DerivedCategory.Plus.Qh) hnat
  simp only [Functor.comp_map] at hC
  have hB : DerivedCategory.Plus.Qh.map
        ((singlePlusToCochainQuotientIso (A := A)).hom.app M) ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient A).map
        ((singleCochainPlusFunctor (A := A)).map f)) =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor A 0).map f) ≫
        DerivedCategory.Plus.Qh.map
          ((singlePlusToCochainQuotientIso (A := A)).hom.app N) :=
    map_comp_eq_map_comp DerivedCategory.Plus.Qh
      ((singlePlusToCochainQuotientIso (A := A)).hom.naturality f).symm
  have hA : (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app M ≫
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor A 0).map f) =
      (DerivedCategory.Plus.singleFunctor A 0).map f ≫
        (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app N :=
    ((Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.naturality f).symm
  rw [resolutionDerivedIso_hom_eq', resolutionDerivedIso_hom_eq']
  simp only [Category.assoc]
  rw [hC, reassoc_of% hB, reassoc_of% hA]

/-- The inverse of the unit of the total right derived functor is natural where it exists. -/
lemma inv_unit_naturality {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B) [Φ.Additive] [EnoughInjectives A]
    {Y Z : HomotopyCategory.Plus A} (g : Y ⟶ Z)
    [IsIso (Φ.rightDerivedFunctorPlusUnith.app Y)]
    [IsIso (Φ.rightDerivedFunctorPlusUnith.app Z)] :
    inv (Φ.rightDerivedFunctorPlusUnith.app Y) ≫
        (Φ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map g =
      Φ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map g) ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app Z) := by
  rw [← cancel_mono (Φ.rightDerivedFunctorPlusUnith.app Z), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Φ.rightDerivedFunctorPlusUnith.naturality g,
    IsIso.inv_hom_id_assoc]
  rfl

/-- The comparison of the values of `Φ` on a resolution with `RΦ` is natural in `D⁺`. -/
lemma derivedPlusResolutionIso_naturality {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B) [Φ.Additive]
    [EnoughInjectives A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (derivedPlusResolutionIso Φ I).hom ≫
        (Φ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
          ((HomotopyCategory.Plus.quotient A).map
            (⟨HomologicalComplex.extendMap ψ embeddingUpNat⟩ :
              resolutionCochainPlus I ⟶ resolutionCochainPlus J)) =
      Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f) ≫
        (derivedPlusResolutionIso Φ J).hom := by
  have hdI : (derivedPlusResolutionIso Φ I).hom =
      Φ.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))) := rfl
  have hdJ : (derivedPlusResolutionIso Φ J).hom =
      Φ.rightDerivedFunctorPlus.map (resolutionDerivedIso J).hom ≫
        inv (Φ.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus J))) := rfl
  rw [hdI, hdJ, Category.assoc, inv_unit_naturality, ← Category.assoc, ← Functor.map_comp,
    resolutionDerivedIso_naturality f I J ψ hψ, Functor.map_comp, Category.assoc]

/-- The comparison of the values of `Φ` on a resolution with `RΦ` is natural in the derived
category. -/
lemma resolutionDerivedComparison_naturality {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (Φ : A ⥤ B)
    [Φ.Additive] [EnoughInjectives A] {M N : A} (f : M ⟶ N) (I : InjectiveResolution M)
    (J : InjectiveResolution N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map f ≫ J.ι = I.ι ≫ ψ) :
    (resolutionDerivedComparison Φ I).hom ≫ DerivedCategory.Q.map
        ((Φ.mapHomologicalComplex (up ℤ)).map
          (HomologicalComplex.extendMap ψ embeddingUpNat)) =
      DerivedCategory.Plus.ι.map
          (Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f)) ≫
        (resolutionDerivedComparison Φ J).hom := by
  let φ := (Φ.mapHomologicalComplex (up ℤ)).map (HomologicalComplex.extendMap ψ embeddingUpNat)
  have hq : ((DerivedCategory.quotientCompQhIso B).app ((Φ.mapHomologicalComplex (up ℤ)).obj
          (HomologicalComplex.extend I.cocomplex embeddingUpNat))).hom ≫ DerivedCategory.Q.map φ =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map φ) ≫
        ((DerivedCategory.quotientCompQhIso B).app ((Φ.mapHomologicalComplex (up ℤ)).obj
          (HomologicalComplex.extend J.cocomplex embeddingUpNat))).hom :=
    ((DerivedCategory.quotientCompQhIso B).hom.naturality φ).symm
  have key : DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ I).hom ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient B (up ℤ)).map φ) =
      DerivedCategory.Plus.ι.map
          (Φ.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f)) ≫
        DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ J).hom :=
    map_comp_eq_map_comp DerivedCategory.Plus.ι (derivedPlusResolutionIso_naturality Φ f I J ψ hψ)
  rw [resolutionDerivedComparison_hom, resolutionDerivedComparison_hom]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg
    (fun m ↦ DerivedCategory.Plus.ι.map (derivedPlusResolutionIso Φ I).hom ≫ m) hq).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m ↦ m ≫ ((DerivedCategory.quotientCompQhIso B).app
    ((Φ.mapHomologicalComplex (up ℤ)).obj
      (HomologicalComplex.extend J.cocomplex embeddingUpNat))).hom) key).trans ?_
  exact Category.assoc _ _ _

/-- The map of injective resolutions induced by a morphism of objects. -/
noncomputable def resolutionMap {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    I.cochainComplex ⟶ J.cochainComplex :=
  HomologicalComplex.extendMap (InjectiveResolution.desc f J I) embeddingUpNat

/-- The map `resolutionMap` is compatible with the augmentations. See also
[SGA 2, Expose VIII, 1.4]. -/
lemma ι'_comp_resolutionMap {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (HomologicalComplex.single A (up ℤ) 0).map f ≫ J.ι' = I.ι' ≫ resolutionMap f I J :=
  resolutionSingleHom_naturality I J f (InjectiveResolution.desc f J I)
    (InjectiveResolution.desc_commutes f J I).symm

/-- The augmentations `resolutionAug` are natural. -/
lemma resolutionAug_naturality {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    resolutionAug I ≫ (resolutionMap f I J).f 0 = f ≫ resolutionAug J := by
  have h := HomologicalComplex.congr_hom (ι'_comp_resolutionMap f I J) 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    Category.assoc] at h
  dsimp only [resolutionAug]
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact h.symm

end DCAG.Cohomology.CechTotalComparison

end
