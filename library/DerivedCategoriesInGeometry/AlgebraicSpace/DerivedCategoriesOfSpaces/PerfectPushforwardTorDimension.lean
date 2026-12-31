/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectPushforwardTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FiniteTorDimensionTriangle
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# Finite Tor dimension of the derived direct image along a perfect morphism

Let `f : X ⟶ U` be a perfect morphism from a quasi-compact quasi-separated algebraic space to an
affine scheme and `E` a perfect complex on `X`. The derived sections `RΓ(U, Rf_* E)` have finite Tor
dimension. For `X` affine this is a statement on rings. The general case follows by induction over
elementary distinguished squares and the relative Mayer–Vietoris triangle.

## Main definitions

* `AlgebraicGeometry.Space.PreservesFiniteTorDimensionSections`: the condition on a morphism that
  the derived sections of the direct images of perfect complexes have finite Tor dimension.
* `AlgebraicGeometry.Space.modulePushforwardIsoEtaleModulePullbackOfIso`: the direct image along an
  isomorphism is the pullback along its inverse.

## Main results

* `AlgebraicGeometry.Space.isPerfect_comp_of_isEtale`: an étale morphism followed by a perfect
  morphism is perfect.
* `AlgebraicGeometry.Space.preservesFiniteTorDimensionSections_of_isPerfect`: the theorem.

## References

* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08JK](https://stacks.math.columbia.edu/tag/08JK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open CategoryTheory.PushforwardMayerVietoris

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The condition on a morphism `g` to an affine scheme `U` that for every K-injective complex `I`
that is a perfect object of the derived category, the derived sections of `g_* I` over `U` have
finite Tor dimension. -/
def PreservesFiniteTorDimensionSections {W : AlgebraicSpaces B S hS}
    (g : W ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)) : Prop :=
  letI := modulePushforward_additive B S hS g
  ∀ I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ, I.IsKInjective →
    (smallEtaleRingedSite B S hS W.1 W.2).IsPerfect (DerivedCategory.Q.obj I) →
    DCAG.TorAmplitude.HasFiniteTorDimensionCanonical
      Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineDerivedSections B S hS U).obj (DerivedCategory.Q.obj
        (((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))

/-! ### The Mayer–Vietoris step -/

section MayerVietoris

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `g : W ⟶ U` be a morphism, `j : Z ⟶ W` étale and `I` a K-injective perfect complex on `W`.
If `PreservesFiniteTorDimensionSections` holds for `g ∘ j`, then `Rg_* j_*(I|_Z)` has finite Tor
dimension over the ring of `U`. -/
private theorem hasFiniteTorDimensionCanonical_restrictPush
    (g : W ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    [(modulePushforward B S hS g).Additive]
    (RF : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)))
    (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective)
    (hperf : (smallEtaleRingedSite B S hS W.1 W.2).IsPerfect (DerivedCategory.Q.obj I))
    {Z : AlgebraicSpaces B S hS} (j : Z ⟶ W) (hj : IsEtale B S hS j.hom)
    (hZ : PreservesFiniteTorDimensionSections B S hS U (j ≫ g)) :
    DCAG.TorAmplitude.HasFiniteTorDimensionCanonical Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineDerivedSections B S hS U).obj (RF.obj (DerivedCategory.Q.obj
        (((etaleModulePullback.{u, u} B S hS j hj ⋙
          modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))) := by
  have := modulePushforward_additive B S hS (j ≫ g)
  have := modulePushforward_additive B S hS j
  let J : CochainComplex (Modules.{u, u} B S hS Z.1 Z.2) ℤ :=
    ((etaleModulePullback.{u, u} B S hS j hj).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hJ : J.IsKInjective := isKInjective_etaleModulePullback_of_isEtale B S hS j hj I hI
  obtain ⟨e₂⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α _
    (isKInjective_modulePushforward_of_isEtale B S hS j hj J hJ)
  let e₁ := (Functor.mapHomologicalComplexCompIso
    (Iso.refl (etaleModulePullback.{u, u} B S hS j hj ⋙ modulePushforward B S hS j))
    (ComplexShape.up ℤ)).symm.app I
  let e₃ := (Functor.mapHomologicalComplexCompIso (modulePushforwardCompIso B S hS j g)
    (ComplexShape.up ℤ)).app J
  exact DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso
    ((representedAffineDerivedSections B S hS U).mapIso
      (RF.mapIso (DerivedCategory.Q.mapIso e₁) ≪≫ e₂ ≪≫ DerivedCategory.Q.mapIso e₃)).symm
    (hZ J hJ (RingedSite.IsPerfect.of_iso _ (isPerfect_etaleModulePullback B S hS W j hj _ hperf)
      ((etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategoryFactors.app I)))

include hsq in
/-- Let `(U₀ ⊆ W, V ⟶ W)` be an elementary distinguished square, `I` a complex of modules on `W` and
`Φ` a triangulated functor from `D(𝒪_W)` to the derived category of a ring. If the values of `Φ` at
the direct images of the restrictions of `I` to `U₀`, `V` and `U₀ ×_W V` have finite Tor dimension,
then so does `Φ(I)`. -/
private theorem hasFiniteTorDimensionCanonical_obj_of_isElementaryDistinguishedSquare
    {R : Type u} [CommRing R]
    (Φ : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤ DerivedCategory (ModuleCat.{u} R))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ)
    (hU : DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R (Φ.obj (DerivedCategory.Q.obj
      (((edsRestrictPushOpen B S hS hsq).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))))
    (hV : DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R (Φ.obj (DerivedCategory.Q.obj
      (((edsRestrictPushEtale B S hS hsq).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))))
    (hP : DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R (Φ.obj (DerivedCategory.Q.obj
      (((edsRestrictPushInter B S hS hsq).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))) :
    DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R (Φ.obj (DerivedCategory.Q.obj I)) := by
  obtain ⟨δ, hT⟩ := mem_distTriang_unitBiprod_of_natural_shortExact
    (edsAdjOpen B S hS hsq).unit (edsAdjEtale B S hS hsq).unit
    (conjugateEquiv ((edsAdjOpen B S hS hsq).comp (edsLowerShriekAdjOpen B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (zero_edsRestrictPushMayerVietorisLowerShriek B S hS hsq)
    (shortExact_edsRestrictPushMayerVietorisLowerShriek B S hS hsq) I
  have h₂ := DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_obj₂ _
    (Φ.map_distinguished _ (binaryBiproductTriangle_distinguished
      (DerivedCategory.Q.obj (((edsRestrictPushOpen B S hS hsq).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I))
      (DerivedCategory.Q.obj (((edsRestrictPushEtale B S hS hsq).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)))) hU hV
  exact DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_obj₁ _ (Φ.map_distinguished _ hT) h₂ hP

include hsq in
/-- Let `(U₀ ⊆ W, V ⟶ W)` be an elementary distinguished square and `g` a morphism from `W` to an
affine scheme `U`. If the condition `PreservesFiniteTorDimensionSections` holds for the restrictions
of `g` to `U₀`, `V` and `U₀ ×_W V`, then it holds for `g`. -/
theorem preservesFiniteTorDimensionSections_of_isElementaryDistinguishedSquare
    (g : W ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hU : PreservesFiniteTorDimensionSections B S hS U (edsOpenHom B S hS hsq ≫ g))
    (hV : PreservesFiniteTorDimensionSections B S hS U (edsEtaleHom B S hS hsq ≫ g))
    (hP : PreservesFiniteTorDimensionSections B S hS U (edsInterHom B S hS hsq ≫ g)) :
    PreservesFiniteTorDimensionSections B S hS U g := by
  intro I hI hperf
  let := modulePushforward_additive B S hS g
  have := hasRightDerivedFunctor_modulePushforward B S hS g
  let RF := ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
  let α := ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS g) RF α
  have key {Z : AlgebraicSpaces B S hS} (j : Z ⟶ W) (hj : IsEtale B S hS j.hom) :=
    hasFiniteTorDimensionCanonical_restrictPush B S hS U g RF α I hI hperf j hj
  obtain ⟨e⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α I hI
  exact DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso
    ((representedAffineDerivedSections B S hS U).mapIso e)
    (hasFiniteTorDimensionCanonical_obj_of_isElementaryDistinguishedSquare B S hS hsq
      (RF ⋙ representedAffineDerivedSections B S hS U) I (key _ (isEtale_edsOpenHom B S hS hsq) hU)
      (key _ (isEtale_edsEtaleHom B S hS hsq) hV) (key _ (isEtale_edsInterHom B S hS hsq) hP))

end MayerVietoris

/-! ### The affine case -/

section Affine

/-- An étale morphism followed by a perfect morphism is perfect. -/
theorem isPerfect_comp_of_isEtale {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {j : F ⟶ G}
    {f : G ⟶ H} (hj : IsEtale B S hS j) (hf : IsPerfect B S hS f) : IsPerfect B S hS (j ≫ f) :=
  fun U V a b h ha hb hcomm =>
    hf U V (a ≫ j) b h (hj U a ha) hb (hcomm.trans (Category.assoc a j f).symm)

/-- The direct image of modules along an isomorphism of algebraic spaces is the étale pullback along
its inverse. -/
def modulePushforwardIsoEtaleModulePullbackOfIso {Y Y' : AlgebraicSpaces B S hS} (κ : Y ⟶ Y')
    (ι : Y' ⟶ Y) (hκι : κ ≫ ι = 𝟙 Y) (hικ : ι ≫ κ = 𝟙 Y') (hκ : IsEtale B S hS κ.hom)
    (hι : IsEtale B S hS ι.hom) :
    modulePushforward B S hS κ ≅ etaleModulePullback.{u, u} B S hS ι hι :=
  have hid : IsEtale B S hS (𝟙 Y : Y ⟶ Y).hom := isEtale_of_isIso B S hS (𝟙 Y.1)
  have hid' : IsEtale B S hS (𝟙 Y' : Y' ⟶ Y').hom := isEtale_of_isIso B S hS (𝟙 Y'.1)
  have hικ' : IsEtale B S hS (ι ≫ κ : Y' ⟶ Y').hom := isEtale_comp B S hS hι hκ
  have hκι' : IsEtale B S hS (κ ≫ ι : Y ⟶ Y).hom := isEtale_comp B S hS hκ hι
  let eq : Modules.{u, u} B S hS Y'.1 Y'.2 ≌ Modules.{u, u} B S hS Y.1 Y.2 :=
    CategoryTheory.Equivalence.mk (etaleModulePullback.{u, u} B S hS κ hκ)
      (etaleModulePullback.{u, u} B S hS ι hι)
      ((etaleModulePullbackIdIso B S hS hid').symm ≪≫
        eqToIso (etaleModulePullback_congr B S hS hid' hικ' hικ.symm) ≪≫
        (etaleModulePullbackCompIso B S hS ι κ hι hκ hικ').symm)
      (etaleModulePullbackCompIso B S hS κ ι hκ hι hκι' ≪≫
        eqToIso (etaleModulePullback_congr B S hS hκι' hid hκι) ≪≫
        etaleModulePullbackIdIso B S hS hid)
  (etaleModulePullbackAdjunction B S hS κ hκ).rightAdjointUniq eq.toAdjunction

variable {U}

/-- The direct image of a perfect complex along an isomorphism of algebraic spaces is perfect. -/
private theorem isPerfect_modulePushforward_of_iso {Y Y' : AlgebraicSpaces B S hS} (κ : Y ≅ Y')
    [(modulePushforward B S hS κ.hom).Additive]
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ)
    (hI : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect (DerivedCategory.Q.obj I)) :
    (smallEtaleRingedSite B S hS Y'.1 Y'.2).IsPerfect (DerivedCategory.Q.obj
      (((modulePushforward B S hS κ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have : IsIso κ.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map κ.hom))
  have : IsIso κ.inv.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map κ.inv))
  have hι : IsEtale B S hS κ.inv.hom := isEtale_of_isIso B S hS _
  let eκ := modulePushforwardIsoEtaleModulePullbackOfIso B S hS κ.hom κ.inv κ.hom_inv_id
    κ.inv_hom_id (isEtale_of_isIso B S hS _) hι
  have := etaleModulePullback_additive.{u, u} B S hS κ.inv hι
  have := preservesFiniteLimits_etaleModulePullback B S hS κ.inv hι
  have := preservesFiniteColimits_etaleModulePullback B S hS κ.inv hι
  exact RingedSite.IsPerfect.of_iso _ (isPerfect_etaleModulePullback B S hS Y κ.inv hι _ hI)
    ((etaleModulePullback.{u, u} B S hS κ.inv hι).mapDerivedCategoryFactors.app I ≪≫
      DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex eκ (ComplexShape.up ℤ)).symm.app I))

/-- Let `κ : Y ≅ T` be an isomorphism from an algebraic space to an affine scheme and `T ⟶ U` a
perfect morphism of affine schemes. Then `PreservesFiniteTorDimensionSections` holds for `Y ⟶ U`. -/
private theorem preservesFiniteTorDimensionSections_iso_comp {Y : AlgebraicSpaces B S hS}
    {T : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (κ : Y ≅ ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) (g : T ⟶ U)
    (hg : IsPerfect B S hS (representedSpaceMap B S hS g).hom) :
    PreservesFiniteTorDimensionSections B S hS U (κ.hom ≫ representedSpaceMap B S hS g) := by
  have : IsIso κ.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map κ.hom))
  have hκ : IsEtale B S hS κ.hom.hom := isEtale_of_isIso B S hS _
  intro I hI hperf
  have := modulePushforward_additive B S hS κ.hom
  have := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
  have := modulePushforward_additive B S hS (κ.hom ≫ representedSpaceMap B S hS g)
  let J : CochainComplex (Modules.{u, u} B S hS _ _) ℤ :=
    ((modulePushforward B S hS κ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hJ : J.IsKInjective := isKInjective_modulePushforward_of_isEtale B S hS κ.hom hκ I hI
  have := hasRightDerivedFunctor_modulePushforward B S hS (representedSpaceMap B S hS g)
  obtain ⟨eR⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS
    (representedSpaceMap B S hS g) (DCAG.DerivedFunctor.totalRightDerived
      (modulePushforward B S hS (representedSpaceMap B S hS g)))
    (Functor.totalRightDerivedUnit _ _ _) J hJ
  exact DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso
    ((representedAffineDerivedSections B S hS U).mapIso (eR ≪≫ DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (modulePushforwardCompIso B S hS κ.hom
        (representedSpaceMap B S hS g)) (ComplexShape.up ℤ)).app I)))
    ((DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical _ _).2
      (exists_hasTorAmplitudeCanonical_representedAffineDerivedSections_derivedPushforward B S hS g
        hg _ (isPerfect_modulePushforward_of_iso B S hS κ I hperf)))

/-- The condition `PreservesFiniteTorDimensionSections` holds for a perfect morphism from an affine
algebraic space to an affine scheme. -/
theorem preservesFiniteTorDimensionSections_of_isAffineSpace {Y : AlgebraicSpaces B S hS}
    (hY : IsAffineSpace B S hS Y.1)
    (m : Y ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hm : IsPerfect B S hS m.hom) : PreservesFiniteTorDimensionSections B S hS U m := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hY
  let κ : Y ≅ (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) :=
    ObjectProperty.isoMk _ e
  let g : T ⟶ U := yoneda.preimage (e.inv ≫ m.hom)
  have hg : representedSpaceMap B S hS g = κ.inv ≫ m := ObjectProperty.hom_ext _ (by
    simp only [schemeSpaceMap_hom, Functor.map_preimage, ObjectProperty.FullSubcategory.comp_hom, g]
    rfl)
  rw [← κ.hom_inv_id_assoc m, ← hg]
  refine preservesFiniteTorDimensionSections_iso_comp B S hS κ g ?_
  rw [hg]
  exact isPerfect_comp_of_isEtale B S hS (isEtale_of_isIso B S hS e.inv) hm

end Affine

/-! ### The induction -/

/-- Let `f` be a perfect morphism from a quasi-compact quasi-separated algebraic space to an affine
scheme `U`. For every perfect complex `E`, the derived sections of `Rf_* E` over `U` have finite Tor
dimension. -/
theorem preservesFiniteTorDimensionSections_of_isPerfect
    {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS))
    (hf : IsPerfect B S hS f.hom)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    PreservesFiniteTorDimensionSections B S hS U f := by
  have key := qcqs_induction_on_self B S hS X hqc hqs
    (fun Z z => IsEtale B S hS z → ∀ (hZ' : IsAlgebraicSpace B S hS Z)
      (g : (⟨Z, hZ'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩),
      g.hom = z ≫ f.hom → PreservesFiniteTorDimensionSections B S hS U g)
    (fun V hV _ _ g hg => preservesFiniteTorDimensionSections_of_isAffineSpace B S hS hV g
      (hg ▸ isPerfect_comp_of_isEtale B S hS V.2 hf))
    (fun W V U₀ f₀ hf₀ hsq _ _ _ _ hPU hPV hPP _ _ g hg => by
      refine preservesFiniteTorDimensionSections_of_isElementaryDistinguishedSquare B S hS U hsq g
        (hPU (isEtale_comp B S hS (isEtale_edsOpenHom B S hS hsq) W.2) _ _ ?_)
        (hPV V.2 _ _ ?_)
        (hPP (Category.assoc _ _ W.1.hom.hom ▸
          isEtale_comp B S hS (isEtale_edsInterHom B S hS hsq) W.2) _ _ ?_)
      · exact (congrArg (U₀.ι ≫ ·) hg).trans (Category.assoc _ _ _).symm
      · exact (congrArg (f₀ ≫ ·) hg).trans (by rw [← hf₀, Category.assoc])
      · exact (congrArg ((pullback.fst U₀.ι f₀ ≫ U₀.ι) ≫ ·) hg).trans
          (by simp only [Category.assoc]))
  exact key (isEtale_of_isIso B S hS _) X.2 f (Category.id_comp _).symm

end AlgebraicGeometry.Space

end
