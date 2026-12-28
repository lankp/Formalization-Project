/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.BaseChange.Adjoints.Defs
import FourierMukai.BaseChange.Cube.Defs
import FourierMukai.BaseChange.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Duality.Defs
import FourierMukai.Examples.Defs
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.IntegralTransform.Kernels.Induced.Defs
import FourierMukai.Mates.Defs
import FourierMukai.Mates.Monoidal.Defs
import FourierMukai.Mates.PullPush.Defs
import FourierMukai.Openness.Defs
import FourierMukai.Perfectness.Defs
import FourierMukai.Reflexivity.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSubmodulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompactImageFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InverseImageSliceTensor
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import FourierMukai.BaseChange.Adjoints.DiagonalAdjointKernel
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnits
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates
import FourierMukai.IntegralTransform.Kernels.InducedByKernels
import FourierMukai.IntegralTransform.Kernels.NonInducedCounit
import FourierMukai.Openness.ConeIndependence

/-!
# Adjunctions and morphisms of kernels: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on units and counits that are not induced by morphisms
of kernels (Example-Claim C.4 and Remark C.5), proved from the library's tagged theorems.  This is a
part of the solution module `FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.RelativelyPerfect
open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Example-Claim C.4**, the kernel `K`, by
`FourierMukai.IntegralTransform.perf_isRelativelyPerfect_diagSum`. -/
theorem cmp_ex_unit_perfect {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    Perf _ (diagSumKernel f 1) ∧ IsRelPerfOverFst f f
      (diagSumKernel f 1) ∧
      IsRelPerfOverSnd f f (diagSumKernel f 1) := by
  have : IsIso (X := (BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ))
      (Y := Spec (.of k)) (𝟙 (Spec (.of k))) := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  obtain ⟨hf, -⟩ := exists_natTrans_shift_one_ne_of_isCurve (hS := hS) π
  exact perf_isRelativelyPerfect_diagSum
    (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 (Spec (.of k))) hf
    ((isSmooth_yoneda_map_iff B S hS π).2 ‹_›) 1

/-- **Example-Claim C.4**, the kernel `Kʳ`, by
`FourierMukai.BaseChange.rightAdjointKernelDiagSumIso`. -/
theorem cmp_ex_unit_right_adjoint_kernel {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (hp : IsQcqsHom (pullback.snd f f)) (hK : Dqc _ (diagSumKernel f 1))
      (hKr : Dqc _ (diagSumKernel f (-1))),
      ∀ {Q : D B S hS (Limits.pullback f f) ⥤ (Dqc (Limits.pullback f f)).FullSubcategory}
        (adj : (Dqc (Limits.pullback f f)).ι ⊣ Q),
        Nonempty (BaseChange.rightAdjointKernel f f hp adj ⟨_, hK⟩ ≅ ⟨_, hKr⟩) := by
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (IsNoetherian (Spec (.of k)))
  obtain ⟨hf, -⟩ := exists_natTrans_shift_one_ne_of_isCurve (hS := hS) π
  have hN := isNoetherian_yoneda_of_isNoetherian
    (AlgebraicSpace.fieldObject hS hk σ)
  have hY := BaseChange.isNoetherianSpace_of_isProperHom _ hN hf
  exact ⟨BaseChange.isQcqsHom_snd _ _ hY
      (BaseChange.isNoetherianSpace_of_isProperHom _ hY (BaseChange.isProperHom_snd hf)) hf,
    (BaseChange.diagSumQc hf 1).property, (BaseChange.diagSumQc hf (-1)).property,
    fun adj ↦ ⟨BaseChange.rightAdjointKernelDiagSumIso hN hf _ adj 1⟩⟩

/-- **Example-Claim C.4**, by `FourierMukai.IntegralTransform.diagSumAdjunction_unit_ne`, as
`FourierMukai.IntegralTransform.exists_adjunction_unit_ne`. -/
theorem cmp_ex_unit {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ adj : transformDb hK ⊣ transformDb hKr, adj.CommShift ℤ ∧
        ∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom := by
  obtain ⟨hf, ζ, _, h⟩ := exists_natTrans_shift_one_ne_of_isCurve π
  exact ⟨isStableUnderShift_dbCoh _, preservesDbCoh_diagSum hf 1,
    preservesDbCoh_diagSum hf (-1), preservesDbCoh_diagCompositeKernel hf 1 (-1),
    diagCompositeIso hf 1 (-1) (by simp), commShift_diagCompositeIso_hom hf _ _ _,
    isDiagCompositeIso_diagCompositeIso hf _, diagSumAdjunction hf ζ,
    commShift_diagSumAdjunction hf, fun u hu ↦ diagSumAdjunction_unit_ne hf ζ h u
      ((eq_diagDbIso_inv_comp_iff hf _ _ _ u).2 hu)⟩

attribute [local instance 10000] DerivedCategory.instAdditiveShiftFunctorInt in
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark C.5**, the counit, by `FourierMukai.IntegralTransform.diagSumAdjunction_counit_ne`, as
`FourierMukai.IntegralTransform.exists_adjunction_counit_ne`. -/
theorem cmp_rem_enhanced_counit_not_from_kernels {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (hN' : preservesDbCoh f f (diagCompositeKernel f (-1) 1))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ κ' : transformDb hN' ≅ transformDb hKr ⋙ transformDb hK,
      NatTrans.CommShift κ'.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ' ∧
      ∃ (ζ : 𝟭 (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory ⟶
          shiftFunctor (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory (1 : ℤ))
        (adj : transformDb hK ⊣ transformDb hKr),
        (∀ A, (ζ.app A)⟦(1 : ℤ)⟧' = -ζ.app (A⟦(1 : ℤ)⟧)) ∧ adj.CommShift ℤ ∧
        (∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧,
          ¬ ∀ A, diagCounit f A.obj ≫ (ζ.app A).hom =
            (transformOverMap f f w).app A.obj ≫ diagShiftCounit f 1 A.obj ≫
              ((DbCoh _).ι.commShiftIso (1 : ℤ)).inv.app A) ∧
        (∀ A, letI ε := (κ'.hom.app A).hom ≫ (adj.counit.app A).hom
          (transformOverMap f f (biprod.inl ≫ biprod.inl)).app A.obj ≫ ε =
              diagCounit f A.obj ∧
            (transformOverMap f f (biprod.inr ≫ biprod.inl)).app A.obj ≫ ε =
              -(diagShiftCounit f (-1) A.obj ≫
                ((DbCoh _).ι.commShiftIso (-1 : ℤ)).inv.app A ≫ (ζ.app (A⟦(-1 : ℤ)⟧) ≫
                  (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).hom.app A).hom) ∧
            (transformOverMap f f (biprod.inl ≫ biprod.inr)).app A.obj ≫ ε = 0 ∧
            (transformOverMap f f (biprod.inr ≫ biprod.inr)).app A.obj ≫ ε =
              diagCounit f A.obj) ∧
        (∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        ∀ v : diagCompositeKernel f (-1) 1 ⟶ diagKernel f,
          ¬ ∀ A, (κ'.hom.app A).hom ≫ (adj.counit.app A).hom =
            (transformOverMap f f v).app A.obj ≫ diagCounit f A.obj := by
  obtain ⟨hf, ζ, _, h⟩ := exists_natTrans_shift_one_ne_of_isCurve π
  exact ⟨isStableUnderShift_dbCoh _, preservesDbCoh_diagSum hf 1,
    preservesDbCoh_diagSum hf (-1), preservesDbCoh_diagCompositeKernel hf 1 (-1),
    preservesDbCoh_diagCompositeKernel hf (-1) 1,
    diagCompositeIso hf 1 (-1) (by simp), commShift_diagCompositeIso_hom hf _ _ _,
    isDiagCompositeIso_diagCompositeIso hf _, diagCompositeIso hf (-1) 1 (by simp),
    commShift_diagCompositeIso_hom hf _ _ _,
    isDiagCompositeIso_diagCompositeIso hf _, ζ, diagSumAdjunction hf ζ,
    shift_app_eq_neg_app_shift ζ,
    commShift_diagSumAdjunction hf,
    fun w hw ↦ h w ((natTrans_shift_one_eq_iff hf w).2 hw),
    diagSumAdjunction_counit_components_hom hf ζ,
    fun u hu ↦ diagSumAdjunction_unit_ne hf ζ h u
      ((eq_diagDbIso_inv_comp_iff hf _ _ _ u).2 hu),
    fun v hv ↦ diagSumAdjunction_counit_ne hf h v
      ((eq_inv_comp_diagDbIso_hom_iff hf _ _ _ v).2 hv)⟩

/-- **Remark C.5**, the automorphism, by `FourierMukai.IntegralTransform.diagSumAut_hom_ne`, as
`FourierMukai.IntegralTransform.exists_twist_ne`. -/
theorem cmp_rem_enhanced_tau_not_from_kernels {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ (adj adj' : transformDb hK ⊣ transformDb hKr)
        (τ : transformDb hKr ≅ transformDb hKr),
        adj.CommShift ℤ ∧ adj'.CommShift ℤ ∧ NatTrans.CommShift τ.hom ℤ ∧
        adj'.unit = adj.unit ≫ Functor.whiskerLeft _ τ.hom ∧
        adj'.counit = Functor.whiskerRight τ.inv _ ≫ adj.counit ∧
        (∃ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        (∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj'.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        ∀ v : diagSumKernel f (-1) ⟶ diagSumKernel f (-1),
          ¬ ∀ A, (τ.hom.app A).hom = (transformOverMap f f v).app A.obj := by
  obtain ⟨hf, ζ, _, h⟩ := exists_natTrans_shift_one_ne_of_isCurve π
  exact ⟨isStableUnderShift_dbCoh _, preservesDbCoh_diagSum hf 1,
    preservesDbCoh_diagSum hf (-1), preservesDbCoh_diagCompositeKernel hf 1 (-1),
    diagCompositeIso hf 1 (-1) (by simp), commShift_diagCompositeIso_hom hf _ _ _,
    isDiagCompositeIso_diagCompositeIso hf _, diagSumBaseAdjunction hf,
    diagSumAdjunction hf ζ, diagSumAut hf ζ,
    commShift_diagSumBaseAdjunction hf, commShift_diagSumAdjunction hf,
    commShift_diagSumAut_hom hf ζ, diagSumAdjunction_unit_eq hf ζ,
    diagSumAdjunction_counit_eq hf ζ,
    exists_diagCounit_comp_diagSumBaseAdjunction_unit_eq hf,
    fun u hu ↦ diagSumAdjunction_unit_ne hf ζ h u
      ((eq_diagDbIso_inv_comp_iff hf _ _ _ u).2 hu),
    diagSumAut_hom_app_hom_ne hf h⟩

/-- **Remark C.5**, kernels do not determine units, counits or mates, as
`FourierMukai.IntegralTransform.exists_adjunctions_ne`. -/
theorem cmp_rem_enhanced_kernels_do_not_determine {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (adj adj' : transformDb hK ⊣ transformDb hKr),
      adj.CommShift ℤ ∧ adj'.CommShift ℤ ∧ adj.unit ≠ adj'.unit ∧ adj.counit ≠ adj'.counit ∧
        conjugateEquiv adj adj' (𝟙 _) ≠ conjugateEquiv adj adj (𝟙 _) := by
  obtain ⟨hf, ζ, _, h⟩ := exists_natTrans_shift_one_ne_of_isCurve π
  have h₁ : (diagSumBaseAdjunction hf).unit ≠
    (diagSumAdjunction hf ζ).unit :=
    fun hu ↦ diagSumAdjunction_unit_ne hf ζ h _
      (hu.symm.trans (diagSumBaseAdjunction_unit hf))
  exact ⟨isStableUnderShift_dbCoh _, preservesDbCoh_diagSum hf
    1,
    preservesDbCoh_diagSum hf (-1),
    diagSumBaseAdjunction hf, diagSumAdjunction hf ζ,
    commShift_diagSumBaseAdjunction hf,
      commShift_diagSumAdjunction hf, h₁,
    fun h₂ ↦ h₁ (congr_arg Adjunction.unit (Adjunction.ext_counit h₂)),
    fun h₂ ↦ h₁ (Adjunction.unit_eq_of_conjugateEquiv_eq _ _ h₂)⟩

/-- **Remark C.5**, independence of the adjunction data, by `isIso_unit_iff_of_adjunction`,
`isIso_counit_iff_of_adjunction`, `FourierMukai.Openness.derivedFibreSupport_cone_unit_eq` and
`FourierMukai.Openness.derivedFibreSupport_cone_counit_eq`, as
`FourierMukai.Openness.image_derivedFibreSupport_cones_eq`. -/
theorem cmp_rem_enhanced_theorem_12_3_independent {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') {L : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory} (h h' : L ⊣ R) :
    (IsIso h.unit ↔ IsIso h'.unit) ∧ (IsIso h.counit ↔ IsIso h'.counit) ∧
      (∀ (G : (Dqc Y₁).FullSubcategory) {C C' : D B S hS Y₁} {v : (R.obj (L.obj G)).obj ⟶ C}
        {w : C ⟶ G.obj⟦(1 : ℤ)⟧} {v' : (R.obj (L.obj G)).obj ⟶ C'} {w' : C' ⟶ G.obj⟦(1 : ℤ)⟧},
        Triangle.mk (h.unit.app G).hom v w ∈ distTriang (D B S hS Y₁) →
        Triangle.mk (h'.unit.app G).hom v' w' ∈ distTriang (D B S hS Y₁) →
        ptsMap f₁ '' {p | ∃ x : Representative Y₁, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj C)} =
          ptsMap f₁ '' {p | ∃ x : Representative Y₁, x.Represents p ∧
            ¬ IsZero ((pull x.hom).obj C')}) ∧
      ∀ (G : (Dqc Y₂).FullSubcategory) {C C' : D B S hS Y₂} {v : G.obj ⟶ C}
        {w : C ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧} {v' : G.obj ⟶ C'}
        {w' : C' ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧},
        Triangle.mk (h.counit.app G).hom v w ∈ distTriang (D B S hS Y₂) →
        Triangle.mk (h'.counit.app G).hom v' w' ∈ distTriang (D B S hS Y₂) →
        ptsMap f₂ '' {p | ∃ x : Representative Y₂, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj C)} =
          ptsMap f₂ '' {p | ∃ x : Representative Y₂, x.Represents p ∧
            ¬ IsZero ((pull x.hom).obj C')} := by
  refine ⟨FourierMukai.CategoricalPreliminaries.Adjunction.isIso_unit_iff_of_adjunction h h',
    FourierMukai.CategoricalPreliminaries.Adjunction.isIso_counit_iff_of_adjunction h h', ?_, ?_⟩
  · exact fun G _ _ _ _ _ _ hT hT' ↦
      congr_arg (ptsMap f₁ '' ·) (Openness.derivedFibreSupport_cone_unit_eq h h' G hT hT')
  · exact fun G _ _ _ _ _ _ hT hT' ↦
      congr_arg (ptsMap f₂ '' ·) (Openness.derivedFibreSupport_cone_counit_eq h h' G hT hT')

end GL26
