/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules,
docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentDerivedPushforwardAffine
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePushforwardFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardEtaleRestrictionNoShriekData
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QcohDerived
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# The derived direct image of algebraic spaces preserves `D_QCoh`

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over a scheme
`S`. Then `Rf_*` takes `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.PreservesQuasicoherentCohomology`: the direct image takes K-injective
  complexes with quasi-coherent cohomology to complexes with quasi-coherent cohomology

## Main results

* `AlgebraicGeometry.Space.preservesQuasicoherentCohomology_of_isElementaryDistinguishedSquare`
* `AlgebraicGeometry.Space.preservesQuasicoherentCohomology`
* `AlgebraicGeometry.Space.qcohDerived_rightDerived_obj`

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open CategoryTheory.PushforwardMayerVietoris

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image along `g` takes K-injective complexes with quasi-coherent cohomology to
complexes with quasi-coherent cohomology. -/
def PreservesQuasicoherentCohomology {W Y : AlgebraicSpaces B S hS} (g : W ⟶ Y) : Prop :=
  ∀ I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ, I.IsKInjective →
    (∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) → ∀ q : ℤ,
      ((((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology
        q).IsQuasicoherentOnSite

/-! ### Étale pullbacks and pushforwards of K-injective complexes -/

/-- The restriction of a complex with quasi-coherent cohomology along an étale morphism has
quasi-coherent cohomology. -/
theorem isQuasicoherentOnSite_homology_etaleModulePullback {W Z : AlgebraicSpaces B S hS}
    (j : W ⟶ Z) (hj : IsEtale B S hS j.hom)
    (I : CochainComplex (Modules.{u, u} B S hS Z.1 Z.2) ℤ)
    (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) (q : ℤ) :
    ((((etaleModulePullback.{u, u} B S hS j hj).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology q).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso ((I.sc q).mapHomologyIso
      (etaleModulePullback.{u, u} B S hS j hj)).symm
    (isQuasicoherentOnSite_etaleModulePullback B S hS j hj _ (hqc q))

/-- The direct image of a K-injective complex along an étale morphism is K-injective. -/
theorem isKInjective_modulePushforward_of_isEtale {W Z : AlgebraicSpaces B S hS}
    (j : W ⟶ Z) (hj : IsEtale B S hS j.hom)
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  let := hI
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (modulePushforward B S hS j)
    (etaleModulePullback.{u, u} B S hS j hj) (etaleModulePullbackAdjunction B S hS j hj) I

/-! ### From complexes to the derived category -/

/-- Having quasi-coherent cohomology sheaves is invariant under isomorphism in `D(𝒪_Y)`. -/
instance (Y : AlgebraicSpaces B S hS) : (QcohDerived B S hS Y).IsClosedUnderIsomorphisms :=
  ⟨fun e h n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e) (h n)⟩

/-- Let `I` be a K-injective complex.  If every right derived functor of `g_*` takes `I` to
`D_QCoh`, then `g_* I` has quasi-coherent cohomology. -/
private theorem qcohDerived_Q_obj_pushforward_of_forall_rightDerived
    {W Y : AlgebraicSpaces B S hS} (g : W ⟶ Y)
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective)
    (h : ∀ (RF : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
      (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
      [RF.IsRightDerivedFunctor α
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))],
      QcohDerived B S hS Y (RF.obj (DerivedCategory.Q.obj I))) :
    QcohDerived B S hS Y (DerivedCategory.Q.obj
      (((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have := hasRightDerivedFunctor_modulePushforward B S hS g
  let RF := ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
  let α := ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
  obtain ⟨e⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α I hI
  exact (QcohDerived B S hS Y).prop_of_iso e (h RF α)

/-! ### The Mayer–Vietoris step -/

section MayerVietoris

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {W Y : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `RF` be a right derived functor of the direct image along `g : W ⟶ Y`, let `j : Z ⟶ W` be
étale such that the direct image along `j ≫ g` preserves quasi-coherent cohomology of K-injective
complexes, and let `I` be a K-injective complex with quasi-coherent cohomology.  Then
`RF(j_*(I|_Z))` has quasi-coherent cohomology. -/
private theorem qcohDerived_rightDerived_obj_restrictPush {W Y Z : AlgebraicSpaces B S hS}
    (g : W ⟶ Y)
    (RF : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]
    (I : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (hI : I.IsKInjective)
    (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) (j : Z ⟶ W) (hj : IsEtale B S hS j.hom)
    (hZ : PreservesQuasicoherentCohomology B S hS (j ≫ g)) :
    QcohDerived B S hS Y (RF.obj (DerivedCategory.Q.obj
      (((etaleModulePullback.{u, u} B S hS j hj ⋙
        modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) := by
  let J := ((etaleModulePullback.{u, u} B S hS j hj).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  have hJ : CochainComplex.IsKInjective J :=
    isKInjective_etaleModulePullback_of_isEtale B S hS j hj I hI
  let e₁ : ((etaleModulePullback.{u, u} B S hS j hj ⋙
        modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ≅
      ((modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj J :=
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (etaleModulePullback.{u, u} B S hS j hj ⋙ modulePushforward B S hS j))
      (ComplexShape.up ℤ)).app I).symm
  obtain ⟨e₂⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α _
    (isKInjective_modulePushforward_of_isEtale B S hS j hj J hJ)
  let e₃ : ((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((modulePushforward B S hS j).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≅
      ((modulePushforward B S hS (j ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj J :=
    (Functor.mapHomologicalComplexCompIso (modulePushforwardCompIso B S hS j g)
      (ComplexShape.up ℤ)).app J
  refine (QcohDerived B S hS Y).prop_of_iso
    ((RF.mapIso (DerivedCategory.Q.mapIso e₁) ≪≫ e₂ ≪≫ DerivedCategory.Q.mapIso e₃).symm) ?_
  rw [qcohDerived_Q_obj_iff]
  exact hZ J hJ (fun q ↦ isQuasicoherentOnSite_homology_etaleModulePullback B S hS j hj I hqc q)

/-- Let `T` be a triangulated functor to `D(𝒪_Y)`.  If `T A` and `T C` have quasi-coherent
cohomology, then so has `T (A ⊞ C)`. -/
private theorem qcohDerived_obj_biprod {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {Y : AlgebraicSpaces B S hS}
    (T : D ⥤ DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) [T.CommShift ℤ] [T.IsTriangulated]
    {A C : D} (hA : QcohDerived B S hS Y (T.obj A)) (hC : QcohDerived B S hS Y (T.obj C)) :
    QcohDerived B S hS Y (T.obj (A ⊞ C)) :=
  (QcohDerived B S hS Y).ext_of_isTriangulatedClosed₂
    (T.mapTriangle.obj (binaryBiproductTriangle A C))
    (T.map_distinguished _ (binaryBiproductTriangle_distinguished _ _)) hA hC

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square and `g : W ⟶ Y` a morphism.  If the
direct images along `U ⟶ Y`, `V ⟶ Y` and `U ×_W V ⟶ Y` preserve quasi-coherent cohomology of
K-injective complexes, then so does that along `g`. -/
theorem preservesQuasicoherentCohomology_of_isElementaryDistinguishedSquare (g : W ⟶ Y)
    (hU : PreservesQuasicoherentCohomology B S hS (edsOpenHom B S hS hsq ≫ g))
    (hV : PreservesQuasicoherentCohomology B S hS (edsEtaleHom B S hS hsq ≫ g))
    (hP : PreservesQuasicoherentCohomology B S hS (edsInterHom B S hS hsq ≫ g)) :
    PreservesQuasicoherentCohomology B S hS g := by
  intro I hI hqc
  rw [← qcohDerived_Q_obj_iff]
  refine qcohDerived_Q_obj_pushforward_of_forall_rightDerived B S hS g I hI fun RF α _ ↦ ?_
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
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS g) RF α
  have key (Z : AlgebraicSpaces B S hS) (j : Z ⟶ W) :=
    qcohDerived_rightDerived_obj_restrictPush B S hS g RF α I hI hqc j
  exact (QcohDerived B S hS Y).ext_of_isTriangulatedClosed₁ _ (RF.map_distinguished _ hT)
    (qcohDerived_obj_biprod B S hS RF (key _ _ (isEtale_edsOpenHom B S hS hsq) hU)
      (key _ _ (isEtale_edsEtaleHom B S hS hsq) hV))
    (key _ _ (isEtale_edsInterHom B S hS hsq) hP)

end MayerVietoris

/-! ### An affine source over an affine base -/

/-- The direct image along an affine morphism preserves quasi-coherent cohomology of K-injective
complexes. -/
theorem preservesQuasicoherentCohomology_of_isAffineHom {W Y : AlgebraicSpaces B S hS}
    (g : W ⟶ Y) (hg : IsAffineHom B S hS g.hom) : PreservesQuasicoherentCohomology B S hS g := by
  intro I hI hqc
  rw [← qcohDerived_Q_obj_iff]
  refine qcohDerived_Q_obj_pushforward_of_forall_rightDerived B S hS g I hI fun RF α _ ↦ ?_
  exact isQuasicoherentOnSite_homology_rightDerived_modulePushforward_of_isAffineHom B S hS g RF α
    hg _ ((qcohDerived_Q_obj_iff B S hS I).2 hqc)

/-! ### The induction over a quasi-compact quasi-separated source -/

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- If `X₀` is quasi-compact and quasi-separated and `Y₀` is affine, the direct image along a
morphism `X₀ ⟶ Y₀` preserves quasi-coherent cohomology of K-injective complexes. -/
theorem preservesQuasicoherentCohomology_of_isAffineSpace
    {X₀ Y₀ : AlgebraicSpaces B S hS} (f₀ : X₀ ⟶ Y₀) (hY₀ : IsAffineSpace B S hS Y₀.1)
    (hqc : IsQuasiCompactSpace B S hS X₀.1) (hqs : IsAbsolutelyQuasiSeparated B S hS X₀.1) :
    PreservesQuasicoherentCohomology B S hS f₀ := by
  have key := qcqs_induction_on_self B S hS X₀ hqc hqs
    (fun Z z ↦ ∀ hZ' : IsAlgebraicSpace B S hS Z, PreservesQuasicoherentCohomology B S hS
      ((ObjectProperty.homMk z : (⟨Z, hZ'⟩ : AlgebraicSpaces B S hS) ⟶ X₀) ≫ f₀))
    (fun V hV hV' ↦ preservesQuasicoherentCohomology_of_isAffineHom B S hS _
      (isAffineHom_of_isAffineSpace B S hS _ hV hY₀))
    (fun W V U f hf hsq _ _ _ _ hPU hPV hPP hW' ↦ by
      refine preservesQuasicoherentCohomology_of_isElementaryDistinguishedSquare B S hS hsq _
        ?_ ?_ ?_
      · have e : edsOpenHom B S hS hsq ≫ (ObjectProperty.homMk W.1.hom.hom ≫ f₀) =
            ObjectProperty.homMk (U.ι ≫ W.1.hom.hom) ≫ f₀ :=
          ObjectProperty.hom_ext _ rfl
        rw [e]
        exact hPU _
      · have e : edsEtaleHom B S hS hsq ≫ (ObjectProperty.homMk W.1.hom.hom ≫ f₀) =
            ObjectProperty.homMk V.1.hom.hom ≫ f₀ :=
          ObjectProperty.hom_ext _ (by
            simp only [ObjectProperty.FullSubcategory.comp_hom, ← hf]; rfl)
        rw [e]
        exact hPV _
      · have e : edsInterHom B S hS hsq ≫ (ObjectProperty.homMk W.1.hom.hom ≫ f₀) =
            ObjectProperty.homMk (pullback.fst U.ι f ≫ U.ι ≫ W.1.hom.hom) ≫ f₀ :=
          ObjectProperty.hom_ext _ rfl
        rw [e]
        exact hPP _)
  have e : (ObjectProperty.homMk (𝟙 X₀.1) : X₀ ⟶ X₀) ≫ f₀ = f₀ :=
    ObjectProperty.hom_ext _ (by simp)
  exact e ▸ key X₀.2

/-! ### An arbitrary base -/

/-- For additive functors `F` and `G`, the cohomology of `G(F(I))` computed in the homotopy category
is that of the complex. -/
private def homologyMapHomotopyCategoryCompIso {A C D : Type*} [Category* A] [Abelian A]
    [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : A ⥤ C) (G : C ⥤ D) [F.Additive] [G.Additive]
    (I : CochainComplex A ℤ) (q : ℤ) :
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) q).obj
        ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ G.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).homology q :=
  (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) q).mapIso
      ((G.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I) ≪≫
        (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app _) ≪≫
    (HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) q).app _

/-- The direct image along a quasi-compact and quasi-separated morphism preserves quasi-coherent
cohomology of K-injective complexes. -/
theorem preservesQuasicoherentCohomology {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    PreservesQuasicoherentCohomology B S hS f := by
  intro I hI hqc q
  refine isQuasicoherentOnSite_of_forall_affine_chart B S hS _ fun A hA ↦ ?_
  let j := chartToSpace B S hS Y A
  have hj : IsEtale B S hS j.hom := isEtale_chartToSpace B S hS Y A
  have sq := isPullback_chartBaseChangeInclusion B S hS f A
  let i := chartBaseChangeInclusion B S hS f A
  have hi : IsEtale B S hS i.hom := isEtale_chartBaseChangeInclusion B S hS f A
  let f' := chartBaseChangeProjection B S hS f A
  let J := ((etaleModulePullback.{u, u} B S hS i hi).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  have hJ : CochainComplex.IsKInjective J :=
    isKInjective_etaleModulePullback_of_isEtale B S hS i hi I hI
  have hJqc := isQuasicoherentOnSite_homology_etaleModulePullback B S hS i hi I hqc
  have h' := preservesQuasicoherentCohomology_of_isAffineSpace B S hS f'
    (isAffineSpace_chartSpace B S hS Y A hA)
    (isQuasiCompactSpace_chartBaseChange B S hS f A hA hfqc)
    (isAbsolutelyQuasiSeparated_chartBaseChangeSpace B S hS f A hA hfqs) J hJ hJqc q
  let e := (HomotopyCategory.homologyFunctor _ (ComplexShape.up ℤ) q).mapIso
    ((etaleModulePushforwardRestrictHomotopyIso B S hS sq hj).app
      ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)).obj I))
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((homologyMapHomotopyCategoryCompIso (etaleModulePullback.{u, u} B S hS i hi)
        (modulePushforward B S hS f') I q).symm ≪≫ e.symm ≪≫
          homologyMapHomotopyCategoryCompIso (modulePushforward B S hS f)
            (etaleModulePullback.{u, u} B S hS j hj) I q) ≪≫
      (((((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).sc
        q).mapHomologyIso (etaleModulePullback.{u, u} B S hS j hj))) h'

/-! ### The derived direct image -/

section Derived

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated.  A functor `D(𝒪_X) ⥤ D(𝒪_Y)` that is
computed by `f_*` on K-injective complexes takes `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`. -/
theorem qcohDerived_obj_of_isKInjective_iso (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (G : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2)
    (hG : G = modulePushforward B S hS f) [G.PreservesZeroMorphisms]
    (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (hcomp : ∀ I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ, I.IsKInjective →
      Nonempty (RF.obj (DerivedCategory.Q.obj I) ≅
        DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    QcohDerived B S hS Y (RF.obj E) := by
  subst hG
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso_modules B S hS E
  obtain ⟨e'⟩ := hcomp I hI
  refine (QcohDerived B S hS Y).prop_of_iso (RF.mapIso e ≪≫ e').symm ?_
  rw [qcohDerived_Q_obj_iff]
  refine preservesQuasicoherentCohomology B S hS f hfqc hfqs I hI ?_
  rw [← qcohDerived_Q_obj_iff]
  exact (QcohDerived B S hS X).prop_of_iso e hE

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated.  Every right derived functor of the direct
image of modules along `f` takes `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`. -/
theorem qcohDerived_rightDerived_obj (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    QcohDerived B S hS Y (RF.obj E) :=
  qcohDerived_obj_of_isKInjective_iso B S hS f hfqc hfqs _ rfl RF
    (fun I hI ↦ nonempty_rightDerived_obj_iso_of_isKInjective B S hS f RF α I hI) E hE

end Derived

end AlgebraicGeometry.Space
