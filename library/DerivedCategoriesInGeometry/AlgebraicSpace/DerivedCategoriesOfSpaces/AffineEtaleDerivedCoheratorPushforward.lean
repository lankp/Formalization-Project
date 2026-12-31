/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffineEtaleDerivedCoheratorPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineDerivedCoheratorEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms

/-!
# The derived coherator of a derived direct image from an affine étale chart

Let `j : V ⟶ X` be an étale morphism with `V` affine whose direct image preserves quasi-coherence.
Let `Rj_*` be computed by `j_*` on K-injective complexes `I` of quasi-coherent modules. Then
`RQ_X(Rj_* I)` is `j_* I`, since `RQ_X ∘ Rj_*` is the right derived functor of the direct image
composed with the coherator of `V`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentEtalePullback`,
  `AlgebraicGeometry.Space.quasicoherentEtalePullbackAdjunction`: the restriction of quasi-coherent
  modules along `j` and its adjunction with the direct image.

## Main results

* `AlgebraicGeometry.Space.isIso_spaceDerivedCoheratorUnit_app_quasicoherentPushforward`: the
  coherator computes `RQ_X` at `j_* I`.
* `AlgebraicGeometry.Space.derivedQuasicoherentProperty_and_isIso_counit_derivedPushforward`: for
  `F` in `D_QCoh(𝒪_V)`, the complex `Rj_* F` is in `D_QCoh(𝒪_X)` and the counit of `RQ_X` is an
  isomorphism at it.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 08GZ](https://stacks.math.columbia.edu/tag/08GZ)
* [Stacks Project, Tag 08H0](https://stacks.math.columbia.edu/tag/08H0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory
  DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X V : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsEtale B S hS j.hom)

/-- The restriction of quasi-coherent modules along an étale morphism `j : V ⟶ X`. -/
def quasicoherentEtalePullback :
    QuasicoherentSheaves.{u, u} B S hS X.1 X.2 ⥤ QuasicoherentSheaves.{u, u} B S hS V.1 V.2 :=
  ObjectProperty.lift _ (quasicoherentSheavesι B S hS X ⋙ etaleModulePullback.{u, u} B S hS j hj)
    fun M => isQuasicoherentOnSite_etaleModulePullback B S hS j hj M.obj M.property

/-- The restriction `j^*` of quasi-coherent modules is left adjoint to the direct image `j_*`. -/
def quasicoherentEtalePullbackAdjunction (hpush : PushforwardPreservesQuasicoherence B S hS j) :
    quasicoherentEtalePullback B S hS j hj ⊣ quasicoherentPushforward B S hS j hpush :=
  (etaleModulePullbackAdjunction B S hS j hj).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm

/-- The right derived functor `(Rj, βj)` of the direct image is computed by `j_*` on K-injective
complexes of quasi-coherent modules on `V`. -/
def DerivedPushforwardComputedOnKInjectives
    (Rj : DerivedCategory (Modules.{u, u} B S hS V.1 V.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (βj : (modulePushforward B S hS j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj) : Prop :=
  ∀ I : CochainComplex (QuasicoherentSheaves.{u, u} B S hS V.1 V.2) ℤ, I.IsKInjective →
    IsIso (βj.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS V.1 V.2)
      (ComplexShape.up ℤ)).obj (((quasicoherentSheavesι B S hS V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)))

variable (hV : IsAffineSpace B S hS V.1) (hpush : PushforwardPreservesQuasicoherence B S hS j)
  (Rj : DerivedCategory (Modules.{u, u} B S hS V.1 V.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
  (βj : (modulePushforward B S hS j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
  [Rj.IsRightDerivedFunctor βj
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS V.1 V.2) (ComplexShape.up ℤ))]
  (H : DerivedPushforwardComputedOnKInjectives B S hS j Rj βj)

include hj hV H in
/-- Let `I` be a K-injective complex of quasi-coherent modules on `V`. The derived coherator of `X`
is computed by the coherator at `j_* I`. -/
theorem isIso_spaceDerivedCoheratorUnit_app_quasicoherentPushforward
    (I : CochainComplex (QuasicoherentSheaves.{u, u} B S hS V.1 V.2) ℤ) [I.IsKInjective] :
    IsIso ((spaceDerivedCoheratorUnit B S hS X).app
      ((quasicoherentSheavesι B S hS X).mapHomotopyCategory (ComplexShape.up ℤ) |>.obj
        ((quasicoherentPushforward B S hS j hpush).mapHomotopyCategory (ComplexShape.up ℤ) |>.obj
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)))) :=
  DCAG.DerivedCoherator.isIso_comparison_pushforward_of_kInjective.{u, u}
    (quasicoherentSheavesι B S hS X) (quasicoherentSheavesι B S hS V)
    (spaceCoheratorAdjunction B S hS X) (spaceCoheratorAdjunction B S hS V)
    (spaceDerivedCoherator B S hS X) (spaceDerivedCoheratorUnit B S hS X)
    (spaceDerivedCoherator B S hS V) (spaceDerivedCoheratorUnit B S hS V)
    (etaleModulePullbackAdjunction B S hS j hj)
    (quasicoherentEtalePullbackAdjunction B S hS j hj hpush)
    (ObjectProperty.liftCompιIso _ _ _).symm (quasicoherentPushforwardCompιIso B S hS j hpush)
    Rj βj (isIso_spaceDerivedCoheratorUnit_app_of_isAffineSpace B S hS V hV) H I

/-- Let `V` be affine. A complex in `D_QCoh(𝒪_V)` is the image of a K-injective complex of
quasi-coherent modules. -/
theorem exists_isKInjective_mapDerivedCategory_iso_of_isAffineSpace {V : AlgebraicSpaces B S hS}
    (hV : IsAffineSpace B S hS V.1) (F : DerivedCategory (Modules.{u, u} B S hS V.1 V.2))
    (hF : derivedQuasicoherentProperty B S hS V F) :
    ∃ I : CochainComplex (QuasicoherentSheaves.{u, u} B S hS V.1 V.2) ℤ, I.IsKInjective ∧
      Nonempty ((quasicoherentSheavesι B S hS V).mapDerivedCategory.obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≅
          F) := by
  have hcV := isIso_spaceDerivedInclusionAdjunction_counit_app_of_isAffineSpace B S hS V hV F hF
  obtain ⟨I, s, hI, hs⟩ := DCAG.Cohomology.Localization.enoughKInjectives
    (C := QuasicoherentSheaves.{u, u} B S hS V.1 V.2)
    (DerivedCategory.Q.objPreimage ((spaceDerivedCoherator B S hS V).obj F))
  have : IsIso (DerivedCategory.Q.map s) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) s hs
  let eI : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) ≅
      (spaceDerivedCoherator B S hS V).obj F :=
    (DerivedCategory.quotientCompQhIso _).app I ≪≫ (asIso (DerivedCategory.Q.map s)).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso _
  exact ⟨I, hI, ⟨(quasicoherentSheavesι B S hS V).mapDerivedCategory.mapIso eI ≪≫
      asIso ((spaceDerivedInclusionAdjunction B S hS V).counit.app F)⟩⟩

omit [Rj.IsRightDerivedFunctor βj
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS V.1 V.2) (ComplexShape.up ℤ))] in
/-- Let `I` be a K-injective complex of quasi-coherent modules on `V`. The complex `Rj_* I` is the
complex `j_* I` of quasi-coherent modules on `X`. -/
def derivedPushforwardMapDerivedCategoryIso
    (H : DerivedPushforwardComputedOnKInjectives B S hS j Rj βj)
    (I : CochainComplex (QuasicoherentSheaves.{u, u} B S hS V.1 V.2) ℤ) (hI : I.IsKInjective) :
    Rj.obj ((quasicoherentSheavesι B S hS V).mapDerivedCategory.obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) ≅
      (quasicoherentSheavesι B S hS X).mapDerivedCategory.obj
        (DerivedCategory.Qh.obj ((quasicoherentPushforward B S hS j hpush).mapHomotopyCategory
          (ComplexShape.up ℤ) |>.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
  let Z := (HomotopyCategory.quotient (QuasicoherentSheaves.{u, u} B S hS V.1 V.2)
    (ComplexShape.up ℤ)).obj I
  have : IsIso (βj.app ((quasicoherentSheavesι B S hS V).mapHomotopyCategory
      (ComplexShape.up ℤ) |>.obj Z)) := H I hI
  Rj.mapIso ((quasicoherentSheavesι B S hS V).mapDerivedCategoryFactorsh.app Z) ≪≫
    (asIso (βj.app ((quasicoherentSheavesι B S hS V).mapHomotopyCategory
      (ComplexShape.up ℤ) |>.obj Z))).symm ≪≫
    DerivedCategory.Qh.mapIso ((Functor.mapHomotopyCategoryCompIso
        (Iso.refl (quasicoherentSheavesι B S hS V ⋙ modulePushforward B S hS j))
        (ComplexShape.up ℤ)).app Z ≪≫
      (Functor.mapHomotopyCategoryCompIso (quasicoherentPushforwardCompιIso B S hS j hpush)
        (ComplexShape.up ℤ)).symm.app Z) ≪≫
    ((quasicoherentSheavesι B S hS X).mapDerivedCategoryFactorsh.app
      ((quasicoherentPushforward B S hS j hpush).mapHomotopyCategory
        (ComplexShape.up ℤ) |>.obj Z)).symm

include hj hV hpush H in
/-- For `F` in `D_QCoh(𝒪_V)`, the complex `Rj_* F` is in `D_QCoh(𝒪_X)`, and the counit of `D(ι) ⊣
RQ_X` is an isomorphism at it. -/
theorem derivedQuasicoherentProperty_and_isIso_counit_derivedPushforward
    (F : DerivedCategory (Modules.{u, u} B S hS V.1 V.2))
    (hF : derivedQuasicoherentProperty B S hS V F) :
    derivedQuasicoherentProperty B S hS X (Rj.obj F) ∧
      IsIso ((spaceDerivedInclusionAdjunction B S hS X).counit.app (Rj.obj F)) := by
  obtain ⟨I, hI, ⟨eF⟩⟩ :=
    exists_isKInjective_mapDerivedCategory_iso_of_isAffineSpace B S hS hV F hF
  let eR := Rj.mapIso eF.symm ≪≫
    derivedPushforwardMapDerivedCategoryIso B S hS j hpush Rj βj H I hI
  refine ⟨derivedCategoryB_quasicoherent_of_iso B S hS X eR.symm
    (derivedCategoryB_mapDerivedCategory_obj B S hS X.1 X.2 _), ?_⟩
  -- the unit, hence the counit, of the derived coherator adjunction is invertible there
  have hunit := (DCAG.DerivedCoherator.isIso_inclusionDerivedAdjunction_unit_app_iff
    (quasicoherentSheavesι B S hS X) (spaceCoheratorAdjunction B S hS X)
    (spaceDerivedCoherator B S hS X) (spaceDerivedCoheratorUnit B S hS X) _).2
    (isIso_spaceDerivedCoheratorUnit_app_quasicoherentPushforward B S hS j hj hV hpush Rj βj H I)
  have := CategoryTheory.Adjunction.isIso_counit_app_obj_of_isIso_unit_app
    (spaceDerivedInclusionAdjunction B S hS X) _ hunit
  exact (NatTrans.isIso_app_iff_of_iso _ eR).2 this

end AlgebraicGeometry.Space

end
