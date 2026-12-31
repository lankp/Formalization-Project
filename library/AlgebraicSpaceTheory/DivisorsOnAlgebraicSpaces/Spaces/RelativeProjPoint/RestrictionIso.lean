/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/RestrictionIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Restriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeProjPoint.ZariskiReadingAdjunction

/-!
# The comparison of the algebras at scheme points is an isomorphism

Let `𝒜` be a quasi-coherent graded algebra on an algebraic space `X`, `f : T ⟶ X` a point and
`τ : T' ⟶ T` a morphism of schemes.  Then `τ^*(f^*𝒜) ⟶ (f ∘ τ)^*𝒜` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.zariskiDirectImageNatTrans`: direct images commute with the restriction
  to the Zariski opens.

## Main results

* `AlgebraicGeometry.Space.isIso_pointComparison_app`: the comparison is an isomorphism.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom)

/-- The direct image of modules along `τ` commutes with the restriction to the Zariski opens. -/
def zariskiDirectImageNatTrans {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) :
    (testToposHom τ).pushforwardModules ⋙
        SheafOfModules.pushforward (selfOpensStructureMap B S hS T) ⟶
      SheafOfModules.pushforward (selfOpensStructureMap B S hS T') ⋙
        DCAG.RingedSpace.pushforwardFunctor
            (ringedSpaceHom ((BigFppfOver.toScheme B S hS).map τ)) where
  app M := zariskiDirectImageModuleHom τ M
  naturality _ _ g := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun O ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      directImageSelfOpensSection_map τ O.unop ((Sheaf.moduleSheafFunctor (testRing T')).map g) x))

/-- The transformation `zariskiDirectImageNatTrans` is an isomorphism. -/
instance isIso_zariskiDirectImageNatTrans {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) :
    IsIso (zariskiDirectImageNatTrans τ) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M ↦ isIso_zariskiDirectImageModuleHom τ M

/-- The pieces of the pullback of a quasi-coherent graded algebra are quasi-coherent. -/
theorem isQuasicoherentOnSite_etalePointAlgebra_piece
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    (hA : ∀ n, (A.piece n).IsQuasicoherentOnSite) {T : BigFppfOver B S hS}
    (f : yoneda.obj T ⟶ X.1) (n : ℤ) :
    ((etalePointAlgebra A T f).piece n).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS (pointHom f) _ (hA n)

/-- The transpose of the restriction map along `τ^* ⊣ τ_*` is an isomorphism in each degree. -/
theorem isIso_pointRestriction_transpose
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    (hA : ∀ n, (A.piece n).IsQuasicoherentOnSite)
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (hf : yoneda.map τ ≫ f = f') (n : ℤ) :
    IsIso (((DCAG.RingedSpace.pullbackAdjunction
      (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.ringedSpaceHom
        ((BigFppfOver.toScheme B S hS).map τ))).homEquiv _ _).symm
      ((SheafOfModules.pushforward (selfOpensStructureMap B S hS T)).map
          (gradedPullRestrictionApp (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
            (pointHom_comp τ hf) A n) ≫
        (zariskiDirectImageNatTrans τ).app ((etalePointAlgebra A T' f').piece n))) := by
  have hN := isQuasicoherentOnSite_etalePointAlgebra_piece A hA f n
  have hZ := isQuasicoherent_zariskiReading_piece T _ hN
  have hc := isIso_zariskiReadingAdjunction_counit_app T _ hN
  have hu := isIso_zariskiReadingAdjunction_unit_app T'
    ((DCAG.RingedSpace.pullbackFunctor
      (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.ringedSpaceHom
        ((BigFppfOver.toScheme B S hS).map τ))).obj
      ((SheafOfModules.pushforward (selfOpensStructureMap B S hS T)).obj
        ((etalePointAlgebra A T f).piece n)))
    (DCAG.Modules.isQuasicoherent_pullback ((BigFppfOver.toScheme B S hS).map τ) _ hZ)
  have hθ := isIso_homEquiv_symm_gradedPullRestrictionApp
    (representedSpaceMap B S hS τ) (pointHom f) (pointHom f') (pointHom_comp τ hf) A n
  exact @CategoryTheory.Adjunction.isIso_homEquiv_symm_map_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (etaleModuleAdjunction (representedSpaceMap B S hS τ))
    (DCAG.RingedSpace.pullbackAdjunction
      (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.ringedSpaceHom
        ((BigFppfOver.toScheme B S hS).map τ)))
    (zariskiReadingAdjunction T) (zariskiReadingAdjunction T')
    (zariskiDirectImageNatTrans τ) (isIso_zariskiDirectImageNatTrans τ) _ _
    (gradedPullRestrictionApp (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
        (pointHom_comp τ hf) A n) hc hu hθ

/-- The comparison `τ^*(f^*𝒜) ⟶ f'^*𝒜` is an isomorphism in each degree. -/
theorem isIso_pointComparison_app
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS X))
    (hA : ∀ n, (A.piece n).IsQuasicoherentOnSite)
    {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X.1)
    (f' : yoneda.obj T' ⟶ X.1) (hf : yoneda.map τ ≫ f = f') (n : ℤ) :
    IsIso ((pointComparison A τ f f' hf).app n) := by
  have h6 : (pointComparison A τ f f' hf).app n = ((DCAG.RingedSpace.pullbackAdjunction
            (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.ringedSpaceHom
              ((BigFppfOver.toScheme B S hS).map τ))).homEquiv _ _).symm
        ((SheafOfModules.pushforward (selfOpensStructureMap B S hS T)).map
          (gradedPullRestrictionApp (representedSpaceMap B S hS τ) (pointHom f) (pointHom f')
            (pointHom_comp τ hf) A n) ≫
        (zariskiDirectImageNatTrans τ).app ((etalePointAlgebra A T' f').piece n)) := rfl
  exact (congrArg IsIso h6).mpr (isIso_pointRestriction_transpose A hA τ f f' hf n)

end AlgebraicGeometry.Space
