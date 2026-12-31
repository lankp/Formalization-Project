/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict

/-!
# Pullback of global sections along a composite, and in the first tensor power

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackSectionHom_comp`: the pullback of a global
  section along `f ≫ g` is its pullback along `g`, pulled back along `f`.
* `DCAG.AlgebraicGeometry.ProjTripleFunctorLaws.unitorPow_hom_app_pullSection_one`: the pullback of
  global sections of `L ^⊗ 1` agrees with that of global sections of `L`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.Ample (IsInvertibleModule)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (unitorPow)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackNatTensorPowIso_inv_succ)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  top_le_preimage_top)
open DCAG.AlgebraicGeometry.ProjChartSectionPullback (pullbackNatTensorPowIso_inv_zero)
open DCAG.TensorSheafSpellingIso (pullbackCompIso)

universe u

namespace DCAG.AlgebraicGeometry.ProjTripleFunctorLaws

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] tensorPow

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

/-- The pullback of a global section along `f ≫ g` is its pullback along `g`, pulled back along `f`.
-/
theorem pullbackSectionHom_comp (M : W''.Modules) (x : Γ(M, ⊤)) :
    pullbackSectionHom f ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (top_le_preimage_top f)
        (pullbackSectionHom g M ⊤ ⊤ (top_le_preimage_top g) x)
      = (((pullbackCompIso f g).app M).inv).app ⊤
          (pullbackSectionHom (f ≫ g) M ⊤ ⊤ (top_le_preimage_top (f ≫ g)) x) :=
  (congrArg
      (fun z ↦ pullbackSectionHom f ((Scheme.Modules.pullback g).obj M) ⊤ ⊤
        (top_le_preimage_top f) z)
      (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq g M
        (top_le_preimage_top g) x)).trans
    ((DCAG.PullbackUnitSection.pullbackSectionHom_top_eq f
          ((Scheme.Modules.pullback g).obj M) (top_le_preimage_top f) _).trans
      ((DCAG.PullbackTensorCoherence.pullbackCompIso_app_inv_pullbackUnit
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) M (op ⊤) x).symm.trans
        (congrArg (fun z ↦ (((pullbackCompIso f g).app M).inv).app ⊤ z)
          (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq (f ≫ g) M
            (top_le_preimage_top (f ≫ g)) x).symm)))

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y) (L : Y.Modules) [IsInvertibleModule Y L]

/-- The comparison `j^*(L ^⊗ 1) ⟶ (j^*L) ^⊗ 1` of [Stacks, Tag 01CD] is compatible with the two left
unitors. -/
theorem pullbackNatTensorPowIso_inv_one_comp_unitorPow :
    (pullbackNatTensorPowIso j L 1).inv ≫
        (unitorPow ((Scheme.Modules.pullback j).obj L)).hom
      = (Scheme.Modules.pullback j).map (unitorPow L).hom := by
  rw [pullbackNatTensorPowIso_inv_succ j L 0, pullbackNatTensorPowIso_inv_zero j L]
  exact (Category.assoc _ _ _).trans
    (DCAG.TensorSheafSpellingIso.pullbackCotensorator_leftUnitor Y j L).symm

/-- The left-unitor image of the pullback of a global section `y` of `L ^⊗ 1` is the pullback of
the left-unitor image of `y`. -/
theorem unitorPow_hom_app_pullSection_one (y : Γ(tensorPow L 1, ⊤)) :
    (unitorPow ((Scheme.Modules.pullback j).obj L)).hom.app ⊤ (pullSection j L 1 y)
      = pullbackSectionHom j L ⊤ ⊤ (top_le_preimage_top j) ((unitorPow L).hom.app ⊤ y) :=
  (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤
      (pullbackSectionHom j (tensorPow L 1) ⊤ ⊤ (top_le_preimage_top j) y))
    (pullbackNatTensorPowIso_inv_one_comp_unitorPow j L)).trans
    (DCAG.PullbackUnitSection.pullbackSectionHom_app j (unitorPow L).hom ⊤ ⊤
      (top_le_preimage_top j) y).symm

end DCAG.AlgebraicGeometry.ProjTripleFunctorLaws
