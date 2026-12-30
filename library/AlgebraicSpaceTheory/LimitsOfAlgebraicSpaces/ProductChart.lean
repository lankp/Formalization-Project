/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProductFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProductLimitSituation
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Yoneda

/-!
# The product of two charts
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X₀ : AlgebraicSpaces B S hS)
  {T₀ : BigFppfOver B S hS} {U₀ : BigFppfOver B S hS}
  (a₀ : yoneda.obj U₀ ⟶ (productSpace X₀ T₀).1)

/-- The structure morphism `U₀ ⟶ T₀` of a scheme over the base change `h_{T₀} ⨯ X₀`. -/
noncomputable def productChartBase : U₀ ⟶ T₀ :=
  Yoneda.fullyFaithful.preimage (a₀ ≫ prod.fst)

/-- The image of `productChartBase X₀ a₀` under the Yoneda embedding is `a₀ ≫ prod.fst`. -/
theorem yoneda_map_productChartBase :
    yoneda.map (productChartBase X₀ a₀) = a₀ ≫ prod.fst :=
  Yoneda.fullyFaithful.map_preimage _

/-- The base change `U₀ ×_{T₀} V ⟶ h_V ⨯ X₀` of a morphism `U₀ ⟶ h_{T₀} ⨯ X₀` along the
morphism `h_V ⨯ X₀ ⟶ h_{T₀} ⨯ X₀` induced by `k : V ⟶ T₀`. -/
noncomputable def productChartMap {V : BigFppfOver B S hS} (k : V ⟶ T₀) :
    yoneda.obj (pullback (productChartBase X₀ a₀) k) ⟶ (productSpace X₀ V).1 :=
  prod.lift (yoneda.map (pullback.snd _ _)) (yoneda.map (pullback.fst _ _) ≫ a₀ ≫ prod.snd)

/-- The chart `productChartMap X₀ a₀ k` followed by the first projection is the image of the
second projection `U₀ ×_{T₀} V ⟶ V` under the Yoneda embedding. -/
theorem productChartMap_fst {V : BigFppfOver B S hS} (k : V ⟶ T₀) :
    productChartMap X₀ a₀ k ≫ prod.fst = yoneda.map (pullback.snd _ _) :=
  prod.lift_fst _ _

/-- The chart of `h_V ⨯ X₀` is the base change of the chart of `h_{T₀} ⨯ X₀`. -/
theorem isPullback_productChartMap {V : BigFppfOver B S hS} (k : V ⟶ T₀) :
    IsPullback (yoneda.map (pullback.fst (productChartBase X₀ a₀) k)) (productChartMap X₀ a₀ k)
      a₀ (productSpaceMap X₀ k).hom := by
  have hbig : IsPullback (yoneda.map (pullback.fst (productChartBase X₀ a₀) k))
      (productChartMap X₀ a₀ k ≫ prod.fst) (a₀ ≫ prod.fst) (yoneda.map k) := by
    rw [productChartMap_fst, ← yoneda_map_productChartBase]
    exact (IsPullback.of_hasPullback (productChartBase X₀ a₀) k).map yoneda
  refine IsPullback.of_bot hbig ?_ (isPullback_productSpaceMap X₀ k)
  apply prod.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (yoneda_map_productChartBase X₀ a₀).symm).trans
      ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map pullback.condition).trans
        ((yoneda.map_comp _ _).trans ((congrArg (· ≫ _) (productChartMap_fst X₀ a₀ k).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.map_fst _ _).symm).trans
            (Category.assoc _ _ _).symm)))))))
  · exact (Category.assoc _ _ _).trans ((prod.lift_snd _ _).symm.trans
      ((congrArg (_ ≫ ·) ((prod.map_snd _ _).trans (Category.comp_id _)).symm).trans
        (Category.assoc _ _ _).symm))

end AlgebraicGeometry.Space

end
