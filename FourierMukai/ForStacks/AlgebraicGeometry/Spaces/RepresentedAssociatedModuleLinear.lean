/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver
public import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsSchemeComparisonMapTranspose

/-!
# The associated-module functor of a scheme over a ring is linear

Let `T` be a scheme of the big fppf site over a scheme `P` over `Spec k`, for a commutative ring
`k`, and `h_T` the algebraic space it represents. The associated-module functor
`ε^* : Mod(𝒪_T) ⥤ Mod(𝒪_{h_T})`, from the Zariski site of `T` to the small étale site of `h_T`, is
`k`-linear.

## Main results

* `AlgebraicGeometry.Space.scalarsOver_opensToSmallEtale`: the function of a scalar on the étale
  chart of an open subset of `T`.
* `AlgebraicGeometry.Space.linear_representedAssociatedModule`: `ε^*` is `k`-linear.
-/

public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) (q : T ⟶ P)

/-- On the étale chart of `h_T` given by an open `U ⊆ T`, the function that a scalar of `k` pulls
back to is its image in `Γ(T, U)`. -/
theorem scalarsOver_opensToSmallEtale (r : k)
    (U : ((BigFppfOver.toScheme B S hS).obj T).Opensᵒᵖ) :
    (scalarsOver k p (schemeSpaceMap q) r).1
        (op ((representedSmallEtaleEquivalence B S hS T).inverse.obj
          ((AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj U.unop))) =
      (Scheme.Opens.topIso U.unop).inv.hom (AlgebraicGeometry.baseRingToSections k
        (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p)) U r) := by
  let W : SmallEtale B S hS (yoneda.obj T) :=
    (representedSmallEtaleEquivalence B S hS T).inverse.obj
      ((AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj U.unop)
  let w : W.1.left ⟶ T := yoneda.preimage W.1.hom
  have hw : (BigFppfOver.toScheme B S hS).map w = U.unop.ι :=
    congrArg (BigFppfOver.toScheme B S hS).map (yoneda.preimage_map _)
  have hq : yoneda.preimage (W.1.hom ≫ (schemeSpaceMap q).hom) = w ≫ q :=
    yoneda.map_injective <| (yoneda.map_preimage _).trans <|
      (congrArg (· ≫ yoneda.map q) (yoneda.map_preimage W.1.hom)).symm.trans
        (yoneda.map_comp w q).symm
  have hU : ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (W.1.hom ≫ (schemeSpaceMap q).hom))).appTop =
        ((BigFppfOver.toScheme B S hS).map q).appTop ≫
          ((BigFppfOver.toScheme B S hS).obj T).presheaf.map U.unop.leTop.op ≫
            U.unop.topIso.inv :=
    (congrArg Scheme.Hom.appTop ((congrArg (BigFppfOver.toScheme B S hS).map hq).trans
      ((Functor.map_comp _ _ _).trans
        (congrArg (· ≫ (BigFppfOver.toScheme B S hS).map q) hw)))).trans
      ((Scheme.Hom.comp_appTop _ _).trans <| congrArg (_ ≫ ·) <|
        ((BigFppfOver.toScheme B S hS).obj T).presheaf.map_comp U.unop.leTop.op
          (eqToHom U.unop.ι_image_top).op)
  have hr := congrArg (fun φ ↦ ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom r)
    (Scheme.Hom.comp_appTop ((BigFppfOver.toScheme B S hS).map q) p)
  exact (scalarsOver_apply k p (schemeSpaceMap q) r W).trans <|
    (congrArg (fun φ : Γ((BigFppfOver.toScheme B S hS).obj P, ⊤) ⟶ Γ(U.unop, ⊤) ↦
      φ.hom (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom r)) hU).trans
      (congrArg (fun a ↦ (Scheme.Opens.topIso U.unop).inv.hom
        ((((BigFppfOver.toScheme B S hS).obj T).presheaf.map U.unop.leTop.op).hom a)) hr.symm)

/-- **The associated-module functor `ε^*` is `k`-linear**, for a scheme `T` over a scheme `P` over
`Spec k`: its right adjoint `ε_*` (AxiomMath's `representedAssociatedModuleAdjunction`) is
`k`-linear, as is seen on sections over the opens of `T`, and AxiomMath's
`AlgebraicGeometry.leftAdjoint_linear_of_rightAdjoint_linear` applies. -/
theorem linear_representedAssociatedModule :
    letI : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
      AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
    letI : Linear k (Modules.{u, u} B S hS (yoneda.obj T) (schemeSpace T).property) :=
      modulesLinearOver k p (schemeSpaceMap q)
    (representedAssociatedModule B S hS T (schemeSpace T).property).Linear k := by
  let _ : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
  let _ : Linear k (Modules.{u, u} B S hS (yoneda.obj T) (schemeSpace T).property) :=
    modulesLinearOver k p (schemeSpaceMap q)
  let G : Modules.{u, u} B S hS (yoneda.obj T) (schemeSpace T).property ⥤
      ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    (representedModuleSiteEquivalence B S hS T).inverse ⋙
      AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  have : G.Linear k := by
    rw [Functor.linear_iff]
    intro M r
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_))
    let W : (SmallEtale B S hS (yoneda.obj T))ᵒᵖ :=
      op ((representedSmallEtaleEquivalence B S hS T).inverse.obj
        ((AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj U.unop))
    exact congrArg (fun a : (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
      (yoneda.obj T) (schemeSpace T).property).O).obj.obj W ↦
        (a • (show M.val.obj W from x) : M.val.obj W)) (scalarsOver_opensToSmallEtale T k p q r U)
  exact leftAdjoint_linear_of_rightAdjoint_linear (G := G) k
    (representedAssociatedModuleAdjunction B S hS T)

end AlgebraicGeometry.Space
