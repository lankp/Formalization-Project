/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GlueStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ExtensionByZeroConservative
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparisonStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisShortExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroCounit

/-!
# Stalks of restrictions and extensions by zero of modules

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over a scheme `S`, with the restriction
`(-)|_X` of modules and its left adjoint `f_!`, the extension by zero. The statements concern the
stalk at a geometric point `x̄` of `Y` and at its lifts to `X`.

## Main results

* `AlgebraicGeometry.Space.isIso_sheafFiber_etaleModulePullback_map_iff`: the restriction of a
  morphism is an isomorphism on the stalk at a lift if and only if the morphism is one on the stalk
  at `x̄`
* `AlgebraicGeometry.Space.isIso_sheafFiber_of_isIso_sheafFiber_etaleModuleShriek_map`: if `x̄` has
  one lift, a morphism is an isomorphism on the stalk at the lift if its extension by zero is one on
  the stalk at `x̄`
* `AlgebraicGeometry.Space.isIso_sheafFiber_etaleModuleUnit_of_unique`,
  `AlgebraicGeometry.Space.isIso_sheafFiber_etaleModuleCounit_of_unique`: if `x̄` has one lift, the
  unit and the counit are isomorphisms on stalks
* `AlgebraicGeometry.Space.isZero_sheafFiber_etaleModuleShriek_of_isEmpty`: if `x̄` has no lift, the
  stalk of `f_!M` at `x̄` is zero

## References

* [Stacks Project, Tag 08GT](https://stacks.math.columbia.edu/tag/08GT)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of sheaves of modules that is an isomorphism on the module stalk at a geometric point
is one on the stalk of the underlying abelian sheaves. -/
theorem isIso_sheafFiber_of_isIso_edsModuleStalk {Z : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS Z.1 Z.2} (g : M ⟶ N) (x : GeometricPoint B S hS Z.1)
    (h : IsIso ((edsModuleStalk B S hS x).map g)) :
    IsIso ((etaleSitePoint B S hS Z.1 x Z.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Z)).map g)) := by
  have h' :=
    Functor.map_isIso (forget₂ (ModuleCat.{u} (((etaleSitePoint B S hS Z.1 x Z.2).presheafFiber
        (A := RingCat.{u})).obj (structureRingSheaf B S hS Z).obj)) AddCommGrpCat.{u})
      ((edsModuleStalk B S hS x).map g)
  exact (NatIso.isIso_map_iff (DCAG.sheafModuleFiberCompForget₂
    (etaleSitePoint B S hS Z.1 x Z.2) (structureRingSheaf B S hS Z)) g).1 h'

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- The abelian sheaf underlying the restriction of a sheaf of modules along an étale morphism is
the restriction of the underlying abelian sheaf. -/
def etaleModulePullbackToSheafIso :
    etaleModulePullback.{u, u} B S hS f hf ⋙ SheafOfModules.toSheaf (structureRingSheaf B S hS X) ≅
      SheafOfModules.toSheaf (structureRingSheaf B S hS Y) ⋙ abelianEtaleRestriction B S hS f hf :=
  Iso.refl _

/-- Let `t` be a lift of a geometric point `x̄` of `Y` along an étale morphism `f : X ⟶ Y`. The
restriction to `X` of a morphism of `𝒪_Y`-modules is an isomorphism on the stalk at `t` if and only
if the morphism is one on the stalk at `x̄` ([Stacks, Tag 08GT]). -/
theorem isIso_sheafFiber_etaleModulePullback_map_iff {x : GeometricPoint B S hS Y.1}
    (t : GeometricPointLift B S hS f.hom x) {M N : Modules.{u, u} B S hS Y.1 Y.2}
    (g : M ⟶ N) :
    IsIso ((liftSitePoint B S hS f t).sheafFiber.map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map
          ((etaleModulePullback.{u, u} B S hS f hf).map g))) ↔
      IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map g)) :=
  NatIso.isIso_map_iff (Functor.isoWhiskerRight (etaleModulePullbackToSheafIso B S hS f hf) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft
      (SheafOfModules.toSheaf (structureRingSheaf B S hS Y))
      (restrictionSheafFiberIso B S hS f hf t)) g

/-- Let `t` be the only lift of a geometric point `x̄` of `Y` along an étale morphism `f : X ⟶ Y`. A
morphism of `𝒪_X`-modules is an isomorphism on the stalk at `t` if its extension by zero is one on
the stalk at `x̄` ([Stacks, Tag 08GU]). -/
theorem isIso_sheafFiber_of_isIso_sheafFiber_etaleModuleShriek_map
    (x : GeometricPoint B S hS Y.1) [Unique (GeometricPointLift B S hS f.hom x)]
    (t : GeometricPointLift B S hS f.hom x) {M N : Modules.{u, u} B S hS X.1 X.2}
    (α : M ⟶ N)
    (h : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriek B S hS f hf).map α)))) :
    IsIso ((liftSitePoint B S hS f t).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α)) := by
  have h₁ : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZero B S hS f hf).map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α))) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight (etaleModuleShriekForgetIso B S hS f hf)
      ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber (A := AddCommGrpCat.{u}))) α).2 h
  have h₂ : IsIso ((EtaleShriekStalk.stalkFamily B S hS f x ⋙
      Sigma.functor (GeometricPointLift B S hS f.hom x)).map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α)) :=
    (NatIso.isIso_map_iff (EtaleShriekStalk.extensionStalkIso B S hS f hf x)
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α)).1 h₁
  have hι := EtaleShriekStalk.liftedStalkι_map_assoc B S hS f x
    ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α) t (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at hι
  have hιM : IsIso (EtaleShriekStalk.liftedStalkι B S hS f x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M) t) :=
    EtaleShriekStalk.isIso_sigma_ι_of_unique _ t
  have hιN : IsIso (EtaleShriekStalk.liftedStalkι B S hS f x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj N) t) :=
    EtaleShriekStalk.isIso_sigma_ι_of_unique _ t
  have hc : IsIso ((liftSitePoint B S hS f t).sheafFiber.map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α) ≫
      EtaleShriekStalk.liftedStalkι B S hS f x
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj N) t) := by
    rw [← hι]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (EtaleShriekStalk.liftedStalkι B S hS f x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj N) t)

/-- Let `t` be the only lift of a geometric point of `Y` along an étale morphism `f : X ⟶ Y`. The
unit `M ⟶ (f_!M)|_X` is an isomorphism on the stalk at `t`. -/
theorem isIso_sheafFiber_etaleModuleUnit_of_unique
    (x : GeometricPoint B S hS Y.1) [Unique (GeometricPointLift B S hS f.hom x)]
    (t : GeometricPointLift B S hS f.hom x) (M : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((liftSitePoint B S hS f t).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).unit.app M))) := by
  refine isIso_sheafFiber_of_isIso_sheafFiber_etaleModuleShriek_map B S hS f hf x t _ ?_
  have hε : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app
          ((etaleModuleLowerShriek B S hS f hf).obj M)))) :=
    isIso_sheafFiber_toSheaf_etaleModuleCounit B S hS f hf x _
      (EtaleShriekStalk.isIso_sheafFiber_counit_of_unique B S hS f hf x _)
  let Φ : Modules.{u, u} B S hS Y.1 Y.2 ⥤ AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf (structureRingSheaf B S hS Y) ⋙
    (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber (A := AddCommGrpCat.{u})
  have hε' : IsIso (Φ.map ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app
    ((etaleModuleLowerShriek B S hS f hf).obj M))) := hε
  have := IsIso.id (Φ.obj ((etaleModuleLowerShriek B S hS f hf).obj M))
  exact IsIso.of_isIso_fac_right ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map
    ((etaleModuleLowerShriekAdjunction B S hS f hf).left_triangle_components M)).trans
      (Φ.map_id _)))

/-- Let `x̄` be a geometric point of `Y` with one lift along an étale morphism `f : X ⟶ Y`. The
counit `f_!(N|_X) ⟶ N` is an isomorphism on the stalk at `x̄`. -/
theorem isIso_sheafFiber_etaleModuleCounit_of_unique
    (x : GeometricPoint B S hS Y.1) [Unique (GeometricPointLift B S hS f.hom x)]
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app N))) :=
  isIso_sheafFiber_toSheaf_etaleModuleCounit B S hS f hf x N
    (EtaleShriekStalk.isIso_sheafFiber_counit_of_unique B S hS f hf x _)

/-- Let `x̄` be a geometric point of `Y` with no lift along an étale morphism `f : X ⟶ Y`. The stalk
of `f_!M` at `x̄` is zero. -/
theorem isZero_sheafFiber_etaleModuleShriek_of_isEmpty
    (x : GeometricPoint B S hS Y.1) [IsEmpty (GeometricPointLift B S hS f.hom x)]
    (M : Modules.{u, u} B S hS X.1 X.2) :
    IsZero ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.obj
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
        ((etaleModuleLowerShriek B S hS f hf).obj M))) :=
  isZero_sheafFiber_toSheaf_etaleModuleShriek B S hS f hf x M
    (EtaleShriekStalk.isZero_stalkExtensionByZero_of_isEmpty B S hS f hf x _)

end AlgebraicGeometry.Space

end
