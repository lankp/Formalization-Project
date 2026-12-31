/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisComparisonStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisStalkDegeneracies
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareSndLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekStalkMap
public import Preliminaries.Categories.Spaces.Perfect.FactorComparisonCounit

/-!
# The stalk of `j_{P!}(F|_P) ⟶ j_{V!}(F|_V)` at a point of `U`

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces with intersection `P
= U ×_X V`, and write `j_!` for the extension by zero along an étale morphism `j`.  A geometric
point of `U` has the same lifts to `P` as to `V`, so the morphism from the extension by zero from
`P` to that from `V` is an isomorphism on the stalk there.

## Main definitions

* `edsEtaleComparisonFactor`: the morphism on `V` whose extension by zero is the comparison.

## Main results

* `isIso_edsModuleStalk_edsShriekEtaleComparison_of_mem`: the comparison is an isomorphism on the
  stalk.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03S5, 08GV
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- If `G` carries `g` to an isomorphism, then also its composite with an isomorphism. -/
private theorem isIso_map_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {X Y Z : C}
    (e : X ≅ Y) (g : Y ⟶ Z) (hg : IsIso (G.map g)) : IsIso (G.map (e.hom ≫ g)) := by
  rw [G.map_comp]
  infer_instance

/-- The morphism on `V` from the extension by zero of `F|_P` along `P ⟶ V` to `F|_V`, whose
extension by zero to `X` is the comparison. -/
abbrev edsEtaleComparisonFactor (F : Modules.{u, u} B S hS W.1 W.2) :
    (etaleModuleLowerShriek B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).obj
        ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj F) ⟶
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj F :=
  (etaleModuleLowerShriek B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).map
      ((edsFactorIsoEtale B S hS hsq).inv.app F) ≫
    (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).counit.app
      ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj F)

/-- At a lift to `V` of a geometric point of `U`, the counit of the extension by zero along `P ⟶ V`
is an isomorphism on the stalk. -/
theorem isIso_sheafFiber_edsSnd_counit_of_mem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))
    (t : GeometricPointLift B S hS (edsEtaleHom B S hS hsq).hom x) :
    IsIso ((liftSitePoint B S hS (edsEtaleHom B S hS hsq) t).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS (edsEtale B S hS hsq))).map
        ((etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
          (isEtale_edsSnd B S hS hsq)).counit.app
          ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
            (isEtale_edsEtaleHom B S hS hsq)).obj F)))) := by
  have huniq : Unique (GeometricPointLift B S hS (edsSnd B S hS hsq).hom
      (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t)) :=
    uniqueGeometricPointLiftEdsSnd B S hS hsq
      (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t)
      (by rw [geometricPointMap_liftGeometricPoint]; exact hx)
  exact isIso_sheafFiber_toSheaf_etaleModuleCounit B S hS (edsSnd B S hS hsq)
    (isEtale_edsSnd B S hS hsq) (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t)
    ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj F)
    (EtaleShriekStalk.isIso_sheafFiber_counit_of_unique B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq) (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t) _)

/-- At a lift to `V` of a geometric point of `U`, `edsEtaleComparisonFactor` is an isomorphism on
the stalk. -/
theorem isIso_sheafFiber_edsSnd_factor_of_mem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))
    (t : GeometricPointLift B S hS (edsEtaleHom B S hS hsq).hom x) :
    IsIso ((liftSitePoint B S hS (edsEtaleHom B S hS hsq) t).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS (edsEtale B S hS hsq))).map
        ((etaleModuleLowerShriek B S hS (edsSnd B S hS hsq)
              (isEtale_edsSnd B S hS hsq)).map
            ((edsFactorIsoEtale B S hS hsq).inv.app F) ≫
          (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
            (isEtale_edsSnd B S hS hsq)).counit.app
            ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
              (isEtale_edsEtaleHom B S hS hsq)).obj F)))) :=
  isIso_map_comp (SheafOfModules.toSheaf (structureRingSheaf B S hS (edsEtale B S hS hsq)) ⋙
      (liftSitePoint B S hS (edsEtaleHom B S hS hsq) t).sheafFiber (A := AddCommGrpCat.{u}))
    ((etaleModuleLowerShriek B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).mapIso
      ((edsFactorIsoEtale B S hS hsq).app F).symm) _
    (isIso_sheafFiber_edsSnd_counit_of_mem B S hS hsq F x hx t)

/-- The extension by zero of `edsEtaleComparisonFactor` is an isomorphism on the stalk at a
geometric point of `U`. -/
theorem isIso_edsModuleStalk_edsEtale_shriek_factor_of_mem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((edsModuleStalk B S hS x).map
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).map
        (edsEtaleComparisonFactor B S hS hsq F))) := by
  refine isIso_edsModuleStalk_of_isIso_sheafFiber B S hS _ x ?_
  exact isIso_sheafFiber_toSheaf_etaleModuleShriek_map_of_lifts B S hS
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq) x
    (edsEtaleComparisonFactor B S hS hsq F)
    fun t ↦ isIso_sheafFiber_edsSnd_factor_of_mem B S hS hsq F x hx t

section Comparison

variable
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

/-- The same for every left adjoint of the restriction to `V`. -/
theorem isIso_edsModuleStalk_shriekV_factor_of_mem
    (adj : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((edsModuleStalk B S hS x).map
      (shriekV.map (edsEtaleComparisonFactor B S hS hsq F))) :=
  (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Adjunction.leftAdjointUniq adj
      (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))) (edsModuleStalk B S hS x)) _).2
    (isIso_edsModuleStalk_edsEtale_shriek_factor_of_mem B S hS hsq F x hx)

/-- The comparison `j_{P!}(F|_P) ⟶ j_{V!}(F|_V)` is an isomorphism on the stalk at a geometric point
of `U`. -/
theorem isIso_edsModuleStalk_edsShriekEtaleComparison_of_mem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((edsModuleStalk B S hS x).map
      ((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)) := by
  refine (congrArg (fun φ ↦ IsIso ((edsModuleStalk B S hS x).map φ))
    (Adjunction.factorLeftAdjointComparison_app
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))
      (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
      (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq))
      (edsFactorIsoEtale B S hS hsq) adjP adjV
      (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)) F)).mpr ?_
  exact isIso_map_comp _ ((Adjunction.leftAdjointUniq adjP _).app _) _
    (isIso_edsModuleStalk_shriekV_factor_of_mem B S hS hsq adjV F x hx)

end Comparison

end AlgebraicGeometry.Space

end
