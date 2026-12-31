/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineAssociatedModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction

/-!
# Stalks of modules on a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.toSelfChart`: the morphism of an étale chart of a scheme $U$ to $U$.

## Main results

* `AlgebraicGeometry.Space.preservesColimitsOfSize_representedStalk`: the stalk of modules at a
  geometric point of $U$ preserves small colimits.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  (x : GeometricPoint B S hS (yoneda.obj U))

/-- The morphism from an étale chart of the algebraic space $h_U$ to the chart $U$. -/
def toSelfChart (V : SmallEtale B S hS (yoneda.obj U)) : V ⟶ selfChart B S hS U :=
  ObjectProperty.homMk (CostructuredArrow.homMk (Yoneda.fullyFaithful.preimage V.obj.hom)
    (by simp [selfChart]))

/-- The stalk of modules at a geometric point of the algebraic space $h_U$ preserves small colimits.
-/
instance preservesColimitsOfSize_representedStalk :
    PreservesColimitsOfSize.{u, u} (DCAG.sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U))
      (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O) := by
  let Φ := etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U)
  let R := ringStructureSheaf B S hS (yoneda.obj U)
  have h0 : PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) :=
    have hsize : PreservesColimitsOfSize.{u + 1, u} (SheafOfModules.toSheaf.{u} R) := inferInstance
    preservesColimitsOfSize_shrink.{u, u, u, u + 1} _
  have hcomp : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.toSheaf.{u} R ⋙ Φ.sheafFiber (A := AddCommGrpCat.{u})) := inferInstance
  have hforget : PreservesColimitsOfSize.{u, u} (DCAG.sheafModuleFiber Φ R ⋙
      forget₂ (ModuleCat.{u} ((Φ.presheafFiber (A := RingCat.{u})).obj R.obj)) AddCommGrpCat.{u}) :=
    preservesColimits_of_natIso (DCAG.sheafModuleFiberCompForget₂ Φ R).symm
  have hreflects : ReflectsColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u} ((Φ.presheafFiber (A := RingCat.{u})).obj R.obj)) AddCommGrpCat.{u})
          :=
    reflectsColimits_of_reflectsIsomorphisms
  have hfib : PreservesColimitsOfSize.{u, u} (DCAG.sheafModuleFiber Φ R) :=
    preservesColimits_of_reflects_of_preserves _
      (forget₂ (ModuleCat.{u} ((Φ.presheafFiber (A := RingCat.{u})).obj R.obj)) AddCommGrpCat.{u})
  have hres : PreservesColimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u}
      (DCAG.commRingSheafFiberIso Φ
        (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O).inv.hom)
            :=
    (ModuleCat.restrictCoextendScalarsAdj _).leftAdjoint_preservesColimits
  exact @comp_preservesColimits _ _ _ _ _ _ _ _ hfib hres

end AlgebraicGeometry.Space
