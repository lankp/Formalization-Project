/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineAssociatedModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkLargeFiber
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits

/-!
# The stalk of `ε^*M̃` on an affine represented algebraic space

Let `U` be an object of the big fppf site over `S` whose scheme `T` is affine, `i : T ≅ Spec A`,
and let `x̄` be a geometric point of the algebraic space `h_U = yoneda.obj U`.  For an `A`-module
`M`, restrict `M̃` to `T` along `i` and apply the associated-module functor
`ε^* = AlgebraicGeometry.Space.representedAssociatedModule` of Stacks 03DU (4).  This file
computes the module stalk of the result at `x̄`: it is `M ⊗_A 𝒪_{h_U, x̄}`, naturally in `M`.

## Implementation notes

The comparison `𝒪_{x̄} ⊗_A M ⟶ (ε^*(M̃|_T))_{x̄}` is built for any additive functor
`F : Mod_A ⥤ Mod_R` from an element `e ∈ F(A)` on which `A` acts through a ring map `γ : A → R`
(`AlgebraicGeometry.Space.wattsTrans`, after Eilenberg and Watts): `m ∈ M` is the image of `1`
under `a ↦ a • m`, and is sent to the image of `e`.  Here `e` is the germ of `1`, and that `A`
acts on it through `γ` is a computation of multiplication by `a` along each factor of the
functor: `Ã = 𝒪_{Spec A}` by definition, restriction along `i` (`Scheme.Modules.restrictUnitIso`),
the associated-module functor, through the transpose of `SheafOfModules.pullbackObjUnitToUnit`
(`AlgebraicGeometry.Space.pullbackObjUnitToUnit_conj_val_app_one`), and the stalk.  The
comparison is an isomorphism at `A` because the stalk of the structure sheaf is free of rank one
on the germ of `1`, and so everywhere, both functors preserving colimits.

The module stalk is only known to preserve colimits of shapes in `Type 0`
(`DCAG.preservesColimits_sheafModuleFiber`); the argument is repeated here at the size of the
universe of the modules, which the free presentation of an arbitrary module needs.

Several composites of morphisms are written with `CategoryStruct.comp` at a named category, or
assembled from their components by `Eq.trans` rather than rewritten: the categories of modules
of the small étale site of `h_U` carry two syntactically different instances, through
`AlgebraicGeometry.Space.Modules` and through `SheafOfModules`, which agree only up to
unfolding.  The global instance `DCAG.Cohomology.SiteModules.moduleSheavesAbelian` is switched
off for the reason recorded in
`PropertiesOfAlgebraicSpaces/Spaces/RepresentedAssociatedModuleEtalePullback.lean`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

section Represented

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  (x : GeometricPoint B S hS (yoneda.obj U))
  (A : CommRingCat.{u}) (i : (BigFppfOver.toScheme B S hS).obj U ≅ Spec A)

/-- Every étale chart of `yoneda.obj U` maps to the identity chart, by the morphism of the
big fppf site that the chart is. -/
def toSelfChart (V : SmallEtale B S hS (yoneda.obj U)) : V ⟶ selfChart B S hS U :=
  ObjectProperty.homMk (CostructuredArrow.homMk (Yoneda.fullyFaithful.preimage V.obj.hom)
    (by simp [selfChart]))

/-- The module stalk at a geometric point of `yoneda.obj U` preserves small colimits: on
underlying abelian groups it is the stalk of the underlying abelian sheaf, a left adjoint. -/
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

end Represented

end AlgebraicGeometry.Space
