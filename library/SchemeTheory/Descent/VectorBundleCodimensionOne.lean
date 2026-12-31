/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/VectorBundleCodimensionOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE

/-!
# Finite locally free modules on a flat family are flat over the base

## Main results

* `AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree`: a finite locally
  free module on a scheme that is flat over `S` is flat over `S`.

## References

* [Stacks Project, Tag 0EXG](https://stacks.math.columbia.edu/tag/0EXG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.VectorBundleCodimensionOne

/-- A finite locally free module on a scheme flat over a base is flat over that base. -/
theorem isFlatOver_of_isFiniteLocallyFree {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (E : X.Modules)
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    IsFlatOver f.toLRSHom.toShHom E := by
  have hpair : SheafOfModules.IsFlat (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) E ∧
      E.IsFinitePresentation :=
    ((DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E).out 4 1).mp
      (inferInstance : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
  intro x
  let R := X.toRingedSpace.presheaf.stalk x
  let N := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) E.val.presheaf x
  let _ : Module R N :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier E.val x
  have hEflatAt := (SheafOfModules.isFlat_iff_stalk_flat X.sheaf E).mp hpair.1 x
  have hId : IsFlatOverAt (𝟙 X.toRingedSpace) E x := by
    change @Module.Flat R N _ _
      (Module.compHom N (PresheafedSpace.Hom.stalkMap
        (𝟙 X.toRingedSpace.toPresheafedSpace) x).hom)
    have hmod : (Module.compHom N (RingHom.id R) : Module R N) =
        (inferInstance : Module R N) :=
      Module.ext (funext fun _ ↦ funext fun _ ↦ rfl)
    have hmap : (PresheafedSpace.Hom.stalkMap
        (𝟙 X.toRingedSpace.toPresheafedSpace) x).hom = RingHom.id R := by
      exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_id X x)
    rw [hmap, hmod]
    exact hEflatAt
  have hf : IsFlatAt f.toLRSHom.toShHom x := (Flat.iff_flat_stalkMap f).mp inferInstance x
  have hcomp := IsFlatOverAt.comp (𝟙 X.toRingedSpace) f.toLRSHom.toShHom E x hId hf
  change IsFlatOverAt f.toLRSHom.toShHom E x
  simpa using hcomp

end AlgebraicGeometry.VectorBundleCodimensionOne

end
