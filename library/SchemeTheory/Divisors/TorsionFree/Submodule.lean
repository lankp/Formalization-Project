/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/TorsionFree/Submodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import SchemeTheory.Divisors.Reflexive.Basic

/-!
# Submodules of torsion-free modules

Torsion sections of a module map to torsion sections. Hence a module that maps into a torsion-free
module, injectively on sections, is torsion-free.

## Main results

* `DCAG.AlgebraicGeometry.ReflexiveModules.isTorsionSection_app`
* `DCAG.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_injective_app`
* `DCAG.AlgebraicGeometry.ReflexiveModules.isTorsionFree_toSheafOfModules`

## References

* [Stacks Project, Tag 0AVR](https://stacks.math.columbia.edu/tag/0AVR)
* [Stacks Project, Tag 0AY2](https://stacks.math.columbia.edu/tag/0AY2)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-- A morphism of `𝒪_X`-modules maps torsion sections to torsion sections. -/
public theorem isTorsionSection_app {F G : X.Modules} (j : F ⟶ G) {U : X.Opens} {s : Γ(F, U)}
    (hs : IsTorsionSection F s) : IsTorsionSection G (Scheme.Modules.Hom.app j U s) := by
  intro x hx
  obtain ⟨W, hWU, hxW, a, hga, has⟩ := exists_annihilator_of_isTorsionSection hx (hs x hx)
  refine ⟨X.presheaf.germ W x hxW a, hga, ?_⟩
  have hnat : G.presheaf.map (homOfLE hWU).op (Scheme.Modules.Hom.app j U s) =
      Scheme.Modules.Hom.app j W (F.presheaf.map (homOfLE hWU).op s) :=
    (PresheafOfModules.naturality_apply j.val (homOfLE hWU).op s).symm
  have hgerm : G.presheaf.germ U x hx (Scheme.Modules.Hom.app j U s) =
      G.presheaf.germ W x hxW
        (Scheme.Modules.Hom.app j W (F.presheaf.map (homOfLE hWU).op s)) := by
    rw [← hnat, G.presheaf.germ_res_apply]
  have hzero : a • Scheme.Modules.Hom.app j W (F.presheaf.map (homOfLE hWU).op s) = 0 := by
    rw [← Scheme.Modules.Hom.app_smul, has, map_zero]
  have hsmul : G.presheaf.germ W x hxW
        (a • Scheme.Modules.Hom.app j W (F.presheaf.map (homOfLE hWU).op s)) =
      X.presheaf.germ W x hxW a • G.presheaf.germ W x hxW
        (Scheme.Modules.Hom.app j W (F.presheaf.map (homOfLE hWU).op s)) :=
    G.val.germ_smul x W hxW _ _
  rw [hgerm, ← hsmul, hzero, map_zero]

/-- A module with a morphism to a torsion-free module that is injective on sections is torsion-free.
-/
public theorem isTorsionFree_of_injective_app {F G : X.Modules} (j : F ⟶ G)
    (hj : ∀ U : X.Opens, Function.Injective (Scheme.Modules.Hom.app j U))
    (hG : IsTorsionFree G) : IsTorsionFree F := by
  intro U s hs
  refine hj U ?_
  rw [map_zero]
  exact hG U _ (isTorsionSection_app j hs)

/-- A submodule of a torsion-free module is torsion-free. -/
public theorem isTorsionFree_toSheafOfModules {F : X.Modules} (hF : IsTorsionFree F)
    (N : F.Submodule) : IsTorsionFree (N.toSheafOfModules : X.Modules) :=
  isTorsionFree_of_injective_app (N.ι : (N.toSheafOfModules : X.Modules) ⟶ F)
    (fun _ _ _ h ↦ Subtype.val_injective h) hF

end DCAG.AlgebraicGeometry.ReflexiveModules

end
