/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStalkGerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The stalk of an inverse image on germs

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped ChangeOfRings

universe u

namespace DCAG.ModuleSkyscraper

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- The conjugate of `pullbackStalkIso` for the two composite adjunctions is `pushSkyIso`. -/
theorem conjugateEquiv_pullbackStalkIso_hom :
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (modulesStalkSkyAdjunction X x))
        ((modulesStalkSkyAdjunction Y (f x)).comp
          (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))
        (pullbackStalkIso f x).hom =
      (pushSkyIso f x).hom := by
  rw [pullbackStalkIso_hom_eq_conjugateEquiv_symm]
  exact Equiv.apply_symm_apply _ _

/-- The isomorphism `𝒪_{X,x} ⊗ N_{f(x)} ≅ (f^*N)_x` takes `1 ⊗ t_{f(x)}`, for a section `t` of `N`,
to the germ at `x` of the inverse image of `t`. -/
theorem pullbackStalkIso_hom_app_one_tmul_germ (N : Y.Modules) (V : Y.Opens)
    (hx : f.base x ∈ V) (t : Γ(N, V)) :
    ((pullbackStalkIso f x).hom.app N).hom
        ((1 : ToType (X.presheaf.stalk x)) ⊗ₜ[ToType (Y.presheaf.stalk (f x)),
          (f.stalkMap x).hom] ((N.presheaf.germ V (f x) hx).hom t)) =
      (((Scheme.Modules.pullback f).obj N).presheaf.germ (f ⁻¹ᵁ V) x hx).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).val.app (op V)).hom t) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (modulesStalkSkyAdjunction X x))
    ((modulesStalkSkyAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom))
    (pullbackStalkIso f x).hom N
  rw [conjugateEquiv_pullbackStalkIso_hom] at h
  exact (congrArg (fun u ↦ (u.val.app (op V)).hom t ⟨hx⟩) h).symm

end DCAG.ModuleSkyscraper
