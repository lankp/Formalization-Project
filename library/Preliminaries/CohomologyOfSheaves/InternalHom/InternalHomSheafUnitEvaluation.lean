/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafUnitEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf

/-!
# The internal Hom sheaf out of a trivial module on sections

Let `e : F ≅ O_X` be an isomorphism of modules on a ringed space. The isomorphism of the internal
Hom sheaf of `F` and `G` with `G` sends a homomorphism to its value at the section `e⁻¹(1)`.

## Main results

* `DCAG.SheafOfModules.internalHomSheafIsoOfIsoUnit_hom_val_app`: the statement above.

## References

* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  (G : SheafOfModules.{u} (structureSheaf Rc))
  {F : SheafOfModules.{u} (structureSheaf Rc)}

/-- Let `e : F ≅ O_X`. The isomorphism of the internal Hom sheaf of `F` and `G` with `G` sends a
homomorphism `s` over `U` to its value at the section `e⁻¹(1)` over `U`. -/
theorem internalHomSheafIsoOfIsoUnit_hom_val_app
    (e : F ≅ SheafOfModules.unit (structureSheaf Rc)) (U : Opens ↥X)
    (s : (RingedSite.internalHomSheaf (ringedSite Rc) F G).val.obj (op U)) :
    (internalHomSheafIsoOfIsoUnit Rc G e).hom.val.app (op U) s =
      s.app (op (Over.mk (𝟙 U)))
        ((e.inv.over U).val.app (op (Over.mk (𝟙 U)))
          (1 : ((structureSheaf Rc).over U).obj.obj (op (Over.mk (𝟙 U))))) := by
  exact (AddEquiv.symm_apply_eq (unitOverAddEquiv Rc G U)).1
    (SheafHom.isPrecomp_precomp e.inv (internalHomSheafHom Rc F G) (unitSheafHom Rc G) U s)

/-- The restriction of a morphism to the slice site over `U` acts on the sections over `U` as the
morphism. -/
theorem over_val_app_id {F' G' : SheafOfModules.{u} (structureSheaf Rc)} (ψ : F' ⟶ G')
    (U : Opens ↥X) (m : (F'.over U).val.obj (op (Over.mk (𝟙 U)))) :
    (ψ.over U).val.app (op (Over.mk (𝟙 U))) m = ψ.val.app (op U) m := rfl

/-- For equal sheaves of modules `M` and `N`, the morphism `eqToHom` acts on sections by the
equality of the types of sections. -/
theorem eqToHom_over_val_app {M N : SheafOfModules.{u} (structureSheaf Rc)} (h : M = N)
    (U : Opens ↥X) (W : (CategoryTheory.Over U)ᵒᵖ) (z : (M.over U).val.obj W) :
    ((eqToHom h).over U).val.app W z =
      eqToHom (congrArg (fun Z : SheafOfModules.{u} (structureSheaf Rc) ↦
        (Z.over U).val.obj W) h) z := by
  subst h
  rfl

end DCAG.SheafOfModules

end
