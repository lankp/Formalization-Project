/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafUnitEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition

/-!
# The trivialised internal Hom sheaf, evaluated on a section

`DCAG.SheafOfModules.internalHomSheafIsoOfIsoUnit` identifies `Hom_{O_X}(F, G)` with `G` for `F`
trivialised by an isomorphism `e : F ≅ O_X`. This file computes it on sections: **the
identification evaluates a homomorphism at the image of the unit section.** A section of
`Hom_{O_X}(F, G)` over `U` is a natural family of maps out of `F` restricted over `U`; the
identification returns its value, at the identity object of the slice site, on `e.inv` of the unit
section.

## Main results

* `DCAG.SheafOfModules.internalHomSheafIsoOfIsoUnit_hom_val_app`: the identification evaluates a
  homomorphism at the image of the unit section.
* `DCAG.SheafOfModules.over_val_app_id`: at the identity object of the slice site, a restricted
  morphism acts as the morphism.
* `DCAG.SheafOfModules.eqToHom_over_val_app`: a type-level transport of sections is the
  sheaf-level transport applied.

## Implementation notes

The unit section is taken at the identity object of the slice site, where
`AlgebraicGeometry.RingedSite.unitOverHomEquiv` reads a morphism off and where
`DCAG.SheafOfModules.unitOverAddEquiv_symm_app_one_top` puts a section back.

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

/-- **The trivialised internal Hom sheaf evaluates a homomorphism at the image of the unit
section.** For `e : F ≅ O_X` and a section `s` of `Hom_{O_X}(F, G)` over `U`, the section of `G`
that `internalHomSheafIsoOfIsoUnit` attaches to `s` is the value of `s` on `e.inv` of the unit
section, taken at the identity object of the slice site over `U`. -/
theorem internalHomSheafIsoOfIsoUnit_hom_val_app
    (e : F ≅ SheafOfModules.unit (structureSheaf Rc)) (U : Opens ↥X)
    (s : (RingedSite.internalHomSheaf (ringedSite Rc) F G).val.obj (op U)) :
    (internalHomSheafIsoOfIsoUnit Rc G e).hom.val.app (op U) s =
      s.app (op (Over.mk (𝟙 U)))
        ((e.inv.over U).val.app (op (Over.mk (𝟙 U)))
          (1 : ((structureSheaf Rc).over U).obj.obj (op (Over.mk (𝟙 U))))) := by
  exact (AddEquiv.symm_apply_eq (unitOverAddEquiv Rc G U)).1
    (SheafHom.isPrecomp_precomp e.inv (internalHomSheafHom Rc F G) (unitSheafHom Rc G) U s)

/-- **At the identity object of the slice site, the restriction of a morphism acts as the
morphism.** -/
theorem over_val_app_id {F' G' : SheafOfModules.{u} (structureSheaf Rc)} (ψ : F' ⟶ G')
    (U : Opens ↥X) (m : (F'.over U).val.obj (op (Over.mk (𝟙 U)))) :
    (ψ.over U).val.app (op (Over.mk (𝟙 U))) m = ψ.val.app (op U) m := rfl

/-- **A type-level transport of sections is the sheaf-level transport applied to the section.**
For an equality `h : M = N` of sheaves of modules, transporting a section along the induced
equality of section *types* agrees with applying the morphism `eqToHom h`. -/
theorem eqToHom_over_val_app {M N : SheafOfModules.{u} (structureSheaf Rc)} (h : M = N)
    (U : Opens ↥X) (W : (CategoryTheory.Over U)ᵒᵖ) (z : (M.over U).val.obj W) :
    ((eqToHom h).over U).val.app W z =
      eqToHom (congrArg (fun Z : SheafOfModules.{u} (structureSheaf Rc) =>
        (Z.over U).val.obj W) h) z := by
  subst h
  rfl

end DCAG.SheafOfModules

end
