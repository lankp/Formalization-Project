/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalSectionsAtATerminalObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex

/-!
# Global sections on a site with a terminal object

Let `C` be a site with a terminal object `T`. Then `Γ(C, F) = F(T)` for every abelian sheaf `F`.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalSectionsAtTerminalIso`: this isomorphism of functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.RingedSite

universe m u v w

variable (X : RingedSite.{u, v, w}) {T : X.C} (hT : IsTerminal T)

/-- The restriction to `U` of a section over the terminal object. -/
def sectionOfTerminal (F : Sheaf X.J AddCommGrpCat.{max u m})
    (t : F.obj.obj (op T)) (U : X.Cᵒᵖ) : F.obj.obj U :=
  (F.obj.map (hT.from U.unop).op) t

/-- The restrictions of a section over the terminal object form a compatible family. -/
theorem sectionOfTerminal_map (F : Sheaf X.J AddCommGrpCat.{max u m})
    (t : F.obj.obj (op T)) {U V : X.Cᵒᵖ} (f : U ⟶ V) :
    (F.obj.map f) (sectionOfTerminal X hT F t U) = sectionOfTerminal X hT F t V := by
  have h : (hT.from U.unop).op ≫ f = (hT.from V.unop).op :=
    Quiver.Hom.unop_inj (hT.hom_ext _ _)
  dsimp only [sectionOfTerminal]
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, h]

/-- The isomorphism `Γ(C, F) ≅ F(T)`, natural in the abelian sheaf `F`. -/
def globalSectionsAtTerminalIso :
    abelianGlobalSectionsFunctor.{max u m} X ≅
      (sheafSections X.J AddCommGrpCat.{max u m}).obj (op T) :=
  NatIso.ofComponents
    (fun F ↦ AddEquiv.toAddCommGrpIso
      { toFun := fun s ↦ s.val (op T)
        invFun := fun t ↦ ⟨sectionOfTerminal X hT F t, fun f ↦
          sectionOfTerminal_map X hT F t f⟩
        left_inv := fun s ↦ Subtype.ext (funext fun U ↦ by
          dsimp only [sectionOfTerminal]
          exact s.property (hT.from U.unop).op)
        right_inv := fun t ↦ by
          dsimp only [sectionOfTerminal]
          rw [show (hT.from (op T).unop).op = 𝟙 (op T) from
            Quiver.Hom.unop_inj (hT.hom_ext _ _)]
          simp
        map_add' := fun s s' ↦ rfl })
    (by intros; rfl)

end AlgebraicGeometry.RingedSite

end
