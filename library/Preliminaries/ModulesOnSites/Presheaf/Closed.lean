/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/Closed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed

/-!
# Presheaves of modules are monoidal closed

## Main results

* `PresheafOfModules.monoidalClosed`: the category of presheaves of modules over a presheaf of
  commutative rings is monoidal closed.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R₀ : Cᵒᵖ ⥤ CommRingCat.{max u v w}}

/-- Presheaves of modules over a presheaf of commutative rings are monoidal closed, with the
internal Hom `ihom`. -/
instance monoidalClosed :
    MonoidalClosed (PresheafOfModules.{max u v w} (R₀ ⋙ forget₂ CommRingCat RingCat)) where
  closed M :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft M)
        (fun _ N ↦ ihomHomEquiv (M := M) (N := N)) (fun _ _ _ f g ↦ curry_naturality_left f g)
      adj := Adjunction.adjunctionOfEquivRight _ _ }

end PresheafOfModules

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]

/-- Presheaves of modules over a sheaf of commutative rings are monoidal closed. -/
instance ringSheafPresheafMonoidalClosed :
    MonoidalClosed (PresheafOfModules.{max u v} (ringSheaf R).obj) :=
  PresheafOfModules.monoidalClosed (R₀ := R.obj)

end DCAG.SheafOfModules.Tensor

end

end
