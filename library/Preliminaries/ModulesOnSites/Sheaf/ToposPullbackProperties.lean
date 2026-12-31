/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The image of a finite presentation under a functor is finite

## Main results

* `DCAG.SheafOfModules.Presentation.isFinite_map`: this statement, for a functor that preserves
  colimits and sends the structure sheaf to the structure sheaf.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

/-! ## Finiteness of a transported presentation -/

namespace DCAG.SheafOfModules

open CategoryTheory CategoryTheory.Limits

universe u v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} {S : Sheaf J' RingCat.{u}}
  [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The image of a finite presentation under a functor that preserves colimits and sends the
structure sheaf to the structure sheaf is finite. -/
@[ega "0 5.2.5" "special case"]
instance Presentation.isFinite_map {M : _root_.SheafOfModules.{u} R}
    (P : M.Presentation) (F : _root_.SheafOfModules.{u} R ⥤ _root_.SheafOfModules.{u} S)
    [PreservesColimitsOfSize.{u, u} F]
    (η : _root_.SheafOfModules.unit S ≅ F.obj (_root_.SheafOfModules.unit R)) [P.IsFinite] :
    (P.map F η).IsFinite where
  isFiniteType_generators := ⟨by
    rw [_root_.SheafOfModules.Presentation.map_generators_I]
    exact (_root_.SheafOfModules.Presentation.IsFinite.isFiniteType_generators (p := P)).finite⟩
  isFiniteType_relations := ⟨by
    rw [_root_.SheafOfModules.Presentation.map_relations_I]
    exact (_root_.SheafOfModules.Presentation.IsFinite.isFiniteType_relations (p := P)).finite⟩

end DCAG.SheafOfModules

end
