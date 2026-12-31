/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PresentationUnderFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Finite presentations under a functor

Let `Φ` be a functor between categories of sheaves of modules that preserves colimits and sends the
structure sheaf to the structure sheaf.

## Main results

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ v₂ u₂

namespace DCAG.SheafOfModules

section Presentation

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  {R₁ : Sheaf J₁ RingCat.{w}}
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  {R₂ : Sheaf J₂ RingCat.{w}}
  [HasSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (Φ : _root_.SheafOfModules.{w} R₁ ⥤ _root_.SheafOfModules.{w} R₂)
  [PreservesColimitsOfSize.{w, w} Φ]
  (η : _root_.SheafOfModules.unit R₂ ≅ Φ.obj (_root_.SheafOfModules.unit R₁))

/-- A presentation whose two index types are finite is finite. -/
private theorem presentation_isFinite_of_finite {M : _root_.SheafOfModules.{w} R₁}
    (P : M.Presentation) (h₁ : Finite P.generators.I) (h₂ : Finite P.relations.I) :
    P.IsFinite :=
  ⟨⟨h₁⟩, ⟨h₂⟩⟩

include η

end Presentation

end DCAG.SheafOfModules

end
