/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafBraidingSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# The braiding of the tensor product sheaf on local pure tensors

Let `O` be a sheaf of commutative rings on a site `(C, J)`. The symmetry constraint of the
monoidal structure of [Stacks, Tag 01CA] on sheaves of `O`-modules exchanges the two factors of
a local pure tensor: on the sheafification-unit image of `s ⊗ₜ t` it is the
sheafification-unit image of `t ⊗ₜ s`.

This is the computation rule a consumer needs in order to recognise the braiding, in the same
way that `DCAG.RingedSpace.comparison_homEquiv_unit_tmul` is what lets one recognise the
pullback tensor comparison of Tag 01CD. It is used to show that a functor commuting with the
tensor product also commutes with the braiding, i.e. is lax braided, by the uniqueness clause
`DCAG.RingedSpace.comparison_unique`.

## Main results

* `DCAG.SheafOfModules.braiding_tensorSectionsAt`: **the braiding `β_ M N` of the strict
  monoidal structure carries the local pure tensor `s ⊗ₜ t` to `t ⊗ₜ s`.**
* `DCAG.SheafOfModules.tensorSheafBraiding_tensorSectionsAt`: the same at the
  `DCAG.SheafOfModules.tensorSheafBraiding` spelling of the symmetry constraint.

## Implementation notes

Nothing is reproved. `DCAG.SheafOfModules.tensorSections_braidingAt` is this statement for
`DCAG.SheafOfModules.Invertible.tensorProductBraiding`, which is
`DCAG.SheafOfModules.tensorSheafBraiding` by `rfl` — both are the sheafification of the
braiding of the underlying presheaves of modules — and
`DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding` identifies that with `β_`. What this
file adds is the statement at the `β_` spelling, which is the one the monoidal-functor classes
are phrased in; neither of the two existing names is usable against a goal mentioning `β_`
without it.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

noncomputable section

namespace DCAG.SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The symmetry constraint of the tensor product sheaf exchanges the two factors of a local
pure tensor. -/
theorem tensorSheafBraiding_tensorSectionsAt (U : Cᵒᵖ)
    (M N : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : M.val.obj U) (t : N.val.obj U) :
    ((tensorSheafBraiding O hO M N).hom.val.app U) (tensorSectionsAt O hO U M N s t)
      = tensorSectionsAt O hO U N M t s :=
  tensorSections_braidingAt O hO U M N s t

section Braided

attribute [local instance] Strict.monoidalCategory Strict.braidedCategory

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **The braiding of the strict monoidal structure of Tag 01CA exchanges the two factors of a
local pure tensor.** -/
theorem braiding_tensorSectionsAt (U : Cᵒᵖ)
    (M N : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : M.val.obj U) (t : N.val.obj U) :
    ((β_ M N).hom.val.app U) (tensorSectionsAt O hO U M N s t)
      = tensorSectionsAt O hO U N M t s := by
  rw [braiding_eq_tensorSheafBraiding]
  exact tensorSheafBraiding_tensorSectionsAt O hO U M N s t

end Braided

end DCAG.SheafOfModules
