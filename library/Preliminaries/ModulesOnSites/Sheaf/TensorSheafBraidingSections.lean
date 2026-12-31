/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafBraidingSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# The symmetry of the tensor product on sections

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
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The symmetry `M ⊗ N ≅ N ⊗ M` takes `s ⊗ t` to `t ⊗ s`. -/
theorem tensorSheafBraiding_tensorSectionsAt (U : Cᵒᵖ)
    (M N : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : M.val.obj U) (t : N.val.obj U) :
    ((tensorSheafBraiding O hO M N).hom.val.app U) (tensorSectionsAt O hO U M N s t)
      = tensorSectionsAt O hO U N M t s :=
  tensorSections_braidingAt O hO U M N s t

section Braided

attribute [local instance] Strict.monoidalCategory Strict.braidedCategory

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The braiding `M ⊗ N ≅ N ⊗ M` of the monoidal category of sheaves of modules takes `s ⊗ t` to
`t ⊗ s`. -/
theorem braiding_tensorSectionsAt (U : Cᵒᵖ)
    (M N : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : M.val.obj U) (t : N.val.obj U) :
    ((β_ M N).hom.val.app U) (tensorSectionsAt O hO U M N s t)
      = tensorSectionsAt O hO U N M t s := by
  rw [braiding_eq_tensorSheafBraiding]
  exact tensorSheafBraiding_tensorSectionsAt O hO U M N s t

end Braided

end DCAG.SheafOfModules
