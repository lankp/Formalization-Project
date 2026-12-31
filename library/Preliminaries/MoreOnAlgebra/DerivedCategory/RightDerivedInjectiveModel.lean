/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/RightDerivedInjectiveModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# The localization functors of bounded below complexes

## Main definitions

* `DCAG.InjectiveModel.plusQhIsoPlusQ`: the image of a bounded below complex in `D⁺(C)` is the same
  directly and through the homotopy category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.InjectiveModel

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- The image of a bounded below complex in `D⁺(C)` is isomorphic to that of its class in the
homotopy category. -/
def plusQhIsoPlusQ (M : CochainComplex.Plus C) :
    DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M) ≅
      DerivedCategory.Plus.Q.obj M :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.quotientCompQhIso C).app ((CochainComplex.Plus.ι C).obj M))

end DCAG.InjectiveModel
