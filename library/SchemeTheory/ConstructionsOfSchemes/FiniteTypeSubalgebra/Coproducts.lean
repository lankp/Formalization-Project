/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebra/Coproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Binary coproducts under a fixed object

If `C` has pushouts, then `CategoryTheory.Under Y` has binary coproducts: the
coproduct of two objects under `Y` is the pushout of their structure morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.UnderCoproducts

/-- `CategoryTheory.Under Y` has binary coproducts when `C` has pushouts. -/
instance hasBinaryCoproducts {C : Type*} [Category C] [HasPushouts C] {Y : C} :
    HasBinaryCoproducts (Under Y) :=
  hasBinaryCoproducts_of_hasInitial_and_pushouts _

end DCAG.UnderCoproducts
