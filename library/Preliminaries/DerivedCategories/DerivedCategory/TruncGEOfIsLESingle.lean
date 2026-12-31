/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncGEOfIsLESingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# The top truncation of a bounded above object

## Main definitions

* `DerivedCategory.truncGEIsoSingleHomologyOfIsLE`: `τ^{≥n}E ≅ Hⁿ(E)[-n]` for `E` in `D^{≤n}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For `E` in `D^{≤n}`, the isomorphism `τ^{≥n}E ≅ Hⁿ(E)[-n]`. -/
def truncGEIsoSingleHomologyOfIsLE (E : DerivedCategory C) (n : ℤ)
    [TStructure.t.IsLE E n] :
    (TStructure.t.truncGE n).obj E ≅
      (singleFunctor C n).obj ((homologyFunctor C n).obj E) :=
  haveI : IsIso ((TStructure.t.truncLTι (n + 1)).app E) :=
    (TStructure.t.isLE_iff_isIso_truncLTι_app n (n + 1) rfl E).1 inferInstance
  ((TStructure.t.truncGE n).mapIso (asIso ((TStructure.t.truncLTι (n + 1)).app E))).symm ≪≫
    (truncGELTIsoHomologyFunctorCompSingleFunctor n).app E

end DerivedCategory
