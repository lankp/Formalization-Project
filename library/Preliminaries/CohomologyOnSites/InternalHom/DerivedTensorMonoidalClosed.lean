/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorMonoidalClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.SymmetricMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived category of a ringed site is closed monoidal

Let `(C, O)` be a ringed site. The symmetric monoidal category `D(O)` with the derived tensor
product is closed, with internal Hom `RSheafHom(B, -)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorMonoidalClosed`: the closed structure.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] derivedTensorMonoidal derivedTensorSymmetric

/-- The braiding as an isomorphism between `B ↦ (- ⊗ᴸ B)` and `B ↦ (B ⊗ᴸ -)`. -/
def derivedTensorFlipIso : (DCAG.SheafOfModules.derivedTensorProductFunctor X).flip ≅
    curriedTensor
      (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :=
  NatIso.ofComponents
    (fun B ↦ NatIso.ofComponents (fun A ↦ β_ A B)
      (fun g ↦ BraidedCategory.braiding_naturality_left g B))
    (fun l ↦ by
      ext A
      exact BraidedCategory.braiding_naturality_right A l)

/-- The derived category `D(O)` is monoidal closed, with internal Hom `RSheafHom(B, -)`. -/
@[instance_reducible, sga "5 III 2.2" "more general", sga "6 I 7.4" "more general"]
def derivedTensorMonoidalClosed :
    MonoidalClosed
      (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) where
  closed B :=
    { rightAdj := (derivedSheafHomBifunctor X).obj (op B)
      adj := (derivedTensorSheafHomAdjunction X B).ofNatIsoLeft ((derivedTensorFlipIso X).app B) }

end AlgebraicGeometry.RingedSite

end
