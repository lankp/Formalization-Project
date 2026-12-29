/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorMonoidalClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorSheafHomAdjunctionSlot
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `D(O)` is closed symmetric monoidal

For a ringed site `(C, O)` the symmetric monoidal structure of [Stacks, Tag 0FPT] on `D(O)`,
whose tensor product is the derived tensor product on the nose, is closed: the adjunctions
`- ⊗^𝐋 B ⊣ R𝓗om(B, -)` of [Stacks, Tag 08J8] give the internal hom `R𝓗om(B, -)` on the nose.
The biduality morphism of the closed structure is the biduality morphism of [Stacks, Tag 0A89].

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorFlipIso`: the braiding, as an isomorphism between
  `B ↦ (- ⊗^𝐋 B)` and `B ↦ (B ⊗^𝐋 -)`.
* `AlgebraicGeometry.RingedSite.derivedTensorMonoidalClosed`: the closed structure.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

attribute [local instance] derivedTensorMonoidal derivedTensorSymmetric

/-- The braiding identifies `B ↦ (- ⊗^𝐋 B)` with `B ↦ (B ⊗^𝐋 -)`. -/
def derivedTensorFlipIso : (DCAG.SheafOfModules.derivedTensorProductFunctor X).flip ≅
    curriedTensor
      (DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :=
  NatIso.ofComponents
    (fun B => NatIso.ofComponents (fun A => β_ A B)
      (fun g => BraidedCategory.braiding_naturality_left g B))
    (fun l => by
      ext A
      exact BraidedCategory.braiding_naturality_right A l)

/-- **`D(O)` is monoidal closed**, with internal hom `R𝓗om(B, -)` ([Stacks, Tag 08J8]). -/
@[instance_reducible, sga "5 III 2.2" "more general", sga "6 I 7.4" "more general"]
def derivedTensorMonoidalClosed :
    MonoidalClosed
      (DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) where
  closed B :=
    { rightAdj := (derivedSheafHomBifunctor X).obj (op B)
      adj := (derivedTensorSheafHomAdjunction X B).ofNatIsoLeft ((derivedTensorFlipIso X).app B) }

attribute [local instance] derivedTensorMonoidalClosed

/-- The counit of [Stacks, Tag 08J8] is the derived evaluation morphism. -/
theorem derivedTensorSheafHomAdjunction_counit_app_eq
    (B Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    (derivedTensorSheafHomAdjunction X B).counit.app Z = derivedSheafHomCounit X B Z := by
  rw [derivedTensorSheafHomAdjunction_counit_app, derivedSheafHomCounit]

end AlgebraicGeometry.RingedSite

end
