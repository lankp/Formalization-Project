/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# The adjunction `- ⊗ᴸ B ⊣ RSheafHom(B, -)`

Let `(C, O)` be a ringed site and `B` an object of `D(O)`. The functor `- ⊗ᴸ B` on `D(O)` is left
adjoint to `RSheafHom(B, -)`, with the evaluation as counit. Hence `RSheafHom(B, -)` commutes with
shifts.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorRight`: the functor `- ⊗ᴸ B`.
* `AlgebraicGeometry.RingedSite.derivedTensorSheafHomAdjunction`: the adjunction.
* `AlgebraicGeometry.RingedSite.instCommShiftDerivedSheafHom`: `RSheafHom(B, -)` commutes with
  shifts.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorSheafHomAdjunction_counit_app`: the counit.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))

/-- The functor `- ⊗ᴸ B` on `D(O)`. -/
abbrev derivedTensorRight :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  (DCAG.SheafOfModules.derivedTensorProductFunctor X).flip.obj B

/-- The functor `- ⊗ᴸ B` is left adjoint to `RSheafHom(B, -)`. -/
@[stacks 08J8 "the tensor-internal-Hom bijection as an adjunction, at a fixed middle object",
  sga "4½ Etat_0 6.2" "more general"]
def derivedTensorSheafHomAdjunction :
    derivedTensorRight X B ⊣ (derivedSheafHomBifunctor X).obj (op B) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A Z ↦ (derivedCurryHomEquiv X A B Z).toEquiv.symm
      homEquiv_naturality_left_symm := fun f g ↦ by
        simp [derivedTensorRight, derivedCurryHomEquiv_naturality_source]
      homEquiv_naturality_right := fun {A Z Z'} f g ↦ by
        apply (derivedCurryHomEquiv X A B Z').injective
        simp [derivedCurryHomEquiv_naturality_target] }

/-- The counit of `- ⊗ᴸ B ⊣ RSheafHom(B, -)` is the evaluation `RSheafHom(B, Z) ⊗ᴸ B ⟶ Z`. -/
theorem derivedTensorSheafHomAdjunction_counit_app
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (derivedTensorSheafHomAdjunction X B).counit.app Z = derivedSheafHomCounit X B Z := by
  simp [derivedTensorSheafHomAdjunction, derivedSheafHomCounit]

/-- The functor `RSheafHom(B, -)` commutes with shifts: the structure is the one of the right
adjoint of `- ⊗ᴸ B`. -/
instance instCommShiftDerivedSheafHom :
    (((derivedSheafHomBifunctor X).obj (op B))).CommShift ℤ :=
  (derivedTensorSheafHomAdjunction X B).rightAdjointCommShift ℤ

/-- The adjunction `- ⊗ᴸ B ⊣ RSheafHom(B, -)` is compatible with the shifts. -/
instance commShift_derivedTensorHomAdjunction :
    (derivedTensorSheafHomAdjunction X B).CommShift ℤ :=
  (derivedTensorSheafHomAdjunction X B).commShift_of_leftAdjoint ℤ

end AlgebraicGeometry.RingedSite

end
