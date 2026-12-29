/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorShiftCancel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectShift
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.CurriedTensorCommShift

/-!
# The derived tensor product commutes with the shift, and opposite shifts cancel

Let `(X, 𝒪_X)` be a ringed space.  For the monoidal structure of Tag 0FPT on `D(𝒪_X)` both
`K ⊗^L -` and `- ⊗^L K` commute with the shift, and consequently shifting the two tensor factors
in opposite directions leaves the derived tensor product unchanged:

`M⟦-n⟧ ⊗^L N⟦n⟧ ≅ M ⊗^L N`.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.commShift_derivedTensorLeft` and
  `commShift_derivedTensorRight`: the two commutations on a ringed site.
* `DCAG.Cohomology.MonoidalDerived.commShift_derivedTensorLeft` and
  `commShift_derivedTensorRight`: the same on a ringed space.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

universe d

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

/-- **`K ⊗^L -` commutes with the shift** on the derived category of modules on a ringed site,
for the monoidal structure of Tag 0FPT. -/
@[instance_reducible]
def commShift_derivedTensorLeft (K : DerivedModules R) :
    letI := derivedMonoidal R
    (MonoidalCategory.tensorLeft K).CommShift ℤ :=
  CochainComplex.KFlatMonoidal.derivedMonoidal_tensorLeft_commShift (Mod R)
    (exists_kFlat_resolution R) K

/-- **`- ⊗^L L` commutes with the shift** on the derived category of modules on a ringed site,
for the monoidal structure of Tag 0FPT. -/
@[instance_reducible]
def commShift_derivedTensorRight (L : DerivedModules R) :
    letI := derivedMonoidal R
    (MonoidalCategory.tensorRight L).CommShift ℤ :=
  CochainComplex.KFlatMonoidal.derivedMonoidal_tensorRight_commShift (Mod R)
    (exists_kFlat_resolution R) L

end DCAG.SheafOfModules.DerivedMonoidal

end
