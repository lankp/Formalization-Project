/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/LeftUnitorNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedUnitorCoherence
import Preliminaries.Tags.StacksAttribute

/-!
# The left unit constraint of the derived tensor product on a ringed site is natural

Let `(C, 𝒪)` be a ringed site and `T` a derived tensor product on it
(`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`). The left unit constraint `𝒪[0] ⊗^𝐋_𝒪 A ≅ A`
of `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso` is natural in `A`, so it is an
isomorphism of functors `𝒪[0] ⊗^𝐋_𝒪 - ≅ 𝟭 D(𝒪)`. It is the commutativity constraint followed by the
right unit constraint, and both of these are natural.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitNatIso`: the left unit
  constraint as an isomorphism of functors.

## Main results

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso_naturality`: the naturality
  square of the left unit constraint.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  (T :
    letI : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
    letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
    letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
    DerivedTensorProduct X.O)

/-- **The left unit constraint `λ_A : 𝒪[0] ⊗^𝐋_𝒪 A ≅ A` is natural in `A`**: for
`a : A ⟶ B` in `D(𝒪)` the square

`(𝟙 ⊗ a) ≫ λ_B = λ_A ≫ a`

commutes. -/
theorem leftUnitIso_naturality {A B : DerivedModules X.O} (a : A ⟶ B) :
    letI : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
    letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
    letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
    (T.tensor.obj (unitObject X)).map a ≫ (T.leftUnitIso X B).hom =
      (T.leftUnitIso X A).hom ≫ a := by
  let : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
  let : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  let := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
  have hb := braidingIso_hom_naturality X T (𝟙 (unitObject X)) a
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at hb
  rw [leftUnitIso_eq, leftUnitIso_eq]
  simp only [Iso.trans_hom, Category.assoc]
  have hr : (T.tensor.map a).app (unitObject X) ≫ (T.rightUnitIso X B).hom =
      (T.rightUnitIso X A).hom ≫ a :=
    rightUnitIso_hom_naturality X T a
  rw [← Category.assoc, hb, Category.assoc, hr]

/-- **The unit constraint on the left as an isomorphism of functors:** `𝒪[0] ⊗^𝐋_𝒪 - ≅ 𝟭 D(𝒪)`. Its
components are `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso` and its naturality
is `leftUnitIso_naturality`. -/
def leftUnitNatIso :
    letI : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
    letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
    letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
    T.tensor.obj (unitObject X) ≅ 𝟭 (DerivedModules X.O) :=
  letI : HasSheafify X.J AddCommGrpCat.{u} := inferInstance
  letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.O
  NatIso.ofComponents (fun A => T.leftUnitIso X A) (fun {_ _} a => leftUnitIso_naturality X T a)

end DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

end
