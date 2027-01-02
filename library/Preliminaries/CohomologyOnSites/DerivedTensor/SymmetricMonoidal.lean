/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/
InvertibleDerivedSheafHomCounitOnASite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the symmetric monoidal
structure; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence

/-!
# The derived category of a ringed site as a symmetric monoidal category

Let `(C, O)` be a ringed site. The derived category `D(O)` is symmetric monoidal, and its
tensor product is the bifunctor `DCAG.SheafOfModules.derivedTensorProductFunctor` itself.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorMonoidal`: the monoidal structure.
* `AlgebraicGeometry.RingedSite.derivedTensorSymmetric`: its symmetry.
* `AlgebraicGeometry.RingedSite.derivedTensorBraiding`: the isomorphism `A ⊗ᴸ B ≅ B ⊗ᴸ A`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The monoidal structure on `D(O)` with tensor product `- ⊗ᴸ -`. -/
@[instance_reducible]
def derivedTensorMonoidal :
    MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :=
  DCAG.SheafOfModules.DerivedMonoidal.reseatedDerivedMonoidal X.O
    (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u}
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X))

/-- The symmetry of the monoidal category `D(O)`. -/
@[instance_reducible]
def derivedTensorSymmetric :
    letI := derivedTensorMonoidal X
    SymmetricCategory (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :=
  letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.O
  letI := DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric X.O
  MonoidalCategory.reseatSymmetric
    (DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso X.O _)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.O)

/-- The commutativity constraint `A ⊗ᴸ B ≅ B ⊗ᴸ A`. -/
def derivedTensorBraiding (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj A).obj B ≅
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj B).obj A :=
  letI := derivedTensorMonoidal X
  letI := derivedTensorSymmetric X
  β_ A B

/-- The commutativity constraint is natural in the first variable. -/
theorem derivedTensorBraiding_naturality_left
    {A A' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : A ⟶ A')
    (B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map f).app B ≫
        (derivedTensorBraiding X A' B).hom =
      (derivedTensorBraiding X A B).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj B).map f := by
  let := derivedTensorMonoidal X
  let := derivedTensorSymmetric X
  exact BraidedCategory.braiding_naturality_left f B

/-- The commutativity constraint is natural in the second variable. -/
theorem derivedTensorBraiding_naturality_right
    (A : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {B B' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (g : B ⟶ B') :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj A).map g ≫
        (derivedTensorBraiding X A B').hom =
      (derivedTensorBraiding X A B).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map g).app A := by
  let := derivedTensorMonoidal X
  let := derivedTensorSymmetric X
  exact BraidedCategory.braiding_naturality_right A g

end AlgebraicGeometry.RingedSite

end
