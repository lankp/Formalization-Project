/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ExtFromStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Extensions.ExtFromStructureSheaf
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Morphisms from the structure sheaf and cohomology

For a module `ℱ` on a scheme `X` one has `Hom_{D(𝒪_X)}(𝒪_X, ℱ[i]) = Hⁱ(X, ℱ)`.

## Main definitions

* `derivedHomStructureSheafEquivCohomology`: this isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HasExt.standard

/-- The isomorphism of `Hom_{D(𝒪_X)}(𝒪_X, ℱ[i])` with the cohomology `Hⁱ(X, ℱ)`. -/
def derivedHomStructureSheafEquivCohomology (X : Scheme.{u}) (F : X.Modules) (i : ℕ) :
    Abelian.zExt (SheafOfModules.unit X.ringCatSheaf) F (i : ℤ) ≃+
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj F :=
  DCAG.Cohomology.SpaceModules.derivedHomEquivModuleCohomology X.ringCatSheaf F i

end AlgebraicGeometry
