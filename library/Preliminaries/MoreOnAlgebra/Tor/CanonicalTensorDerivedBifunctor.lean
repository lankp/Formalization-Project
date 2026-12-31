/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/CanonicalTensorDerivedBifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft

/-!
# The canonical derived tensor product and the derived bifunctor

For a commutative ring `R`, the canonical derived tensor product of `D(R)`, the tensor product of
its monoidal structure and the derived bifunctor of the tensor product of modules agree at every
pair of objects.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor

section

variable (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- The canonical derived tensor product and the derived bifunctor of the tensor product of modules
are isomorphic at every pair of objects of `D(R)`. -/
theorem nonempty_canonicalTensorObj_iso_derivedBifunctorObj
    (Z₁ Z₂ : DerivedCategory (ModuleCat.{u} R)) :
    Nonempty ((((canonicalDerivedTensorProduct R).tensor).obj Z₁).obj Z₂ ≅
      ((KFlatBifunctor.derivedBifunctor
        (curriedTensor (ModuleCat.{u} R))).obj Z₁).obj Z₂) :=
  ⟨(((derivedBifunctorCanonicalTensorIso R).app Z₁).app Z₂).symm⟩

end

section Monoidal

attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [CommRing R]

/-- The tensor product `Z₁ ⊗ Z₂` of the symmetric monoidal structure on `D(R)` is the derived
bifunctor of the tensor product of modules at `(Z₁, Z₂)`. -/
def monoidalTensorObjIsoDerivedBifunctorObj
    (Z₁ Z₂ : DerivedCategory (ModuleCat.{u} R)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
    Z₁ ⊗ Z₂ ≅ ((KFlatBifunctor.derivedBifunctor
      (curriedTensor (ModuleCat.{u} R))).obj Z₁).obj Z₂ :=
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  let e := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    R).choose_spec.choose_spec.choose
  ((e.app Z₁).app Z₂) ≪≫ (nonempty_canonicalTensorObj_iso_derivedBifunctorObj R Z₁ Z₂).some

end Monoidal

end CochainComplex.DerivedTensor
