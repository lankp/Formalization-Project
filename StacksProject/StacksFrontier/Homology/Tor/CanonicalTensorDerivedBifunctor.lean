/-
This file is part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316,
released under Apache 2.0 license as described in the file LICENSE.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Homology.DerivedCategory.DerivedTensorPairwiseComparison
public import StacksFrontier.Homology.DerivedCategory.Monoidal.Basic
public import StacksFrontier.Homology.Tor.DerivedTensorComparisonLeft

/-!
# The canonical derived tensor product of `D(R)` is the K-flat derived bifunctor

Over a commutative ring `R`, the canonical derived tensor product
`CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` and the derived bifunctor
`CochainComplex.KFlatBifunctor.derivedBifunctor` of the curried tensor product are isomorphic
bifunctors on `D(R)`, by `CochainComplex.DerivedTensor.derivedBifunctorCanonicalTensorIso`: both
are liftings of the single bifunctor `(K, L) ↦ Q(K ⊗_R L)` on K-flat complexes. This file draws
the consequences at objects.

Everything is stated for an arbitrary model of `D(R)`, except
`CochainComplex.DerivedTensor.monoidalTensorObjIsoDerivedBifunctorObj`, which is read at the
standard model, the one at which the symmetric monoidal structure on `D(R)` is constructed.

## Main definitions

* `CochainComplex.DerivedTensor.monoidalTensorObjIsoDerivedBifunctorObj`: the tensor product of
  the symmetric monoidal structure on `D(R)` is isomorphic to `derivedBifunctor` at every pair of
  objects.

## Main results

* `CochainComplex.DerivedTensor.exists_kFlat_iso`: every object of `D(R)` is isomorphic to the
  image of a K-flat complex.
* `CochainComplex.DerivedTensor.nonempty_canonicalTensorObj_iso_derivedBifunctorObj`: the two
  bifunctors agree at every pair of objects up to isomorphism.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks Project, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor

section

variable (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Every object of `D(R)` is isomorphic to the image under `DerivedCategory.Q` of a K-flat
complex. -/
theorem exists_kFlat_iso (Z : DerivedCategory (ModuleCat.{u} R)) :
    ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
      CochainComplex.KFlat.{u, u} K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z) := by
  obtain ⟨K, f, hK, -, hf, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
      ((DerivedCategory.Q (C := ModuleCat.{u} R)).objPreimage Z)
  have : QuasiIso f := hf
  exact ⟨K, hK, ⟨asIso (DerivedCategory.Q.map f) ≪≫
    DerivedCategory.Q.objObjPreimageIso Z⟩⟩

/-- The canonical derived tensor product and the derived bifunctor
`CochainComplex.KFlatBifunctor.derivedBifunctor` of the curried tensor product are isomorphic at
every pair of objects of `D(R)`. -/
theorem nonempty_canonicalTensorObj_iso_derivedBifunctorObj
    (Z₁ Z₂ : DerivedCategory (ModuleCat.{u} R)) :
    Nonempty ((((canonicalDerivedTensorProduct R).tensor).obj Z₁).obj Z₂ ≅
      ((KFlatBifunctor.derivedBifunctor
        (curriedTensor (ModuleCat.{u} R))).obj Z₁).obj Z₂) :=
  ⟨(((derivedBifunctorCanonicalTensorIso R).app Z₁).app Z₂).symm⟩

end

section Monoidal

-- `DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory` is stated for the
-- standard model of `D(R)`.
attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [CommRing R]

/-- For the symmetric monoidal structure
`DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory` on `D(R)`, the tensor
product `Z₁ ⊗ Z₂` is isomorphic to `CochainComplex.KFlatBifunctor.derivedBifunctor` of the curried
tensor product at `(Z₁, Z₂)`. -/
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

end
