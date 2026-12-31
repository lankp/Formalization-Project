/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalCompleteIntersection
import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalization

/-!
# Gorenstein algebras after an extension of the ground field

Let `R` be a Gorenstein algebra over a field `k` and `K/k` a finitely generated extension of fields.
Then `R ⊗_k K` is Gorenstein.

## Main results

* `Dualizing.isGorensteinRing_tensorProduct_of_essFiniteType_fieldExtension`: the statement above.

## Implementation notes

That `R ⊗_k K` is Noetherian follows; it is a `letI` in the statement, since `IsGorensteinRing`
needs it. The four other axioms of a formal fibre property are in
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinFormalFibreAxioms`.

## References

* [Stacks Project, Tag 0BJN](https://stacks.math.columbia.edu/tag/0BJN)
* [Stacks Project, Tag 0DWA](https://stacks.math.columbia.edu/tag/0DWA)
* [Stacks Project, Tag 00SS](https://stacks.math.columbia.edu/tag/00SS)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Let `R` be a Gorenstein algebra over a field `k` and `K/k` a finitely generated extension of
fields. Then `R ⊗_k K` is Gorenstein. -/
@[stacks 0BJN "gorenstein_field_extension"]
theorem isGorensteinRing_tensorProduct_of_essFiniteType_fieldExtension
    {k : Type u} {R : Type v} {K : Type w}
    [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
    [IsNoetherianRing R] [Algebra.EssFiniteType k K]
    (hR : IsGorensteinRing R) :
    letI : IsNoetherianRing (R ⊗[k] K) :=
      Algebra.EssFiniteType.isNoetherianRing R (R ⊗[k] K)
    IsGorensteinRing (R ⊗[k] K) := by
  let : IsNoetherianRing (R ⊗[k] K) := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[k] K)
  obtain ⟨C, M, _, hC, _, _⟩ :=
    DCAG.EssFiniteType.exists_isGlobalCompleteIntersectionOver_isLocalization_tensorProduct
      k K R
  have : Algebra.IsRelativeGlobalCompleteIntersection k C :=
    Algebra.IsRelativeGlobalCompleteIntersection.of_isGlobalCompleteIntersectionOver k C hC
  have : Algebra.IsRelativeGlobalCompleteIntersection R (R ⊗[k] C) :=
    Algebra.IsRelativeGlobalCompleteIntersection.baseChange k C R (R ⊗[k] C)
  have hlci : RingHom.IsLocalCompleteIntersection (algebraMap R (R ⊗[k] C)) :=
    RingHom.IsLocalCompleteIntersection.of_isRelativeGlobalCompleteIntersection
  have : Algebra.FiniteType R (R ⊗[k] C) := RingHom.finiteType_algebraMap.mp hlci.1
  have : IsNoetherianRing (R ⊗[k] C) := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] C)
  have hGC : IsGorensteinRing (R ⊗[k] C) :=
    isGorensteinRing_of_isLocalCompleteIntersection (algebraMap R (R ⊗[k] C)) hlci hR
  exact isGorensteinRing_of_isLocalization hGC
    (Algebra.algebraMapSubmonoid (R ⊗[k] C) M) (R ⊗[k] K)

end Dualizing
