/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedObjectProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived tensor products and base change

For a homomorphism `R → A` of commutative rings and `K, L ∈ D(R)`, the canonical derived tensor
products satisfy `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`.

## References

* [Stacks Project, Tag 068G](https://stacks.math.columbia.edu/tag/068G)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex.DerivedTensor
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

namespace RingTheory.TorProducts

attribute [local instance] HasDerivedCategory.standard

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The isomorphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, for a model `D` of derived
extension of scalars. -/
def derivedTensorBaseChangeIso (f : R →+* A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars f)
    (K L : DerivedCat R) :
    ((canonicalDerivedTensorProductFunctor A).obj (D.functor.obj K)).obj (D.functor.obj L) ≅
      D.functor.obj (((canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  (derivedExtensionScalarsTensorIso f (canonicalDerivedTensorProduct R).toGeneral
    (canonicalDerivedTensorProduct A).toGeneral D).iso.app (K, L)

end RingTheory.TorProducts

add_to_stacks 068G "Equation 15.64.0.1: the pairing `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` sending the
  classes of cocycles `k, l` to the class of `k ⊗ l`."
  RingTheory.TorProducts.cohomologyTensorProduct

add_to_stacks 068G "Equation 15.64.0.2: the canonical identification
  `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) = (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`."
  CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso
