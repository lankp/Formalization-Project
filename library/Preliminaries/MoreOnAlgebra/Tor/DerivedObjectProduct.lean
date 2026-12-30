/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedObjectProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.BifunctorAssociator
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.CrossProduct.System
public import Preliminaries.MoreOnAlgebra.Tor.CrossProduct.DerivedProductAgreement
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle

@[expose] public noncomputable section

/-!
# Products on the Tor of a derived object along a ring map

Let `R → A` be a homomorphism of commutative rings and let `K, L ∈ D(R)`. Writing
`Torᴿₙ(K, A) = H⁻ⁿ(K ⊗ᴸ_R A)`, the cocycle pairing on the cohomology of a derived tensor
product over `A`, transported along the base-change identification
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, gives products

`Torᴿₙ(K, A) ⊗[A] Torᴿₘ(L, A) ⟶ Torᴿₙ₊ₘ(K ⊗ᴸ_R L, A)`.

## Main definitions

* `RingTheory.TorProducts.derivedTor` is `Torᴿₙ(-, A)` on `D(R)`, for a model of derived
  extension of scalars.
* `RingTheory.TorProducts.derivedTensorBaseChangeIso` is the base-change identification for the
  canonical derived tensor products.

## Implementation notes

The cohomology pairing is `RingTheory.TorProducts.cohomologyTensorProduct` and the
identification is `CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso`, for the
canonical derived tensor products `CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` on
`D(R)` and on `D(A)`; the model of derived extension of scalars is a parameter.

The pairing lands in degree `i + j` in cohomological indexing; Tor indexing is obtained from it
by the degree cast along `-n + -m = -(n + m)`.

Ring and module universes agree: the monoidal structure on `ModuleCat.{u} A` requires the module
universe to be the ring universe.

## References

* [The Stacks Project, Tag 068G](https://stacks.math.columbia.edu/tag/068G)
-/

open CategoryTheory MonoidalCategory CochainComplex.DerivedTensor

universe u

namespace RingTheory.TorProducts

attribute [local instance] HasDerivedCategory.standard

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The base-change identification
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, for the canonical derived tensor products of
`R` and of `A` and a model `D` of derived extension of scalars. -/
public noncomputable def derivedTensorBaseChangeIso (f : R →+* A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars f)
    (K L : DCAG.TorAmplitudeTriangle.DerivedCat R) :
    ((canonicalDerivedTensorProductFunctor A).obj (D.functor.obj K)).obj (D.functor.obj L) ≅
      D.functor.obj (((canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  (derivedExtensionScalarsTensorIso f (canonicalDerivedTensorProduct R).toGeneral
    (canonicalDerivedTensorProduct A).toGeneral D).iso.app (K, L)

end RingTheory.TorProducts

/-! ### The remaining content of Section 15.64 -/

add_to_stacks 068G "Equation 15.64.0.1: the pairing `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` sending the
  classes of cocycles `k, l` to the class of `k ⊗ l`."
  RingTheory.TorProducts.cohomologyTensorProduct

add_to_stacks 068G "Equation 15.64.0.2: the canonical identification
  `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) = (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`."
  CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso

end
