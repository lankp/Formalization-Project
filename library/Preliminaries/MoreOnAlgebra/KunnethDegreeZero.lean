/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KunnethDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.CohomologyProduct
public import Preliminaries.MoreOnAlgebra.Tor.Products

/-!
# The Künneth formula in degree zero, in canonical form

Tensoring cocycles gives, for any two objects `K` and `L` of the derived category of modules over
a commutative ring, a canonical map

`Hⁱ(K) ⊗_R Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗^𝐋_R L)`

— the cohomology product of [Stacks, Tag 068H], which is
`RingTheory.TorProducts.cohomologyTensorProduct`. This file proves that **over a field, in degree
`i = j = 0`, that map is an isomorphism as soon as the cohomology of `K` and of `L` vanishes in
negative degrees**. That is the `q = 0` case of the Künneth formula for `⊗^𝐋`: the sum
`⨁_{p + q = 0} Hᵖ(K) ⊗ H^q(L)` of the general formula collapses to the single summand
`H⁰(K) ⊗ H⁰(L)` precisely under that vanishing, and what is proved here is that the surviving
summand maps isomorphically by the canonical product.

The route is the classical one. Over a field every complex of vector spaces is K-flat
(`CochainComplex.Kunneth.kFlat_of_field`), so `K ⊗^𝐋 L` is computed by the ordinary total tensor
complex of any two representatives, and every complex receives a quasi-isomorphism from the
complex of its own cohomology modules with zero differentials. Naturality of the cohomology
product in both variables reduces the claim to that case, where the degree-zero term of the
tensor complex is the single summand of bidegree `(0, 0)` because every other summand has a
vanishing factor.

## Implementation notes

*Why a canonical statement is the point.* An isomorphism of the two sides already exists in this
library, `CochainComplex.Kunneth.nonempty_derivedTensorHomologyIso`, but only as
`Nonempty (… ≅ …)`: it is built by choosing a basis of each cohomology module, and no
compatibility with the cohomology product — or with anything else — is asserted. A `Nonempty`
isomorphism of two groups says nothing about which elements of the target are hit by a given map
into it, so it cannot be used to prove that a specified family of elements spans. The statements
here are about `RingTheory.TorProducts.cohomologyTensorProduct` and
`CochainComplex.tensorHomology`, the maps given by tensoring cocycles, so they do carry that
information.

*Why the field.* The degree-zero statement is false over a general commutative ring: for
`R = ℤ`, `K = (ℤ --2--> ℤ)` in degrees `0` and `1` and `L = ℤ/2` in degree zero, the cohomology
of `K` and of `L` vanishes in negative degrees, `H⁰(K) = 0`, and yet
`H⁰(K ⊗^𝐋 L) = ℤ/2` is nonzero. The vanishing of the higher `Tor` of the base is what makes the
`p ≠ 0` summands of the general formula disappear, and it is a hypothesis of
[Stacks, Tag 0G08], where the base is a field.

*What this is not.* This is not [Stacks, Tag 0FXZ], the Künneth formula for Ext on a fibre
product of schemes, and it carries no tag. It is the algebraic ingredient of that tag's `q = 0`
case: the global Künneth conclusion of [Stacks, Tag 0FLQ] over an affine base identifies
`RΓ(X ×_A Y, K ⊠ M)` with `RΓ(X, K) ⊗^𝐋_A RΓ(Y, M)`, and passing from that identification of
objects of `D(A)` to the degree-zero statement about Hom groups is exactly an application of the
theorems below. The implementation notes of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Kunneth` record
which further
inputs that passage still needs.

## References

* [Stacks Project, Tag 068H](https://stacks.math.columbia.edu/tag/068H)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0G08](https://stacks.math.columbia.edu/tag/0G08)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace CochainComplex.Kunneth

variable {R : Type u} [CommRing R]

/-- Tensoring on the right by `X` is tensoring on the left by `X`, through the braiding. -/
private def flipTensorIsoTensorLeft (X : ModuleCat.{u} R) :
    (curriedTensor (ModuleCat.{u} R)).flip.obj X ≅
      (curriedTensor (ModuleCat.{u} R)).obj X :=
  NatIso.ofComponents (fun Y => β_ Y X) (fun f => by simp)

/-- Tensoring on the right by a fixed module preserves finite colimits. -/
local instance preservesFiniteColimits_flipTensor (X : ModuleCat.{u} R) :
    PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).flip.obj X) :=
  preservesFiniteColimits_of_natIso (flipTensorIsoTensorLeft X).symm

/-- A tensor product whose left factor is zero is zero. -/
theorem isZero_tensor_left {A B : ModuleCat.{u} R} (h : IsZero A) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.zero_tensor]

/-- A tensor product whose right factor is zero is zero. -/
theorem isZero_tensor_right {A B : ModuleCat.{u} R} (h : IsZero B) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 B) 0,
    MonoidalPreadditive.tensor_zero]

/-! ### Complexes with zero differentials

Tensor products of complexes with zero differentials have zero differentials, over any
commutative ring. Over a field, every complex receives a quasi-isomorphism from a complex with
zero differentials whose terms are its cohomology objects. -/

end CochainComplex.Kunneth

end
