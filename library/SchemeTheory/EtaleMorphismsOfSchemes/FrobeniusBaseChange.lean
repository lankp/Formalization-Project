/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FrobeniusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Preliminaries.DerivedCategories.Elementary

/-!
# Frobenius base change of an étale scheme over a ring

Let `p` be a prime number, let `A` be a commutative ring in which `p` vanishes and let
`F : A → A`, `a ↦ aᵖ`, be its Frobenius endomorphism. For a scheme `V` over `Spec A` the
Frobenius twist of `V` is the fibre product `V ×_{Spec A, Spec F} Spec A`, regarded as a scheme
over `Spec A` through its second projection, and the relative Frobenius of `V` is the canonical
morphism from `V` to that twist: the morphism whose first projection is the absolute Frobenius of
`V` and whose second projection is the structure morphism of `V`. When `V` is étale over `Spec A`
the relative Frobenius is an isomorphism, so the Frobenius twist of an étale `A`-scheme is
canonically isomorphic to it over `Spec A`; equivalently, the square formed by the absolute
Frobenius of `V`, the structure morphism of `V` and `Spec F` is Cartesian.

For `V` quasi-compact, quasi-separated and étale over `Spec A` that Cartesian square yields an
isomorphism

`RΓ(V, 𝒪_V) ⊗^L_{A, F} A ≅ RΓ(V, 𝒪_V)`

in `D(A)`, given cohomology and base change for the structure sheaf over an affine base.

## Main definitions

* `DCAG.EtaleFrobenius.derivedStructureSheaf` — the structure sheaf of a scheme, placed in
  degree zero of the unbounded derived category of its modules.

## Main results

* `DCAG.EtaleFrobenius.isIso_frobeniusTwistComparison` states that the relative Frobenius of an
  étale `A`-scheme is an isomorphism.

## References

* [Stacks Project, Tag 0EC9](https://stacks.math.columbia.edu/tag/0EC9)
* [Stacks Project, Tag 0EBS](https://stacks.math.columbia.edu/tag/0EBS)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0CC9](https://stacks.math.columbia.edu/tag/0CC9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

namespace DCAG.EtaleFrobenius

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] (p : ℕ) [Fact p.Prime] (hp0 : (p : A) = 0)
  {V : Scheme.{u}} (f : V ⟶ Spec (.of A))

/-- The structure sheaf of a scheme, as the object of the unbounded derived category of its
sheaves of modules concentrated in degree zero. -/
abbrev derivedStructureSheaf (W : Scheme.{u}) : DerivedCategory W.Modules :=
  (DerivedCategory.singleFunctor W.Modules 0).obj (SheafOfModules.unit W.ringCatSheaf)

end DCAG.EtaleFrobenius

end
