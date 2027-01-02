/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ToTensorCurriedCommShift
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product on a ringed site exists

Let `(C, O)` be a ringed site. The derived tensor product of sheaves of `O`-modules exists: a
bifunctor on the unbounded derived category `D(Mod(O))`, exact in each variable, with a natural map
to the total tensor product that is an isomorphism if one of the two complexes is K-flat. These data
are recorded by `DCAG.SheafOfModules.DerivedTensorProduct`. They are constructed as follows:

* the bifunctor `DCAG.SheafOfModules.derivedTensorBifunctor` descends the total tensor product of
  complexes, along the K-flat complexes in one variable and along all complexes in the other;
* its comparison with the total tensor product on a K-flat factor is natural in both variables,
  `DCAG.SheafOfModules.kFlatComparison_naturality`;
* the canonical map `K ⊗^L L ⟶ Tot(K ⊗ L)`, `DCAG.SheafOfModules.toTensor`, does not depend on the
  resolution (`toTensor_comp_of_kFlat`) and is invertible if a factor is K-flat;
* the bifunctor commutes with the shifts in both variables,
  `DCAG.SheafOfModules.instCommShift₂IntDerivedTensorBifunctor`, and with these commutations it is
  exact in each variable, `derivedTensorBifunctor_isTriangulated_obj` and
  `derivedTensorBifunctor_isTriangulated_flipObj`.

## Main definitions

* `DCAG.SheafOfModules.canonicalDerivedTensorProduct`: the one built by
  `DCAG.SheafOfModules.derivedTensorProductOfExact`, opaque to the kernel (`irreducible_def`).
* `DCAG.SheafOfModules.derivedTensorProductFunctor`: its bifunctor.

## Implementation notes

The objects of the site live in a universe `c`, independent of the universe `u` of its morphisms, of
its structure sheaf and of its modules, as for the small étale site of an algebraic space.
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` is the construction for a site in one
universe. If `c ≠ u`, sheafification and local bijectivity for `AddCommGrpCat.{u}` are hypotheses;
on an essentially `u`-small site Mathlib's `hasSheafifyEssentiallySmallSite` and
`GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall` supply them.

`canonicalDerivedTensorProduct` is an `irreducible_def`, because with a transparent body the kernel
unfolds the construction down to tensor products of modules when it compares two forms of a derived
tensor product. `canonicalDerivedTensorProduct_def` is its defining equation.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))]

/-- The canonical derived tensor product of sheaves of modules on a ringed site, with its
natural map to the ordinary total tensor product, K-flat comparisons, and exactness in both
variables.  The objects of the site live in a universe of their own.

It is the construction `DCAG.SheafOfModules.derivedTensorProductOfExact`, made opaque with
`irreducible_def`; `canonicalDerivedTensorProduct_def` is the defining equation. -/
@[stacks 06YU "the derived tensor product, at a site whose objects form a type in an arbitrary \
universe while its morphisms, structure sheaf and modules lie in one universe"]
irreducible_def canonicalDerivedTensorProduct : DerivedTensorProduct.{c, u, u, d} X :=
  derivedTensorProductOfExact X inferInstance (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (toTensorCurried_commShift₂Int X)

/-- The bifunctor of the canonical derived tensor product is
`DCAG.SheafOfModules.derivedTensorBifunctor`. -/
theorem canonicalDerivedTensorProduct_tensor :
    (canonicalDerivedTensorProduct.{c, u, d} X).tensor = derivedTensorBifunctor X :=
  congrArg DerivedTensorProduct.tensor (canonicalDerivedTensorProduct_def X)

/-- The derived tensor bifunctor on the unbounded derived category of `X`. -/
abbrev derivedTensorProductFunctor :=
  (canonicalDerivedTensorProduct.{c, u, d} X).tensor

end DCAG.SheafOfModules

end
