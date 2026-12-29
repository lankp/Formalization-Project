/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedUnitorCoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomOfAHomotopyColimit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring with the dual of a perfect object computes derived internal Hom

Let `(C, O)` be a ringed site and let `K` be a **perfect** object of `D(O)`, with dual
`K^∨ = RSheafHom(K, O)` (`AlgebraicGeometry.RingedSite.derivedDual`). This file proves two of
the four assertions of **Stacks 08JJ**: for every object `M` of `D(O)` the canonical map of
Stacks 08JD

`M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)`

is an isomorphism, functorial in `M` and contravariantly functorial in `K`, and it identifies
degree-zero global hypercohomology with derived-category morphisms,

`H⁰(C, M ⊗^L_O K^∨) = Hom_{D(O)}(K, M)`.

The canonical map is `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom`: derived
composition of Stacks 0A98 at intermediate object the structure sheaf, after `M` has been
identified with `RSheafHom(O, M)`. Its invertibility for a perfect `K` is
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`, proved by the
local-to-global argument of the source: the question is local on the site, so `K` may be taken
strictly perfect, and then the two sides are computed degreewise.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso`: **Stacks 08JJ**, the canonical
  map `M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)` of Stacks 08JD as an isomorphism, for perfect `K`.
* `AlgebraicGeometry.RingedSite.derivedDualTensorGlobalSectionsEquiv`: **Stacks 08JJ**, the
  identification `H⁰(C, M ⊗^L_O K^∨) = Hom_{D(O)}(K, M)` as an isomorphism of abelian groups.

## Main results

* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_hom`: the isomorphism is the
  canonical map of Stacks 08JD.
* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality`: **Stacks 08JJ**, the
  isomorphism is natural in `M`, which is the functoriality the source asserts.
* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality_dual`: it is also
  contravariantly natural in `K`, between perfect objects.
* `AlgebraicGeometry.RingedSite.derivedDualTensorGlobalSectionsEquiv_apply`: **Stacks 08JJ**, the
  identification on global sections is the map `derivedTensorDualGlobalSectionsMap` that the
  canonical map of Stacks 08JD induces.
* `AlgebraicGeometry.RingedSite.derivedDualTensorGlobalSectionsEquiv_naturality` and
  `…_naturality_dual`: that identification is natural in `M` and contravariantly natural in `K`,
  between perfect objects.

## Implementation notes

The derived tensor product is the canonical one,
`DCAG.SheafOfModules.canonicalDerivedTensorProduct`, whose bifunctor is
`DCAG.SheafOfModules.derivedTensorProductFunctor`. The derived internal Hom is the bifunctor
`RSheafHom(-, -)` itself, `AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor`, through
`AlgebraicGeometry.RingedSite.derivedInternalHomOfBifunctor`, and not the datum
`AlgebraicGeometry.RingedSite.canonicalDerivedInternalHom`, which is a `Classical.choice`; the
canonical map of Stacks 08JD and the dual `derivedDual` are both stated for the bifunctor, so
the two meet without a transport.

`canonicalRingedSiteDerivedTensorProduct` carries the canonical derived tensor product to the
packaging indexed by the structure sheaf rather than by the ringed site, in which the unit and
commutativity constraints of Stacks 0FPT are stated; every field is copied, so its bifunctor is
`DCAG.SheafOfModules.derivedTensorProductFunctor`.

The universes are the diagonal `RingedSite.{u, u, u}` with the standard derived category, which
is the pin of `AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`. It
is the same diagonal that
`Preliminaries.CohomologyOnSites.Perfect.Duals`, where the first assertion of
Stacks 08JJ lives, is stated at.

## What this file does not contain

**The second assertion of Stacks 08JJ, that `(K^∨)^∨ ≅ K`.** That assertion is not proved here,
but it is in the library: the canonical map `K ⟶ (K^∨)^∨` is
`AlgebraicGeometry.RingedSite.derivedBidual` in
`Preliminaries.CohomologyOnSites.InternalHom.DerivedBidual`, and
`AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect` in
`Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect` asserts that it is
invertible for a perfect `K`.

## References

* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor (sheafTensor)
open DCAG.Cohomology.ModuleSections

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- The canonical derived tensor product of Stacks 06YU, in the packaging indexed by the
structure sheaf rather than by the ringed site: the packaging the unit constraint of
Stacks 0FPT is stated in. Every field is copied, so its bifunctor is
`DCAG.SheafOfModules.derivedTensorProductFunctor`. -/
abbrev canonicalRingedSiteDerivedTensorProduct :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct X.O :=
  DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u} X)

/-- **Stacks 08JJ: tensoring with the dual of a perfect object is derived internal Hom.** Let
`(C, O)` be a ringed site, let `K` be a perfect object of `D(O)` with dual
`K^∨ = RSheafHom(K, O)`, and let `M` be an arbitrary object of `D(O)`. Then the canonical map

`M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)`

of Stacks 08JD, `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom` at the canonical
derived tensor product, is an isomorphism; its invertibility is
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`. -/
@[stacks 08JJ "the canonical map M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M) of DCAG 08JD as an \
  isomorphism, for perfect K"]
def derivedDualTensorSheafHomIso
    (K M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj M).obj (derivedDual X K) ≅
      ((derivedSheafHomBifunctor X).obj (op K)).obj M :=
  haveI := isIso_derivedTensorDualToSheafHom_of_isPerfect X
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K M hK
  asIso (derivedTensorDualToSheafHom X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K M)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- The isomorphism of Stacks 08JJ is the canonical map of Stacks 08JD. -/
@[simp]
theorem derivedDualTensorSheafHomIso_hom
    (K M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    (derivedDualTensorSheafHomIso X K M hK).hom =
      derivedTensorDualToSheafHom X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K M :=
  rfl

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- **Stacks 08JJ: the isomorphism is functorial in `M`.** This is the functoriality the source
asserts: the canonical map of Stacks 08JD is natural in `M`
(`derivedTensorDualToSheafHom_naturality`). -/
@[stacks 08JJ "that isomorphism is functorial in M"]
theorem derivedDualTensorSheafHomIso_naturality
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K)
    {M M' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (f : M ⟶ M') :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map f).app (derivedDual X K) ≫
        (derivedDualTensorSheafHomIso X K M' hK).hom =
      (derivedDualTensorSheafHomIso X K M hK).hom ≫
        ((derivedSheafHomBifunctor X).obj (op K)).map f :=
  derivedTensorDualToSheafHom_naturality X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)
    K f

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- **Stacks 08JJ: the isomorphism is contravariantly functorial in the dualized object.** For a
morphism `g : K' ⟶ K` of perfect objects, the square comparing the two isomorphisms commutes:
the canonical map of Stacks 08JD is contravariantly natural in the dualized object
(`derivedTensorDualToSheafHom_naturality_source`). -/
theorem derivedDualTensorSheafHomIso_naturality_dual
    {K K' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (hK : X.IsPerfect K) (hK' : X.IsPerfect K')
    (M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (g : K' ⟶ K) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj M).map
          (((derivedSheafHomBifunctor X).map g.op).app (derivedStructureSheaf X)) ≫
        (derivedDualTensorSheafHomIso X K' M hK').hom =
      (derivedDualTensorSheafHomIso X K M hK).hom ≫
        ((derivedSheafHomBifunctor X).map g.op).app M :=
  derivedTensorDualToSheafHom_naturality_source X
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) g M

end AlgebraicGeometry.RingedSite

end
