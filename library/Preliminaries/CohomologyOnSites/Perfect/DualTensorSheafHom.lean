/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedUnitorCoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring with the dual of a perfect object computes derived internal Hom

Let `(C, O)` be a ringed site and let `K` be a perfect object of `D(O)`, with dual
`K^∨ = RSheafHom(K, O)` (`AlgebraicGeometry.RingedSite.derivedDual`). For every object `M` of `D(O)`
the canonical map

`M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)`

is an isomorphism, natural in `M` and in `K`. This map is
`AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom`: the composition `RSheafHom(O, M) ⊗^L
RSheafHom(K, O) ⟶ RSheafHom(K, M)`, after `M` is identified with `RSheafHom(O, M)`. It is invertible
by `AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`: the question is
local on the site, so `K` may be taken strictly perfect, and then the two sides are computed
degreewise.

A perfect object is also its own bidual, by
`AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso`: the canonical map as an isomorphism,
  for perfect `K`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_hom`: the isomorphism is the
  canonical map.
* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality`: the isomorphism is natural
  in `M`.
* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality_dual`: it is
  contravariantly natural in `K`, between perfect objects.

## Implementation notes

The derived tensor product is `DCAG.SheafOfModules.canonicalDerivedTensorProduct`, and the derived
internal Hom is `AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor`.
`canonicalRingedSiteDerivedTensorProduct` is the same derived tensor product as a
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`, the form in which the unit and commutativity
constraints are stated.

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
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- The canonical derived tensor product of a ringed site, as a derived tensor product over its
structure sheaf, the form in which the unit constraint is stated. Its bifunctor is
`DCAG.SheafOfModules.derivedTensorProductFunctor`. -/
abbrev canonicalRingedSiteDerivedTensorProduct :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct X.O :=
  DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u} X)

/-- **Tensoring with the dual of a perfect object is derived internal Hom.** Let `(C, O)` be a
ringed site, let `K` be a perfect object of `D(O)` with dual `K^∨ = RSheafHom(K, O)`, and let `M` be
an arbitrary object of `D(O)`. Then the canonical map

`M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)`

([Stacks, Tag 08JD]), `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom` at the canonical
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
/-- The isomorphism `M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M)` is the canonical map
`derivedTensorDualToSheafHom`. -/
@[simp]
theorem derivedDualTensorSheafHomIso_hom
    (K M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    (derivedDualTensorSheafHomIso X K M hK).hom =
      derivedTensorDualToSheafHom X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K M :=
  rfl

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- **The isomorphism `M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M)` is natural in `M`**, by
`derivedTensorDualToSheafHom_naturality`. -/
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
/-- **The isomorphism `M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M)` is contravariantly natural in `K`.** For a
morphism `g : K' ⟶ K` of perfect objects, the square comparing the two isomorphisms commutes,
by `derivedTensorDualToSheafHom_naturality_source`. -/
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
