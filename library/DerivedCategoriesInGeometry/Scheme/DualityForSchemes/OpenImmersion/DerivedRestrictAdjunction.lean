/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.DerivedAdjunction
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.DerivedCategories.DerivedGlobalSections

/-!
# The derived adjunction `j^* ⊣ Rj_*` along an open immersion, at an arbitrary model

Let `j : X ⟶ Y` be an open immersion of schemes. Restriction of sheaves of modules along `j` is
exact, so it induces a functor `j^* : D(𝒪_Y) ⥤ D(𝒪_X)` with no derivation required, and its
right adjoint — direct image — has an unbounded right derived functor `Rj_* : D(𝒪_X) ⥤ D(𝒪_Y)`
because `𝒪_X`-modules form a Grothendieck abelian category and therefore have K-injective
resolutions ([Stacks, Tag 079Q]). This file constructs the adjunction `j^* ⊣ Rj_*` for an
arbitrary choice of model of the two derived categories, together with its restriction to full
subcategories and the resulting generation step of [Stacks, Tag 09IS] and [Stacks, Tag 0A9A].

## Main definitions

* `DCAG.Duality.OpenImmersion.derivedRestrict`: the functor `j^* : D(𝒪_Y) ⥤ D(𝒪_X)`.
* `DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction`: the adjunction
  `j^* ⊣ Rj_*`, at an arbitrary model of the derived categories.
* `DCAG.Duality.OpenImmersion.liftDerivedRestrictPushforwardAdjunction`: the same adjunction
  restricted to a pair of full subcategories preserved by the two functors.

## Main results

* `DCAG.Duality.OpenImmersion.isLeftAdjoint_derivedRestrict` and
  `DCAG.Duality.OpenImmersion.isRightAdjoint_derivedPushforward`: the two halves as instances.

## Implementation notes

No `@[stacks]` attribute is attached. The adjunction itself is the content of [Stacks, Tag 08DF]
only after one knows that `Rj_*` is extension by zero on complexes supported on a closed subset,
and [Stacks, Tag 0A9A] needs in addition [Stacks, Tag 09IR], [Stacks, Tag 09IM] and
[Stacks, Tag 08DP]. Tag 09IR is
`DCAG.Koszul.Truncation.hom_koszulObject_eq_zero_of_isIso_unit` and
`DCAG.Koszul.Truncation.isIso_unit_of_hom_koszulObject_eq_zero` in
`Scheme/DualityForSchemes/KoszulOrthogonality/AffineSituation.lean`; Tag 08DP is
`DCAG.Cohomology.ClosedSupportPerfect.isPerfect_derivedPushforward_of_closedSupport` in
`library/Preliminaries/CohomologyOfSheaves/PerfectComplexes/ClosedSupportPerfect.lean`.

`derivedRestrict` is `Functor.mapDerivedCategory` of restriction rather than a left derived
functor. The two agree for an exact functor, and `mapDerivedCategory` carries the
`Functor.CommShift` and `Functor.IsTriangulated` instances.

The adjunction is `DCAG.SmallDerivedCategory.derivedAdjunction` applied to
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction`, with additivity and exactness of
restriction from `library/Preliminaries/CohomologyOfSheaves/RestrictExact.lean`, `Rj_*` from
`DCAG.Duality.derivedPushforward` and its total-right-derived unit, and the K-injective
resolutions from `AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective`. The derived
category is an instance argument throughout, unlike the adjunctions elaborated under a file-level
`attribute [local instance] HasDerivedCategory.standard`, so the adjunction holds at the locally
small model of `library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, in which the
direct sums
of [Stacks, Tag 09IS] and [Stacks, Tag 0A9A] exist.

The subcategory form takes the two preservation facts as explicit hypotheses, in the style of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/Exactness.lean`, so that it
applies to
any pair of full subcategories preserved by `j^*` and `Rj_*`. For the pair `D_{QCoh,T}(𝒪_Y)`,
`D_{QCoh,T ∩ U}(𝒪_U)` of [Stacks, Tag 0A9A] they are discharged by
`AlgebraicGeometry.isQuasicoherent_derivedPushforward_affineLocal`,
`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs` and
`DCAG.DerivedQCoh.cohomologySupportedOn_derivedPushforward_scheme` (for `hpush`), and by
`DCAG.DerivedQCoh.cohomologySupportedOn_derivedRestrict` and
`DCAG.DerivedQCoh.isQuasicoherent_derivedRestrict` (for `hres`).

The abstract generation step that consumes this adjunction is
`CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_biprod_of_adjunction` in
`StacksFrontier/CategoryTheory/Triangulated/GeneratorAdjunction.lean`.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality.OpenImmersion

section

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- `j^* : D(𝒪_Y) ⥤ D(𝒪_X)`, the functor on unbounded derived categories induced by the exact
functor of restriction of sheaves of modules along an open immersion. -/
abbrev derivedRestrict : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  (Scheme.Modules.restrictFunctor j).mapDerivedCategory

/-- **The derived adjunction `j^* ⊣ Rj_*` along an open immersion of schemes**, at an arbitrary
model of the two derived categories. -/
def derivedRestrictPushforwardAdjunction :
    derivedRestrict j ⊣ DCAG.Duality.derivedPushforward j :=
  DCAG.SmallDerivedCategory.derivedAdjunction (Scheme.Modules.restrictAdjunction j)
    (Iso.refl _)
    ((DCAG.Duality.homotopyPushforward j).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
    (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X)

/-- `j^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a left adjoint. -/
instance isLeftAdjoint_derivedRestrict : (derivedRestrict j).IsLeftAdjoint :=
  (derivedRestrictPushforwardAdjunction j).isLeftAdjoint

/-- `Rj_* : D(𝒪_X) ⥤ D(𝒪_Y)` is a right adjoint. -/
instance isRightAdjoint_derivedPushforward :
    (DCAG.Duality.derivedPushforward j).IsRightAdjoint :=
  (derivedRestrictPushforwardAdjunction j).isRightAdjoint

end

/-! ### The adjunction between full subcategories -/

section Subcategories

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
  (A : ObjectProperty (DerivedCategory Y.Modules))
  (B : ObjectProperty (DerivedCategory X.Modules))
  (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
  (hpush : ∀ L : B.FullSubcategory,
    A ((DCAG.Duality.derivedPushforward j).obj L.obj))

/-- `j^*` restricted to a full subcategory `A ⊆ D(𝒪_Y)` whose image it sends into
`B ⊆ D(𝒪_X)`. -/
abbrev liftDerivedRestrict : A.FullSubcategory ⥤ B.FullSubcategory :=
  B.lift (A.ι ⋙ derivedRestrict j) hres

/-- `Rj_*` restricted to a full subcategory `B ⊆ D(𝒪_X)` whose image it sends into
`A ⊆ D(𝒪_Y)`. -/
abbrev liftDerivedPushforward : B.FullSubcategory ⥤ A.FullSubcategory :=
  A.lift (B.ι ⋙ DCAG.Duality.derivedPushforward j) hpush

/-- **The adjunction `j^* ⊣ Rj_*` between full subcategories.** If a strictly full subcategory
`A ⊆ D(𝒪_Y)` is carried into `B ⊆ D(𝒪_X)` by `j^*` and `B` is carried into `A` by `Rj_*`, then
the two restrictions are adjoint. This is
`CategoryTheory.Adjunction.restrictFullyFaithful` applied to
`derivedRestrictPushforwardAdjunction`. -/
def liftDerivedRestrictPushforwardAdjunction :
    liftDerivedRestrict j A B hres ⊣ liftDerivedPushforward j A B hpush :=
  Adjunction.restrictFullyFaithful (derivedRestrictPushforwardAdjunction j) A.fullyFaithfulι
    B.fullyFaithfulι (B.liftCompιIso (A.ι ⋙ derivedRestrict j) hres).symm
    (A.liftCompιIso (B.ι ⋙ DCAG.Duality.derivedPushforward j) hpush).symm

end Subcategories

end DCAG.Duality.OpenImmersion

end
