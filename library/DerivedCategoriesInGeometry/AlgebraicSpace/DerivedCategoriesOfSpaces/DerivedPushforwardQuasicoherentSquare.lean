/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardQuasicoherentSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.DerivedExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineEtaleDerivedPushforwardSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionCollections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisPushforwardTag
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image on quasi-coherent modules and `Rf_*`

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`, with `X` and `Y`
quasi-compact with affine diagonal over `ℤ`.  [Stacks, Tag 0CSR] says that the right derived
functor `Φ` of `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` and the derived direct image `Rf_*` commute with
the comparison functors `D(QCoh(𝒪_-)) ⥤ D_QCoh(𝒪_-)` of [Stacks, Tag 08F1].  This file carries
out the source's proof.

## The proof

The square commutes through the canonical comparison
`DCAG.DerivedCoherator.pushforwardSquareComparison`, which is invertible exactly when the unit
`f_* I ⟶ Rf_* I` is invertible at every K-injective complex `I` of `QCoh(𝒪_X)`
(`AlgebraicGeometry.Space.derivedPushforwardSquareCommutes_iff`).  That condition, for every
`g : U ⟶ Z` with `Z` quasi-compact with affine diagonal, is the property `P(U)`,
`AlgebraicGeometry.Space.PushforwardComputesDerivedOnQuasicoherentKInjectives`, proved by the
induction principle of [Stacks, Tag 08GQ] in the collection of [Stacks, Tag 08GR] (2):

* **(3)(b)** For `U` affine, `g` is affine ([Stacks, Tag 08GB]) and every complex of
  quasi-coherent modules computes `Rg_*` ([Stacks, Tag 08GY]):
  `AlgebraicGeometry.Space.pushforwardComputesDerivedOnQuasicoherentKInjectives_of_isAffineSpace`.
* **The last paragraph.**  For `j : U ⟶ W` étale and `J` K-injective in `QCoh(𝒪_U)`, `j_* J` is
  K-injective in `QCoh(𝒪_W)` ([Stacks, Tag 08BJ]), and `P(U)` for `j` and `j ≫ g` shows that
  `g_*` computes `Rg_*` at `j_* J`:
  `AlgebraicGeometry.Space.pushforwardComputesDerivedAt_quasicoherentPushforward`.
* **(4)** For an elementary distinguished square `(U ⊆ W, V ⟶ W)`, the maps from a K-injective
  `I` to the direct images of K-injective resolutions of `I|_U` and `I|_V` span a distinguished
  triangle of `K(QCoh(𝒪_W))` whose third vertex is the direct image of a K-injective resolution of
  `I|_{U ×_W V}`: both it and the Mayer–Vietoris triangle of [Stacks, Tag 08GW] land in `D(𝒪_W)`
  with isomorphic first arrows (`AlgebraicGeometry.Space.exists_quasicoherentUnit_comp_eq`).
  Two out of three then gives `P(W)`:
  `AlgebraicGeometry.Space.pushforwardComputesDerivedOnQuasicoherentKInjectives_of_square`.

## Where [Stacks, Tag 08H1] enters

The source identifies `D(QCoh(𝒪_W))` with `D_QCoh(𝒪_W)` by [Stacks, Tag 08H1] before running the
induction, and so takes the Mayer–Vietoris triangle of `D(𝒪_W)` to be a triangle of
`D(QCoh(𝒪_W))`.  Here the identification is used exactly there: the third vertex of the triangle
of `K(QCoh(𝒪_W))` is recognised from its image in `D(𝒪_W)` because the derived inclusion is fully
faithful (`AlgebraicGeometry.Space.nonempty_iso_obj₃_of_square`).  The induction is stated with
that full faithfulness as an input,
`AlgebraicGeometry.Space.pushforwardComputesDerivedOnQuasicoherentKInjectives_of_fullyFaithful`.

## Implementation notes

`P(U)` is read on K-injective representatives: `g_*` computes `Rg_*` at a complex `M` when it
carries a K-injective resolution of `M` to a quasi-isomorphism
(`AlgebraicGeometry.Space.PushforwardComputesDerived`), which is independent of the chosen right
derived functor (`AlgebraicGeometry.Space.pushforwardComputesDerived_iff_isIso`).  Two out of
three is run in `K(QCoh(𝒪_W))` on the locus
`AlgebraicGeometry.Space.PushforwardComputesDerivedAt`, through the triangulated functor
`K(QCoh(𝒪_W)) ⥤ K(𝒪_W)`, so no triangulated structure on `Φ` is needed.

`HasDerivedCategory.standard` is a local instance, as it is where the comparison functor
`AlgebraicGeometry.Space.quasicoherentDerivedComparisonSchemeUniverse` of [Stacks, Tag 08F1] is
stated.

## References

* [Stacks Project, Tag 0CSR](https://stacks.math.columbia.edu/tag/0CSR)
* [Stacks Project, Tag 08H1](https://stacks.math.columbia.edu/tag/08H1)
* [Stacks Project, Tag 08GQ](https://stacks.math.columbia.edu/tag/08GQ)
* [Stacks Project, Tag 08GR](https://stacks.math.columbia.edu/tag/08GR)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GY](https://stacks.math.columbia.edu/tag/08GY)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 08F1](https://stacks.math.columbia.edu/tag/08F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] isGrothendieckAbelian_modules enoughInjectives_modules
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Complexes on which the direct image computes the derived direct image -/

section Computes

variable {W Z : AlgebraicSpaces B S hS} (g : W ⟶ Z)

/-- The total right derived functor `Rg_*` of the direct image of modules `g_*`. -/
abbrev derivedModulePushforwardTotal :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) :=
  haveI := hasRightDerivedFunctor_modulePushforward B S hS g
  ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The unit of `AlgebraicGeometry.Space.derivedModulePushforwardTotal`. -/
abbrev derivedModulePushforwardTotalUnit :
    (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ derivedModulePushforwardTotal B S hS g :=
  haveI := hasRightDerivedFunctor_modulePushforward B S hS g
  ((modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- `AlgebraicGeometry.Space.derivedModulePushforwardTotal` is a right derived functor of `g_*`,
with unit `AlgebraicGeometry.Space.derivedModulePushforwardTotalUnit`. -/
instance : (derivedModulePushforwardTotal B S hS g).IsRightDerivedFunctor
    (derivedModulePushforwardTotalUnit B S hS g)
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) := by
  have := hasRightDerivedFunctor_modulePushforward B S hS g
  dsimp only [derivedModulePushforwardTotal, derivedModulePushforwardTotalUnit]
  infer_instance

end Computes

end AlgebraicGeometry.Space

end
