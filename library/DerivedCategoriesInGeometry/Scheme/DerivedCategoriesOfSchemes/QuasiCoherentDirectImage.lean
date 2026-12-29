/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QcqsQuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs

/-!
# Quasi-coherence of the unbounded derived direct image

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. Then `Rf_*` carries
`D_QCoh(𝒪_X)` into `D_QCoh(𝒪_S)`: the cohomology sheaves of `Rf_* E` are quasi-coherent as soon
as those of `E` are.

The proof is the one in the source. Quasi-coherence is local on `S` and derived direct image
commutes with restriction to an open, so one may assume `S` affine, and in particular
quasi-compact; that reduction is
`AlgebraicGeometry.isQuasicoherent_derivedPushforward_of_compactTarget`, and what is proved here
is the hypothesis it consumes. With `S` quasi-compact, three steps:

* On a module `M` placed in a single degree `n`, the cohomology `H^m(Rf_*(M[n]))` is the
  classical higher direct image `R^{m-n}f_* M`, quasi-coherent by [Stacks, Tag 01XJ], for
  `m ≥ n`; and zero for `m < n`, because `Rf_*` preserves a lower cohomological bound.
* On an object of `D(𝒪_X)` living in a bounded range of degrees, quasi-coherence follows by
  induction on the length of that range, splitting off one cohomology sheaf at a time with the
  canonical truncation triangle and using that the quasi-coherent modules form a weak Serre
  subcategory.
* An object bounded only below is handled by discarding what lies above the degree in question:
  `Rf_*(τ_{≥ b+1}E)` lies in degrees `≥ b + 1`, again because `Rf_*` preserves lower bounds, so
  `H^i(Rf_* E) = H^i(Rf_*(τ_{≤ b}E))` for `i ≤ b - 1`, and `τ_{≤ b}E` is bounded. A general
  object is handled by discarding what lies below: `Rf_*(τ_{≤ c}E)` lies in degrees `≤ c + N - 1`
  by [Stacks, Tag 08D5] part (2), so `H^i(Rf_* E) = H^i(Rf_*(τ_{≥ c+1}E))` once `c + N - 1 < i`,
  and `τ_{≥ c+1}E` is bounded below.

The last step is where part (2) enters, and it is the reason that part is stated for an
arbitrary upper bound `b` rather than for `b = 0`: the truncation `τ_{≤ c}E` whose image has to
be bounded moves with the degree `i` being tested.

## Main results

* `AlgebraicGeometry.isGE_derivedPushforward_obj_modules`: `Rf_*` preserves a lower
  cohomological bound.
* `AlgebraicGeometry.isQuasicoherent_derivedPushforward`: **[Stacks, Tag 08D5] part (1)**.

## Implementation notes

The three abstract steps are phrased with `DerivedCategoryB.derivedCategoryB Q` as the
conclusion, i.e. with quasi-coherence of *every* cohomology object, rather than degree by degree:
the triangle step of the induction is the five-term exact sequence of the weak Serre condition
and it needs three consecutive degrees of the two outer vertices at once.

Preservation of a lower bound by `Rf_*` is
`DCAG.SmallDerivedCategory.isGE_obj_of_isGE`, whose hypothesis — that the
structure map of the derived functor is invertible at the K-injective complexes — is
`isIso_derivedPushforwardUnit_app_of_isKInjective` of
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces`, `Rf_*` being by construction computed by
K-injective resolutions.

The comparison of `H^m(Rf_*(M[n]))` with `R^{m-n}f_* M` is
`DCAG.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso`, at the degreewise pushforward
`RingedSpaceModuleAdjunction.modulePushforward f.toLRSHom.toShHom`. That functor is
`AlgebraicGeometry.Scheme.Modules.pushforward f` — the two spellings of the category of
`𝒪_X`-modules, and of pushforward along `f`, are definitionally equal — so [Stacks, Tag 01XJ] in
the shape `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived` applies
to it directly.

`HasDerivedCategory.standard` is installed with a raised priority, not because another model is
wanted but because the import closure of
`DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre` carries the
locally small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` as a global instance,
and with the two in play at equal priority instance search no longer resolves
`HasDerivedCategory.{u + 1} X.Modules`. [Stacks, Tag 0D5W] and [Stacks, Tag 0BKJ], hence part (2),
are stated in the standard model, so that is the model here.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit
  isIso_derivedPushforwardUnit_app_of_isKInjective)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **The unbounded derived direct image preserves a lower cohomological bound.** If `E` lies in
degrees `≥ c` then so does `Rf_* E`, for an arbitrary morphism of schemes.

`Rf_*` is computed by K-injective resolutions, which is the hypothesis of
`DCAG.SmallDerivedCategory.isGE_obj_of_isGE`. -/
theorem isGE_derivedPushforward_obj_modules (E : DerivedCategory.{u + 1} X.Modules) (c : ℤ)
    (hE : E.IsGE c) : ((derivedPushforward f.toLRSHom.toShHom).obj E).IsGE c :=
  DCAG.SmallDerivedCategory.isGE_obj_of_isGE
    (modulePushforward f.toLRSHom.toShHom) (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom) E c hE

/-- **Stacks 08D5, part (1).** Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of
schemes. The unbounded derived direct image `Rf_*` carries `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_S)`: the
cohomology sheaves of `Rf_* E` are quasi-coherent for every object `E` of `D(𝒪_X)` whose
cohomology sheaves are.

Quasi-coherence is local on the target and `Rf_*` commutes with restriction to an open, which is
`AlgebraicGeometry.isQuasicoherent_derivedPushforward_of_compactTarget`; the affine case is
`preservesQuasicoherentOnCompactTarget`. -/
@[stacks 08D5 "quasi_coherent_direct_image"]
theorem isQuasicoherent_derivedPushforward [QuasiCompact f] [QuasiSeparated f]
    (E : QuasicoherentDerivedCategory X) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf)
      ((RingedSpace.derivedPushforward f.toLRSHom.toShHom).obj E.obj) :=
  isQuasicoherent_derivedPushforward_of_compactTarget preservesQuasicoherentOnCompactTarget f E

end AlgebraicGeometry

end
