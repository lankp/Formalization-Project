/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/UFDExtensionInvertibleGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Order.Preorder.Finite
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Preliminaries.SheavesOfModules.CoherentOfFiniteType.Basis
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.Descent.ZariskiModuleChartComparison

/-!
# Extending an invertible module across a factorial locus: the Noetherian case

Let `X` be a Noetherian scheme and `U ⊆ X` an open subscheme such that the local ring
`𝒪_{X, x}` is a unique factorization domain at every point `x` outside `U`. Then every invertible
`𝒪_U`-module is the restriction of an invertible `𝒪_X`-module. This is
[Stacks, Tag 0BD9](https://stacks.math.columbia.edu/tag/0BD9) with `X` Noetherian in place of
locally Noetherian; see "What is and is not proved" below.

## The argument

The source extends `ℒ` over one affine chart at a time and assembles the chart extensions with
Zorn's lemma, after a reduction to the case in which `U` is schematically dense. With `X`
quasi-compact the assembly is instead a **Noetherian induction** on the open `U`: the opens of a
Noetherian space satisfy the ascending chain condition, so one may induct on `U` with the
inductive hypothesis available at every strictly larger open.

The induction, `DCAG.UFDExtensionGlobal.exists_isInvertible_restrict_iso`, is run on sheaves of
`𝒪_X`-modules rather than on sheaves on the open subschemes: the statement proved is that a sheaf
of `𝒪_X`-modules whose restriction to `U` is invertible agrees on `U` with a globally invertible
one. That is no loss, because `ℒ` on `U` is the restriction of its own pushforward
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorAdjCounitIso`), and it keeps every object in a
single category, so no transport along an isomorphism of schemes is needed.

One step of the induction, for `U ≠ ⊤`:

* pick `x ∉ U` and an affine open `W ∋ x`;
* `W` is Noetherian affine and `W ∖ (U ⊓ W)` consists of points outside `U`, so the affine-chart
  step `AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isAffine_of_uniqueFactorization` —
  which is where Tag 0BD8 and the unique factorization hypothesis are used — extends the
  restriction of `N` to `U ⊓ W` to an invertible module `M` on `W`;
* `N` on `U` and the pushforward of `M` on `W` are isomorphic over `U ⊓ W`, so they glue:
  `DCAG.UFDExtensionGlobal.exists_restrict_iso_two` produces a sheaf of `𝒪_X`-modules `G`
  restricting to `N` on `U` and to `M` on `W`;
* `G` is invertible on `U ⊔ W`, because invertibility is local on the base
  (`DCAG.UFDExtensionGlobal.isInvertible_restrict_sup`), and `U ⊔ W` is strictly larger than
  `U` since it contains `x`. The inductive hypothesis applied to `U ⊔ W` and `G` finishes.

In the base case `U = ⊤` the module `N` is itself invertible, again because invertibility is
local on the base.

## The two-chart glueing

The glueing is the two-chart case of Tag 00AM: a `DCAG.SheafOfModules.OModuleGlueData`
indexed by `ULift Bool`, whose comparison isomorphism across the two charts is the sections
equivalence `AlgebraicGeometry.localAppEquiv` of the given isomorphism of the restrictions to
`U₀ ⊓ U₁`, and the identity on the diagonal. The restriction law and the cocycle condition reduce
case by case to the naturality (`AlgebraicGeometry.localAppFun_naturality`) and the functoriality
(`AlgebraicGeometry.localAppFun_comp`) of that sections equivalence, together with the two
round-trip identities of a linear equivalence. The comparison of the glued sheaf with the two
given ones is `DCAG.SheafOfModules.OModuleGlueData.ofModulesRestrictIso`.

## Invertibility is local on the base

`DCAG.UFDExtensionGlobal.isInvertible_of_isInvertible_restrict` is the statement that a sheaf
of modules on a scheme whose restriction to each member of an open cover is invertible is
invertible. It is proved through the rank-one characterization of invertibility
(`DCAG.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one`), since finite local
freeness of a fixed rank *is* local on the base
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top`).

## What is and is not proved

Tag 0BD9 is stated for `X` *locally* Noetherian. What is proved here is the Noetherian case, that
is, with the extra hypothesis `[AlgebraicGeometry.IsNoetherian X]` — locally Noetherian together
with quasi-compactness. Quasi-compactness is used only to make the complement of `U` satisfy a
descending chain condition, i.e. to replace the source's Zorn-lemma assembly of the chart
extensions by the Noetherian induction above; in particular the source's reduction to a
schematically dense `U` is not needed and does not appear. The tag itself, on the source's own
hypotheses, is `AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian`.

## References

* [Stacks Project, Tag 0BD9](https://stacks.math.columbia.edu/tag/0BD9)
* [Stacks Project, Tag 0BD8](https://stacks.math.columbia.edu/tag/0BD8)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.UFDExtensionGlobal

/-- Invertibility of a sheaf of modules on a scheme is finite local freeness of rank one, in the
pointwise form of that predicate. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one {X : Scheme.{u}} (M : X.Modules) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M ↔
      Scheme.Modules.IsFiniteLocallyFreeOfRank M 1 :=
  (DCAG.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one X M).trans
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M 1).symm

/-- Invertibility depends only on the isomorphism class of a sheaf of modules. -/
theorem isInvertible_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
  (isInvertible_iff_isFiniteLocallyFreeOfRank_one N).2
    (Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso e
      ((isInvertible_iff_isFiniteLocallyFreeOfRank_one M).1 h))

end DCAG.UFDExtensionGlobal

end
