/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedBelowOnARingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowFlatRepresentative

public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace

/-!
# Tor amplitude in `[a, ∞)` on a ringed space, for the derived tensor product of Tag 06YU

Tag 08FZ (1) defines Tor amplitude in an interval. This file states its half-infinite case
`[a, ∞)` on a ringed space, against the *genuine* derived tensor product
`DCAG.Cohomology.TorAmplitude.derTensor`, which is the construction of Tag 06YU at the site of
opens, and it is the operation the duality development of Tag 0E2N tensors with. It also states
the version tested on an open cover, which is the hypothesis Tag 0E2N puts on its tensor factor.

Everything beyond the two definitions is transported, not reproved: the site-level development
`DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE` already carries Tag 0F1M for an
arbitrary derived tensor product on an arbitrary ringed site, and a ringed space is the ringed
site of its opens. What was missing was the identification of the two packagings of a derived
tensor product, which is `ofRingedSiteDerivedTensorProduct` below.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.ofRingedSiteDerivedTensorProduct`: a derived
  tensor product over the structure sheaf of a ringed site, read as a derived tensor product on
  `D(O)`. This is the inverse of the existing
  `DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct`, and like it
  carries every field across unchanged.
* `DCAG.Cohomology.TorAmplitude.derTensorSite`: the derived tensor product of Tag 06YU on a
  ringed space, in that packaging.
* `DCAG.Cohomology.TorAmplitude.HasTorAmplitudeGE`: **Tag 08FZ (1) for `[a, ∞)`**, on a ringed
  space and for the tensor product of Tag 06YU.

## Main results

* `DCAG.Cohomology.TorAmplitude.hasTorAmplitudeGE_of_hasTorAmplitude`: Tor amplitude in
  `[a, b]` bounds the amplitude below.

## Implementation notes

**Why a second packaging exists at all.** `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`
is indexed by a sheaf of rings on a site and is the one the existence theorem of Tag 06YU
inhabits; `DCAG.SheafOfModules.DerivedTensorProduct` is indexed by a bundled
`AlgebraicGeometry.RingedSite` and is the one the Tor-amplitude development is stated at. The
two structures have the same fields in the same order, and their types agree because the two
abbreviations spelling K-flatness — `DCAG.SheafOfModules.IsKFlat` and
`DCAG.DerivedTensor.RingedSite.KFlat` — unfold to the same condition; so the conversion is
field-by-field in both directions. Only one direction was present. This is a presentational
duplication and not a mathematical one, and the two definitions are left where they are; the
conversion is what makes the duplication harmless.

**The predicate is a definitional unfolding of the site-level one, not a copy.** The `rfl` of
`hasTorAmplitudeGE_eq_site` is what makes that true, and it is why no proof below repeats a
site-level argument. It is stated and proved rather than left implicit so that a later change to
either definition breaks here rather than silently splitting the vocabulary in two.

**The local predicate carries no transport lemma.** `HasTorAmplitudeGE X E a` does not imply
`LocallyHasTorAmplitudeGE X E a` by anything in this library: passing between them needs the
compatibility of the derived tensor product of Tag 06YU with restriction to an open, which is
not proved. The same is true of the existing
`DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension`, whose shape this definition
follows and which it deliberately mirrors rather than generalises: that one localises *finite*
Tor dimension, i.e. amplitude in *some* interval, and this one localises amplitude in a
*prescribed* half-infinite interval, so neither is an instance of the other.

**Universes.** The space, its structure sheaf and its modules share a universe, as they already
must for `DCAG.Cohomology.TorAmplitude.HasTorAmplitude`; the derived category's own hom
universe stays independent, and the restrictions in the local predicate are allowed a second
one, exactly as in `LocallyHasFiniteTorDimension`.

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 0F1M](https://stacks.math.columbia.edu/tag/0F1M)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 0E2N](https://stacks.math.columbia.edu/tag/0E2N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

universe u d d'

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- A derived tensor product over the structure sheaf of a ringed site, read as a derived tensor
product on `D(O)`. The two packagings differ only in which of two equal abbreviations spells
K-flatness, so every field is carried across unchanged; this is the inverse of
`toRingedSiteDerivedTensorProduct`. -/
def ofRingedSiteDerivedTensorProduct
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.O) :
    DerivedTensorProduct.{u, u, u, d} X where
  tensor := T.tensor
  comparison := T.comparison
  comparison_naturality := T.comparison_naturality
  comparisonRight := T.comparisonRight
  comparisonRight_naturality := T.comparisonRight_naturality
  comparisonRight_eq_comparison := T.comparisonRight_eq_comparison
  comparisonLeft := T.comparisonLeft
  comparisonLeft_naturality := T.comparisonLeft_naturality
  comparisonLeft_eq_comparison := T.comparisonLeft_eq_comparison
  toTensor := T.toTensor
  toTensor_naturality := T.toTensor_naturality
  toTensor_eq_comparisonRight := T.toTensor_eq_comparisonRight
  toTensor_eq_comparisonLeft := T.toTensor_eq_comparisonLeft
  commShift₂ := T.commShift₂
  exact_left := T.exact_left
  exact_right := T.exact_right
  toTensor_commShift₂ := T.toTensor_commShift₂

/-- The bifunctor of a derived tensor product is unchanged by the change of packaging. -/
@[simp]
theorem ofRingedSiteDerivedTensorProduct_tensor
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.O) :
    (ofRingedSiteDerivedTensorProduct T).tensor = T.tensor :=
  rfl

end DCAG.SheafOfModules.DerivedTensorProduct

namespace DCAG.Cohomology.TorAmplitude

section Space

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]

/-- `HasDerivedCategory` at the spelling the Tag 06YU development is stated at. The type is
`OXMod X` by `rfl`, but an instance proved at one spelling does not fire at the other. -/
local instance hasDerivedCategoryModulesOfRingSheaf :
    HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.sheaf) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u} X))

/-- **The derived tensor product of Tag 06YU on a ringed space, in the site-level packaging.**
A ringed space is the ringed site of its opens, so `derTensor X` is a derived tensor product on
that ringed site; this is it, read through `ofRingedSiteDerivedTensorProduct`. -/
def derTensorSite :
    DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d}
      (DCAG.RingedSpace.toRingedSite X) :=
  DCAG.SheafOfModules.DerivedTensorProduct.ofRingedSiteDerivedTensorProduct (derTensor X)

/-- The bifunctor of `derTensorSite` is that of `derTensor`. -/
@[simp]
theorem derTensorSite_tensor : (derTensorSite X).tensor = (derTensor X).tensor :=
  rfl

/-- **Tag 08FZ (1), Tor amplitude in `[a, ∞)`.** An object of `D(O_X)` has Tor amplitude in
`[a, ∞)` when its derived tensor product with every `O_X`-module, placed in degree `0`, has
vanishing cohomology in every degree below `a`. The derived tensor product is the one of
Tag 06YU, as for `DCAG.Cohomology.TorAmplitude.HasTorAmplitude`. -/
def HasTorAmplitudeGE (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : DerivedCategory (OXMod.{u} X)) (a : ℤ) : Prop :=
  ∀ (F : OXMod.{u} X) (i : ℤ), i < a →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} X) i).obj
      (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u} X) 0).obj F)))

/-- **Tor amplitude in a bounded interval bounds the amplitude below.** -/
theorem hasTorAmplitudeGE_of_hasTorAmplitude (E : DerivedCategory (OXMod.{u} X)) (a b : ℤ)
    (hE : HasTorAmplitude X E a b) :
    HasTorAmplitudeGE X E a :=
  DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeGE_of_hasTorAmplitude
    (derTensorSite X) E a b hE

end Space

end DCAG.Cohomology.TorAmplitude

end
