/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/OnARingedSpace.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedBelowOnARingedSpace.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatOpcycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.CohomologyOnSites.DerivedTensor.ToOrdinaryTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude on a ringed space

Let `X` be a ringed space and `E` an object of `D(O_X)`. Then `E` has Tor amplitude in `[a, b]` if
the cohomology of `E ⊗^L F` vanishes outside `[a, b]` for every `O_X`-module `F`.

## Main definitions

* `DCAG.Cohomology.TorAmplitude.derTensor`: the derived tensor product on `D(O_X)`;
  `DCAG.Cohomology.TorAmplitude.derTensorSite` is the same for the ringed site of `X`.
* `DCAG.Cohomology.TorAmplitude.HasTorAmplitude`, `DCAG.Cohomology.TorAmplitude.HasTorAmplitudeGE`,
  `DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension` and
  `DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension`: Tor amplitude in `[a, b]` and in
  `[a, ∞)`, finite Tor dimension, and finite Tor dimension on the members of an open covering.

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry StrictlyPerfect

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

/-- A derived tensor product over the structure sheaf of a ringed site, as a derived tensor product
of this ringed site. The two structures have the same fields. -/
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

/-- `ofRingedSiteDerivedTensorProduct` does not change the bifunctor. -/
@[simp]
theorem ofRingedSiteDerivedTensorProduct_tensor
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.O) :
    (ofRingedSiteDerivedTensorProduct T).tensor = T.tensor :=
  rfl

end DCAG.SheafOfModules.DerivedTensorProduct

namespace DCAG.Cohomology.TorAmplitude

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- The derived category of `OXMod X` is one of `DCAG.DerivedTensor.RingedSite.Modules X.sheaf`, the
same category in the notation of the derived tensor product. -/
local instance hasDerivedCategoryModules :
    HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.sheaf) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u, u} X))

/-- The derived tensor product on `D(O_X)` for a ringed space `X`. -/
@[sga "4½ Etat_0 6.2" "ringed space ⊗^L", sga "4 XVII 4.1.7" "(i), ringed space",
  stacks 06YH "the derived tensor product on a ringed space, with its exactness"]
def derTensor (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.sheaf :=
  DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf

/-- The derived tensor product on `D(O_X)` as a derived tensor product of the ringed site of `X`. -/
def derTensorSite (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X.toRingedSite :=
  DCAG.SheafOfModules.DerivedTensorProduct.ofRingedSiteDerivedTensorProduct.{u, d} (derTensor X)

/-- `derTensorSite X` has the bifunctor of `derTensor X`. -/
@[simp]
theorem derTensorSite_tensor (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    (derTensorSite X).tensor = (derTensor X).tensor :=
  rfl

/-- An object `E` of `D(O_X)` has Tor amplitude in `[a, b]` if `H^i(E ⊗^L F[0]) = 0` for every
`O_X`-module `F` and every `i` outside `[a, b]`. -/
@[stacks 08CG "tor amplitude in an interval", sga "6 I 5.2" "Tor-amp(F) ⊂ [m,n]",
  sga "4½ Rapport 4.5" "sheaf tor-dimension ≤ r", sga "4 XVII 4.1.9" "ringed space, (i)"]
def HasTorAmplitude (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ) : Prop :=
  ∀ (F : OXMod.{u, u} X) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj
      (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F)))

/-- An object `E` of `D(O_X)` has Tor amplitude in `[a, ∞)` if `H^i(E ⊗^L F[0]) = 0` for every
`O_X`-module `F` and every `i < a`. -/
def HasTorAmplitudeGE (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (a : ℤ) : Prop :=
  ∀ (F : OXMod.{u, u} X) (i : ℤ), i < a →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj
      (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F)))

/-- An object of `D(O_X)` has finite Tor dimension if it has Tor amplitude in some interval. -/
@[stacks 08CG "finite tor dimension", sga "6 I 5.2" "finite flat amplitude",
  sga "4½ Rapport 4.5" "sheaf case, finite"]
def HasFiniteTorDimension (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude X E a b

/-- An object of `D(O_X)` locally has finite Tor dimension if its restriction to each member of some
open covering has finite Tor dimension. -/
@[stacks 08CG "locally finite tor dimension"]
def LocallyHasFiniteTorDimension (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, HasFiniteTorDimension (X.restrict (U i).isOpenEmbedding)
      ((RingedSpace.derivedRestrictModules X (U i)).obj E)

/-- Tor amplitude on a ringed space is Tor amplitude on its ringed site. -/
theorem hasTorAmplitude_iff_derTensorSite {E : DerivedCategory (OXMod.{u, u} X)} {a b : ℤ} :
    HasTorAmplitude X E a b ↔ (derTensorSite X).HasTorAmplitude E a b :=
  Iff.rfl

variable {E E' : DerivedCategory (OXMod.{u, u} X)} {a b a' b' : ℤ}

/-- Tor amplitude in an interval holds in every larger interval. -/
theorem HasTorAmplitude.mono (h : HasTorAmplitude X E a b) (ha : a' ≤ a) (hb : b ≤ b') :
    HasTorAmplitude X E a' b' :=
  DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude.mono (T := derTensorSite X) ha hb h

/-- Tor amplitude is invariant under isomorphisms of `D(O_X)`. -/
theorem HasTorAmplitude.of_iso (h : HasTorAmplitude X E a b) (e : E' ≅ E) :
    HasTorAmplitude X E' a b :=
  DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude.of_iso (T := derTensorSite X) e.symm h

/-- An object of Tor amplitude in `[a, b]` has Tor amplitude in `[a, ∞)`. -/
theorem HasTorAmplitude.hasTorAmplitudeGE (h : HasTorAmplitude X E a b) :
    HasTorAmplitudeGE X E a :=
  fun F i hi ↦ h F i fun h ↦ hi.not_ge h.1

end DCAG.Cohomology.TorAmplitude

end
