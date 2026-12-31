/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Quasi-finiteness of a morphism over a field-valued point

Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type and `X_k` its fiber over a
field-valued point `Spec k ⟶ Y`.  Then `X_k ⟶ Spec k` is locally quasi-finite if and only if
`dim X_k ≤ 0`, and if and only if `f` is quasi-finite at the points over the given one.

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFiniteType_snd_fieldFibre`: `X_k ⟶ Spec k` is locally of
  finite type.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_snd_fieldFibre_iff_dimension_le_zero`: the first
  equivalence.
*
  `isLocallyQuasiFinite_snd_fieldFibre_of_isQuasiFiniteAboveFieldValuedPoint`,
  `isQuasiFiniteAboveFieldValuedPoint_of_isLocallyQuasiFinite_snd_fieldFibre`:
  the second equivalence.
* `AlgebraicGeometry.Space.isDiscreteFieldFibrePoints_of_isQuasiFiniteAboveFieldValuedPoint`: in
  this case `|X_k|` is discrete (Stacks 0ACK, (8) implies (5)).

## References

* [Stacks Project, Tag 04NV](https://stacks.math.columbia.edu/tag/04NV)
* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `f` is locally of finite type, then so is the structure morphism `X_k ⟶ Spec k` of the fiber
over a field-valued point. -/
theorem isLocallyOfFiniteType_snd_fieldFibre (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsLocallyOfFiniteType B S hS f)
    (p : FieldValuedPoint B S hS Y) :
    IsLocallyOfFiniteType B S hS (pullback.snd f (yonedaEquiv.symm p.value)) :=
  IsLocallyOfFiniteType.of_isPullback B S hS
    (IsPullback.of_hasPullback f (yonedaEquiv.symm p.value)).flip hX hY hf

/-- Let `f` be locally of finite type.  The structure morphism `X_k ⟶ Spec k` of the fiber over a
field-valued point is locally quasi-finite if and only if `dim X_k ≤ 0`. -/
theorem isLocallyQuasiFinite_snd_fieldFibre_iff_dimension_le_zero
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y)
    (hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p)) :
    IsLocallyQuasiFinite B S hS (pullback.snd f (yonedaEquiv.symm p.value)) ↔
      dimension B S hS (fieldFibre B S hS f p) hXk ≤ 0 :=
  isLocallyQuasiFinite_iff_dimension_le_zero B S hS hXk
    (subsingleton_toScheme_siteObject B S hS Y p) _
    (isLocallyOfFiniteType_snd_fieldFibre B S hS hX hY hf p)

/-- The morphism `f` is quasi-finite at the points over a field-valued point if and only if
`X_k ⟶ Spec k` is quasi-finite at every point of `|X_k|`. -/
private theorem isQuasiFiniteAboveFieldValuedPoint_iff_forall_isQuasiFiniteAt_snd
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y) :
    IsQuasiFiniteAboveFieldValuedPoint B S hS f p ↔
      ∀ w, IsQuasiFiniteAt B S hS (pullback.snd f (yonedaEquiv.symm p.value)) w := by
  rw [IsQuasiFiniteAboveFieldValuedPoint, ← range_pointsMap_fst_fieldFibre B S hS f p,
    Set.forall_mem_range]
  exact forall_congr' fun w ↦ (isQuasiFiniteAt_iff_of_isPullback B S hS
    (IsPullback.of_hasPullback f (yonedaEquiv.symm p.value)).flip hX hY
    (isAlgebraicSpace_yoneda B S hS p.siteObject) hf w).symm

/-- If `f` is quasi-finite at the points over a field-valued point, then `X_k ⟶ Spec k` is locally
quasi-finite. -/
theorem isLocallyQuasiFinite_snd_fieldFibre_of_isQuasiFiniteAboveFieldValuedPoint
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y)
    (hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p))
    (h : IsQuasiFiniteAboveFieldValuedPoint B S hS f p) :
    IsLocallyQuasiFinite B S hS (pullback.snd f (yonedaEquiv.symm p.value)) := by
  have hZ : IsAlgebraicSpace B S hS (yoneda.obj p.siteObject) :=
    isAlgebraicSpace_yoneda B S hS p.siteObject
  have hpr := isLocallyOfFiniteType_snd_fieldFibre B S hS hX hY hf p
  refine (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS _ hpr).mpr
    fun w ↦ (isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero B S hS hXk hZ _ hpr w).mp ?_
  exact (isQuasiFiniteAboveFieldValuedPoint_iff_forall_isQuasiFiniteAt_snd B S hS hX hY hf p).mp
    h w

/-- If `X_k ⟶ Spec k` is locally quasi-finite, then `f` is quasi-finite at the points over the given
field-valued point. -/
theorem isQuasiFiniteAboveFieldValuedPoint_of_isLocallyQuasiFinite_snd_fieldFibre
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y)
    (hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p))
    (hqf : IsLocallyQuasiFinite B S hS (pullback.snd f (yonedaEquiv.symm p.value))) :
    IsQuasiFiniteAboveFieldValuedPoint B S hS f p :=
  (isQuasiFiniteAboveFieldValuedPoint_iff_forall_isQuasiFiniteAt_snd B S hS hX hY hf p).mpr
    (isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS hXk hqf)

/-- **Stacks 0ACK**, (8) implies (5).  If `f` is quasi-finite at the points over a field-valued
point, then `|X_k|` is discrete. -/
@[stacks 0ACK "condition (8) implies condition (5)"]
theorem isDiscreteFieldFibrePoints_of_isQuasiFiniteAboveFieldValuedPoint
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y)
    (hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p))
    (h : IsQuasiFiniteAboveFieldValuedPoint B S hS f p) :
    IsDiscreteFieldFibrePoints B S hS f p :=
  discreteTopology_points_of_isLocallyQuasiFinite B S hS hXk
    (subsingleton_toScheme_siteObject B S hS Y p) _
    (isLocallyQuasiFinite_snd_fieldFibre_of_isQuasiFiniteAboveFieldValuedPoint B S hS hX hY hf p
      hXk h)

end AlgebraicGeometry.Space

end
