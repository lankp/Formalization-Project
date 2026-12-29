/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.CommutativeAlgebra.Flat.NonZeroDivisors
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Localization.Basic
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# The sheaf of meromorphic functions is quasi-coherent and is computed on affine charts

Let `X` be an algebraic space over a scheme `S` satisfying the two standing hypotheses of
Stacks 0EN6:

* (a) every weakly associated point of `X` is a point of codimension `0`, and
* (b) every quasi-compact open of every étale scheme chart of `X` has finitely many irreducible
  components, the condition of Stacks 0BB1.

This file proves parts (1) and (2) of Stacks 0EN6: the sheaf of meromorphic functions `𝒦_X` of
Stacks 0EN3 is a quasi-coherent sheaf of `𝒪_X`-algebras, and over an affine object `U` of the
small étale site its ring of sections `𝒦_X(U)` is the total ring of fractions of `𝒪_X(U)`.

## Main results

* `DCAG.PresheafOfModules.isIso_restrictionBaseChange_uliftSections`: raising the universe of
  the sections preserves cartesianness.

## Implementation notes

The presheaf of sectionwise localizations has its sections in the universe of the schemes, one
below the universe of the affine étale site. Its sheaf condition is therefore obtained through
`PresheafOfModules.uliftSections` and `CommRingCat.uliftFunctor`;
`CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` does not apply across that universe gap.

## References

* [Stacks Project, Tag 0EN6](https://stacks.math.columbia.edu/tag/0EN6)
* [Stacks Project, Tag 0EN3](https://stacks.math.columbia.edu/tag/0EN3)
* [Stacks Project, Tag 0EN4](https://stacks.math.columbia.edu/tag/0EN4)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped nonZeroDivisors

universe t u v r

/-! ## The universe lift of commutative rings as a functor -/

namespace CommRingCat

/-- Raising the universe of the carrier of a commutative ring, as a functor. -/
def uliftFunctor : CommRingCat.{u} ⥤ CommRingCat.{max u t} where
  obj R := CommRingCat.of (ULift.{t} R)
  map f := CommRingCat.ofHom f.hom.ulift
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- The universe lift of commutative rings is fully faithful. -/
def fullyFaithfulUliftFunctor : (uliftFunctor.{t, u}).FullyFaithful where
  preimage {_ _} f := CommRingCat.ofHom
    ((ULift.ringEquiv.toRingHom.comp f.hom).comp ULift.ringEquiv.symm.toRingHom)
  map_preimage {_ _} f := by ext x; rfl
  preimage_map {_ _} f := by ext x; rfl

/-- The universe lift of commutative rings is full. -/
instance : (uliftFunctor.{t, u}).Full := fullyFaithfulUliftFunctor.full
/-- The universe lift of commutative rings is faithful. -/
instance : (uliftFunctor.{t, u}).Faithful := fullyFaithfulUliftFunctor.faithful

end CommRingCat

namespace CategoryTheory.Presheaf

/-- A presheaf of commutative rings whose sections lie in a universe below that of the site is a
sheaf as soon as its underlying presheaf of types is one. -/
theorem isSheaf_of_isSheaf_forget_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (Q : Cᵒᵖ ⥤ CommRingCat.{r})
    (h : Presieve.IsSheaf J (Q ⋙ forget CommRingCat.{r})) : Presheaf.IsSheaf J Q := by
  refine Presheaf.isSheaf_of_isSheaf_comp J Q (CommRingCat.uliftFunctor.{max u v, r}) ?_
  rw [Presheaf.isSheaf_iff_isSheaf_comp J _ (forget CommRingCat.{max r u v})]
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ?_
  have e : (Q ⋙ CommRingCat.uliftFunctor.{max u v, r}) ⋙ forget CommRingCat.{max r u v} ≅
      (Q ⋙ forget CommRingCat.{r}) ⋙ uliftFunctor.{max u v, r} :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  refine Presieve.isSheaf_iso J e.symm ?_
  rwa [Presieve.isSheaf_comp_uliftFunctor_iff]

end CategoryTheory.Presheaf

/-! ## The module underlying a presheaf of algebras, and its base change -/

namespace DCAG.PresheafOfModules

variable {C : Type u} [Category.{v} C] (R A : Cᵒᵖ ⥤ CommRingCat.{r}) (α : R ⟶ A)

/-- A presheaf of commutative `R`-algebras, read as a presheaf of `R`-modules. -/
noncomputable abbrev algModule :
    PresheafOfModules.{r} (R ⋙ forget₂ CommRingCat.{r} RingCat.{r}) :=
  (PresheafOfModules.restrictScalars
      (Functor.whiskerRight α (forget₂ CommRingCat.{r} RingCat.{r}))).obj
    (PresheafOfModules.unit (A ⋙ forget₂ CommRingCat.{r} RingCat.{r}))

end DCAG.PresheafOfModules

/-! ## Raising the universe of the sections of a cartesian presheaf -/

namespace DCAG.PresheafOfModules

universe m

/-- Raising the universe of the sections preserves being cartesian over a morphism. -/
theorem isIso_restrictionBaseChange_uliftSections
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{r}}
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (h : IsIso (restrictionBaseChange.{u, v, r, m} M f)) :
    IsIso (restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f) := by
  have hb : Function.Bijective (restrictionBaseChange.{u, v, r, m} M f) := by
    have := h
    exact ConcreteCategory.bijective_of_isIso _
  let _ : Algebra (R.obj X) (R.obj Y) := (R.map f).hom.toAlgebra
  let d : ULift.{t} (M.obj Y) ≃ₗ[R.obj Y] (M.obj Y) := ULift.moduleEquiv
  let e : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) ≃ₗ[R.obj Y]
      TensorProduct (R.obj X) (R.obj Y) (M.obj X) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R.obj Y) (R.obj Y))
      ULift.moduleEquiv
  let L₁ : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) →ₗ[R.obj Y] (M.obj Y) :=
    d.toLinearMap ∘ₗ (restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f).hom
  let L₂ : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) →ₗ[R.obj Y] (M.obj Y) :=
    (restrictionBaseChange.{u, v, r, m} M f).hom ∘ₗ e.toLinearMap
  have key : L₁ = L₂ := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b x =>
      refine Eq.trans ?_ (restrictionBaseChange_tmul.{u, v, r, m} M f b (ULift.down x)).symm
      refine (congrArg d (restrictionBaseChange_tmul.{u, v, r, max t m}
        (M.uliftSections.{t}) f b x)).trans ?_
      exact (map_smul d b _).trans rfl
  have h₂ : Function.Bijective L₂ := hb.comp e.bijective
  rw [← key] at h₂
  have h₃ : Function.Bijective
      (restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f) := by
    have hd := d.symm.bijective.comp h₂
    have hfun : ((d.symm : _ → _) ∘ (L₁ : _ → _)) =
        ((restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f) : _ → _) := by
      funext z
      exact d.symm_apply_apply _
    rwa [hfun] at hd
  exact (ConcreteCategory.isIso_iff_bijective _).mpr h₃

end DCAG.PresheafOfModules

end
