/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeLocalOnTheBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import SchemeTheory.CohomologyOfSchemes.BaseChange.TorIndependence.GlobalBaseChange
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Restriction of a cartesian square to opens of the base

Let `X' ⟶ X` over `g : S' ⟶ S` be a cartesian square of schemes.  Its restriction to opens `V ⊆ S`
and `V' ⊆ g⁻¹(V)` is cartesian.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isPullback_resLE_morphismRestrict`: this statement.
* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_congr`: the derived base change map
  `Lg^* Rf_* ⟶ Rf'_* L(g')^*` depends on the horizontal arrows only up to equality.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- The derived base change maps of two commutative squares with the same vertical and equal
horizontal arrows are isomorphisms at the same complexes. -/
theorem isIso_derivedBaseChangeMap_congr {X' X Y' Y : RingedSpace.{u, u}} {g₁ g₂ : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {h₁ h₂ : Y' ⟶ Y} (hg : g₁ = g₂) (hh : h₁ = h₂)
    (sq₁ : g₁ ≫ f = f' ≫ h₁) (sq₂ : g₂ ≫ f = f' ≫ h₂)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso (derivedBaseChangeMap g₁ f' f h₁ sq₁ K) ↔
      IsIso (derivedBaseChangeMap g₂ f' f h₂ sq₂ K) := by
  subst hg hh
  exact Iff.rfl

section Schemes

variable {X' X S' S : Scheme.{u}}

/-- If `g(V') ⊆ V` for opens `V' ⊆ S'` and `V ⊆ S`, then `g'` maps the preimage of `V'` in `X'`
into the preimage of `V` in `X`. -/
theorem preimage_le_preimage_of_comm (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (w : g' ≫ f = f' ≫ g) {V : S.Opens} {V' : S'.Opens} (hle : V' ≤ g ⁻¹ᵁ V) :
    f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
  intro x hx
  have hb : f.base (g'.base x) = g.base (f'.base x) := by
    simpa using congrArg (fun k : X' ⟶ S ↦ k.base x) w
  change f.base (g'.base x) ∈ V
  rw [hb]
  exact hle hx

/-- The restriction of a cartesian square over `g : S' ⟶ S` to opens `V ⊆ S` and `V' ⊆ g⁻¹(V)` is
cartesian. -/
theorem isPullback_resLE_morphismRestrict {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) {V : S.Opens} {V' : S'.Opens} (hle : V' ≤ g ⁻¹ᵁ V) :
    IsPullback (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V')
        (preimage_le_preimage_of_comm g' f' f g sq.w hle))
      (f' ∣_ V') (f ∣_ V) (g.resLE V V' hle) := by
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
    Scheme.Hom.isPullback_resLE sq hle (le_refl (f ⁻¹ᵁ V)) (UY := f' ⁻¹ᵁ V')
      (inf_eq_right.mpr (preimage_le_preimage_of_comm g' f' f g sq.w hle)).symm

end Schemes

end

end DCAG.Cohomology.DerivedBaseChange

end
