/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/SmoothTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.FreeBasis
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Divisors.SmoothPermanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.ImmersionIntoSmooth

/-!
# Local complete intersection morphisms into a smooth target

Let `X ⟶ Y ⟶ S` be morphisms of schemes with `Y ⟶ S` smooth. If `X ⟶ S` is a local complete
intersection morphism, then so is `X ⟶ Y`.

## Main results

* `AlgebraicGeometry.isLocalCompleteIntersectionMorphism_of_comp_of_smooth`: if `f ≫ g` is a local
  complete intersection morphism and `g` is smooth, then `f` is a local complete intersection
  morphism ([Stacks, Tag 069M]).

## References

* [Stacks Project, Lemma 37.62.10 (Tag 069M)](https://stacks.math.columbia.edu/tag/069M)
* [Stacks Project, Lemma 31.23.9 (Tag 067S)](https://stacks.math.columbia.edu/tag/067S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

universe u

/-- A morphism whose restriction to an open neighbourhood of a point is locally of finite type is of
finite type at that point. -/
private lemma finiteTypeAt_of_locallyOfFiniteType_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    {U : X.Opens} (hxU : x ∈ U) (hf : LocallyOfFiniteType (U.ι ≫ f)) : finiteTypeAt f x := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hfxW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let xU : U.toScheme := ⟨x, hxU⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (a := xU) (by change f x ∈ W; exact hfxW) ((U.ι ≫ f) ⁻¹ᵁ W).isOpen
  change IsAffineOpen V at hV
  let V' : X.affineOpens := ⟨U.ι ''ᵁ V, hV.image_of_isOpenImmersion U.ι⟩
  have hV'W : V'.1 ≤ f ⁻¹ᵁ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hVW hz
  refine ⟨⟨W, hW⟩, V', ⟨xU, hxV, rfl⟩, hV'W, ?_⟩
  have ht := (U.ι ≫ f).finiteType_appLE hW hV hVW
  have eV : V ≤ U.ι ⁻¹ᵁ V'.1 := by simp [V']
  have : IsIso (U.ι.appLE V'.1 V eV) :=
    inferInstanceAs (IsIso (U.ι.app V'.1 ≫ U.toScheme.presheaf.map
      (eqToHom (U.ι.preimage_image_eq V).symm).op))
  rw [← Scheme.Hom.appLE_comp_appLE U.ι f W V'.1 V hV'W eV, CommRingCat.hom_comp,
    RingHom.finiteType_respectsIso.cancel_right_isIso] at ht
  exact ht

/-- In a commutative triangle of morphisms of schemes with `g : Y ⟶ S` smooth, if the composite `f ≫
g` is a local complete intersection morphism then so is `f : X ⟶ Y`. -/
@[stacks 069M]
theorem isLocalCompleteIntersectionMorphism_of_comp_of_smooth {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) [Smooth g] (h : IsLocalCompleteIntersectionMorphism (f ≫ g)) :
    IsLocalCompleteIntersectionMorphism f := by
  intro x
  obtain ⟨-, U, hxU, P, i, π, _, hkos, _, hfac⟩ := h x
  have hw : i ≫ π = (U.ι ≫ f) ≫ g := by rw [Category.assoc]; exact hfac.symm
  have hfst : pullback.lift i (U.ι ≫ f) hw ≫ pullback.fst π g = i := pullback.lift_fst _ _ _
  have hsnd : pullback.lift i (U.ι ≫ f) hw ≫ pullback.snd π g = U.ι ≫ f :=
    pullback.lift_snd _ _ _
  have hcomp : IsImmersion (pullback.lift i (U.ι ≫ f) hw ≫ pullback.fst π g) := by
    rw [hfst]; infer_instance
  have hlift : IsImmersion (pullback.lift i (U.ι ≫ f) hw) :=
    IsImmersion.of_comp _ (pullback.fst π g)
  have hkos' : IsKoszulRegularImmersion
      (pullback.lift i (U.ι ≫ f) hw ≫ pullback.fst π g) :=
    isKoszulRegularImmersion_of_eq hfst.symm hkos
  have hft : LocallyOfFiniteType (U.ι ≫ f) := by rw [← hsnd]; infer_instance
  exact ⟨finiteTypeAt_of_locallyOfFiniteType_restrict f hxU hft, U, hxU, pullback π g,
    pullback.lift i (U.ι ≫ f) hw, pullback.snd π g, inferInstance,
    DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_comp_of_smooth
      (pullback.lift i (U.ι ≫ f) hw) (pullback.fst π g) hkos',
    inferInstance, hsnd.symm⟩

end AlgebraicGeometry
