/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChangeBirational/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generic points and birational morphisms

## Main results

* `AlgebraicGeometry.bijOn_genericPoints_of_iso`: an isomorphism of schemes is a bijection between
  the generic points of the irreducible components.
* `AlgebraicGeometry.isBirational_of_iso`: an isomorphism is birational.
* `AlgebraicGeometry.isBirational_of_comp_of_isBirational`: if `g` and `f ≫ g` are birational and
  the inverse image under `g` of the generic points consists of generic points, then `f` is
  birational.

## References

* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {A B C : Scheme.{u}}

/-- An isomorphism of schemes restricts to a bijection between the generic points of the irreducible
components. -/
theorem bijOn_genericPoints_of_iso (e : A ≅ B) :
    Set.BijOn e.hom (genericPoints A) (genericPoints B) :=
  ⟨fun _ hx ↦ genericPoints_map_of_openImmersion e.hom hx,
    fun _ _ _ _ hxy ↦ e.hom.homeomorph.injective hxy,
    fun y hy ↦ ⟨e.inv y, genericPoints_map_of_openImmersion e.inv hy, by simp⟩⟩

/-- An isomorphism of schemes is birational. -/
theorem isBirational_of_iso (e : A ≅ B) : IsBirational e.hom :=
  ⟨bijOn_genericPoints_of_iso e,
    fun x _ ↦ ((isIso_iff_isIso_stalkMap e.hom).mp inferInstance).2 x⟩

/-- Let `f : A ⟶ B` and `g : B ⟶ C` be morphisms of schemes such that `g` and `f ≫ g` are birational
and such that a point of `B` is generic if and only if its image in `C` is.  Then `f` is
birational. -/
theorem isBirational_of_comp_of_isBirational (f : A ⟶ B) (g : B ⟶ C)
    (hfg : IsBirational (f ≫ g)) (hg : IsBirational g)
    (hpre : g ⁻¹' genericPoints C = genericPoints B) : IsBirational f := by
  have hmap : Set.MapsTo f (genericPoints A) (genericPoints B) := fun x hx ↦
    (Set.ext_iff.mp hpre (f x)).mp (hfg.bijOn.mapsTo hx)
  refine ⟨⟨hmap, fun x hx y hy hxy ↦ hfg.bijOn.injOn hx hy
      (by simpa only [Scheme.Hom.comp_apply] using congrArg g hxy), fun y hy ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hfg.bijOn.surjOn (hg.bijOn.mapsTo hy)
    exact ⟨x, hx, hg.bijOn.injOn (hmap hx) hy
      (by simpa only [Scheme.Hom.comp_apply] using hxy)⟩
  · have : IsIso (g.stalkMap (f x)) := hg.2 (f x) (hmap hx)
    have : IsIso (g.stalkMap (f x) ≫ f.stalkMap x) := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact hfg.2 x hx
    exact IsIso.of_isIso_comp_left (g.stalkMap (f x)) (f.stalkMap x)

end AlgebraicGeometry

end
