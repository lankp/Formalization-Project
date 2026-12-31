/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Algebraic spaces smooth over a field

## Main results

* `AlgebraicGeometry.Space.isRegular_of_isSmooth_over_field`: an algebraic space smooth over a field
  is regular

## References

* [Stacks Project, Tag 06M1](https://stacks.math.columbia.edu/tag/06M1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- The identity of a representable presheaf on the big fppf site is an étale chart. -/
theorem etale_presheaf_id_yoneda (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj T)) :=
  AlgebraicGeometry.presheaf_id_of_iso B S hS _
    (fun {_ _} g hg ↦ by
      have := hg
      have : IsIso ((BigFppfOver.toScheme B S hS).map g) := inferInstance
      exact inferInstanceAs (Etale ((BigFppfOver.toScheme B S hS).map g))) T

/-- Let `a : h_U ⟶ F` be an étale chart and `f : F ⟶ h_T` smooth.  The morphism of schemes `U ⟶ T`
that corresponds to `a ≫ f` is smooth. -/
private theorem smooth_map_preimage_of_isSmooth (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {T U : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : yoneda.obj U ⟶ F) (f : F ⟶ yoneda.obj T) (hf : IsSmooth B S hS f)
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    Smooth ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ f))) :=
  hf U T a (𝟙 (yoneda.obj T)) _ ha (etale_presheaf_id_yoneda B S hS T)
    (by rw [yoneda.map_preimage]; simp)

/-- An algebraic space over `S` that is smooth over the spectrum of a field is regular. -/
@[stacks 06M1]
theorem isRegular_of_isSmooth_over_field (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (k : Type u) [Field k] (T : BigFppfOver B S hS)
    (hT : (BigFppfOver.toScheme B S hS).obj T = Spec (.of k))
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (f : F ⟶ yoneda.obj T) (hf : IsSmooth B S hS f) :
    HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsRegular X) := by
  obtain ⟨U, a, hsurj, hetale⟩ := hF.exists_atlas
  refine ⟨U, a, hsurj, hetale, ?_⟩
  have hsmooth := smooth_map_preimage_of_isSmooth B S hS a f hf hetale
  have : Smooth (eqToHom hT) := inferInstance
  exact AlgebraicGeometry.isRegular_of_smooth_over_field (k := k)
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ f)) ≫ eqToHom hT)

end AlgebraicGeometry.Space
