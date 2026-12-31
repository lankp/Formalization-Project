/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFaithfullyFlatInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FaithfullyFlatExtendScalars
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFlatInverseImage

/-!
# Faithful flatness of functions over the image

For an object `f : V ⟶ S` of the small étale site of a scheme `S`, the restriction
`𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)` is faithfully flat if `V` and its image `f(V)` are affine. The objects with
this property cover every object of the site.

## Main results

* `AlgebraicGeometry.SmallEtale.faithfullyFlat_imageSectionsRestriction_app_affineImageCover`: the
  restriction is faithfully flat on the affine objects with affine image.
* `AlgebraicGeometry.SmallEtale.locallyFaithfullyFlat_imageSectionsRestriction`: the restriction is
  locally faithfully flat.

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 0GN1](https://stacks.math.columbia.edu/tag/0GN1)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)` is faithfully flat for the members `V` of the
covering of `T` by affine objects with affine image. -/
theorem faithfullyFlat_imageSectionsRestriction_app_affineImageCover
    (T : SmallEtale B S hS) (i : AffineImageIndex B S hS T) :
    ((imageSectionsRestriction B S hS).app
      (Opposite.op ((affineImageCover B S hS T).X i))).hom.FaithfullyFlat := by
  have himg : imageOpen B S hS ((affineImageCover B S hS T).X i) = (i.down.2.1 : S.Opens) :=
    TopologicalSpace.Opens.ext
      ((imageOpen_coe B S hS _).trans (range_affineImageCover_X B S hS T i))
  have e : (⊤ : ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)).Opens) ≤
      ((affineImageCover B S hS T).X i).obj.hom.hom ⁻¹ᵁ
        imageOpen B S hS ((affineImageCover B S hS T).X i) :=
    fun x _ ↦ ⟨x, rfl⟩
  rw [imageSectionsRestriction_app_eq_appLE B S hS _ e]
  exact ((((affineImageCover B S hS T).X i).obj.hom.hom).appLE_congr e himg rfl
    (fun φ ↦ φ.hom.FaithfullyFlat)).mpr (faithfullyFlat_appLE_affineImageCover B S hS T i _)

/-- The restriction `𝒪_S(f(V)) ⟶ Γ(V, 𝒪_V)` is locally faithfully flat on the small étale site of
`S`. -/
theorem locallyFaithfullyFlat_imageSectionsRestriction :
    DCAG.Sheaves.RingedToposModules.LocallyFaithfullyFlat
      (topology B S hS) (imageSectionsRestriction B S hS) :=
  fun T ↦ ⟨AffineImageIndex B S hS T, (affineImageCover B S hS T).X,
    (affineImageCover B S hS T).f, mem_topology_sieve₀_affineImageCover B S hS T,
    faithfullyFlat_imageSectionsRestriction_app_affineImageCover B S hS T⟩

end AlgebraicGeometry.SmallEtale

end
