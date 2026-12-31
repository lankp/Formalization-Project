/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAffineImageCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFullyFaithful
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.EtaleMorphismsOfSchemes.SectionsOverAffineOpens

/-!
# Covering the small étale site by affine objects with affine image

An object of the small étale site of a scheme `S` is covered by those of its affine opens whose
image in `S` is an affine open. The sections of the structure sheaf over such an affine open are
faithfully flat over the sections of `𝒪_S` over its image.

## Main definitions

* `AlgebraicGeometry.SmallEtale.AffineImageIndex`: the pairs of an affine open of an object of the
  small étale site and an affine open of `S` which is its image.
* `AlgebraicGeometry.SmallEtale.affineImageCover`: the family of these affine opens.

## Main results

* `AlgebraicGeometry.SmallEtale.mem_topology_sieve₀_affineImageCover`: the family is covering for
  the small étale topology.
* `AlgebraicGeometry.SmallEtale.faithfullyFlat_appLE_affineImageCover`: the sections of the
  structure sheaf over a member are faithfully flat over the sections of `𝒪_S` over its image.

## References

* [Stacks Project, Tag 0GNA](https://stacks.math.columbia.edu/tag/0GNA)
* [Stacks Project, Tag 0GN1](https://stacks.math.columbia.edu/tag/0GN1)
* [Stacks Project, Tag 03WT](https://stacks.math.columbia.edu/tag/03WT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An affine open of the underlying scheme of an object of the small étale site of `S`, together
with an affine open of `S` which is its image under the structure morphism. -/
def AffineImageIndex (T : SmallEtale B S hS) : Type (u + 1) :=
  ULift.{u + 1} (Σ V : T.obj.left.obj.Opens, {U : S.Opens //
    IsAffineOpen V ∧ IsAffineOpen U ∧
      T.obj.hom.hom.base '' (V : Set T.obj.left.obj) = (U : Set S)})

/-- The family of the affine opens, with affine image in `S`, of an object of the small étale
site. -/
noncomputable def affineImageCover (T : SmallEtale B S hS) :
    PreZeroHypercover.{u + 1} T where
  I₀ := AffineImageIndex B S hS T
  X i := openSubObj B S hS T i.down.1
  f i := openSubHom B S hS T i.down.1

/-- The affine opens with affine image form a covering family for the small étale topology. -/
theorem mem_topology_sieve₀_affineImageCover (T : SmallEtale B S hS) :
    (affineImageCover B S hS T).sieve₀ ∈ topology B S hS T := by
  have : Etale T.obj.hom.hom := T.property
  refine Precoverage.generate_mem_toGrothendieck
    (presieve₀_mem_precoverage_of_isOpenImmersion B S hS _ (fun x ↦ ?_)
      (fun i ↦ inferInstanceAs (IsOpenImmersion (i.down.1.ι))))
  obtain ⟨V, U, hxV, hV, hU, himage⟩ :=
    Etale.exists_isAffineOpen_image_isAffineOpen T.obj.hom.hom x
  exact ⟨⟨⟨V, U, hV, hU, himage⟩⟩, ⟨⟨x, hxV⟩, rfl⟩⟩

/-- The underlying scheme of a member of `affineImageCover` is affine. -/
theorem isAffine_affineImageCover_X (T : SmallEtale B S hS)
    (i : AffineImageIndex B S hS T) :
    _root_.AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)) :=
  i.down.2.2.1

/-- The image in `S` of a member of `affineImageCover` is the affine open recorded by its index. -/
theorem range_affineImageCover_X (T : SmallEtale B S hS)
    (i : AffineImageIndex B S hS T) :
    Set.range ((affineImageCover B S hS T).X i).obj.hom.hom.base =
      ((i.down.2.1 : S.Opens) : Set S) := by
  refine .trans ?_ i.down.2.2.2.2
  change Set.range (i.down.1.ι ≫ T.obj.hom.hom).base = _
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]

/-- The sections of the structure sheaf over a member of `affineImageCover` are flat over the
sections of `𝒪_S` over its image. -/
theorem flat_appLE_affineImageCover (T : SmallEtale B S hS)
    (i : AffineImageIndex B S hS T)
    (e : (⊤ : ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)).Opens) ≤
      ((affineImageCover B S hS T).X i).obj.hom.hom ⁻¹ᵁ (i.down.2.1 : S.Opens)) :
    ((((affineImageCover B S hS T).X i).obj.hom.hom).appLE
      (i.down.2.1 : S.Opens) ⊤ e).hom.Flat := by
  have : Etale ((affineImageCover B S hS T).X i).obj.hom.hom :=
    ((affineImageCover B S hS T).X i).property
  have : _root_.AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)) :=
    isAffine_affineImageCover_X B S hS T i
  exact Etale.flat_appLE_top _ i.down.2.2.2.1 e

/-- The sections of the structure sheaf over a member of `affineImageCover` are faithfully flat
over the sections of `𝒪_S` over its image. -/
theorem faithfullyFlat_appLE_affineImageCover (T : SmallEtale B S hS)
    (i : AffineImageIndex B S hS T)
    (e : (⊤ : ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)).Opens) ≤
      ((affineImageCover B S hS T).X i).obj.hom.hom ⁻¹ᵁ (i.down.2.1 : S.Opens)) :
    ((((affineImageCover B S hS T).X i).obj.hom.hom).appLE
      (i.down.2.1 : S.Opens) ⊤ e).hom.FaithfullyFlat := by
  have : Etale ((affineImageCover B S hS T).X i).obj.hom.hom :=
    ((affineImageCover B S hS T).X i).property
  have : _root_.AlgebraicGeometry.IsAffine
      ((toScheme B S hS).obj ((affineImageCover B S hS T).X i)) :=
    isAffine_affineImageCover_X B S hS T i
  exact Etale.faithfullyFlat_appLE_top _ i.down.2.2.2.1 e
    (range_affineImageCover_X B S hS T i).ge

end AlgebraicGeometry.SmallEtale

end
