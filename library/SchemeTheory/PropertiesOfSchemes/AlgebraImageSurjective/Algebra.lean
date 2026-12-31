/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Sheaf

/-!
# The morphism to the image of a morphism of sheaves of algebras

## Main results

* `DCAG.AlgebraImageSurjective.isLocallySurjective_factorThruImage_algebraSheaf`: the morphism from
  a sheaf of algebras to its image is locally surjective.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraImageSurjective

/-- The morphism to the image of a morphism under a sheaf of rings is locally surjective. -/
theorem isLocallySurjective_factorThruImage_under {X : TopCat.{u}}
    {Y : TopCat.Sheaf CommRingCat.{u} X} {A B : Under Y} (φ : A ⟶ B) :
    Sheaf.IsLocallySurjective (factorThruImage φ).right := by
  let e := IsImage.isoExt (DCAG.UnderImages.isImage φ) (Image.isImage φ)
  have h : (DCAG.UnderImages.monoFactorisation φ).e ≫ e.hom = factorThruImage φ :=
    IsImage.e_isoExt_hom _ _
  have hr : factorThruImage φ.right ≫ e.hom.right = (factorThruImage φ).right :=
    congrArg Under.Hom.right h
  have hiso : IsIso e.hom.right := inferInstanceAs (IsIso ((Under.forget Y).map e.hom))
  exact sheaf_isLocallySurjective_of_fac (_root_.Opens.grothendieckTopology X) hr
    (isLocallySurjective_factorThruImage_topCatSheaf φ.right)
    (sheaf_isLocallySurjective_of_isIso (_root_.Opens.grothendieckTopology X) e.hom.right hiso)

/-- The morphism to the image of a morphism of sheaves of algebras on a scheme is locally
surjective. -/
theorem isLocallySurjective_factorThruImage_algebraSheaf {X : Scheme.{u}}
    {A B : AlgebraSheaf X} (φ : A ⟶ B) :
    Sheaf.IsLocallySurjective (factorThruImage φ).right :=
  isLocallySurjective_factorThruImage_under φ

end DCAG.AlgebraImageSurjective
