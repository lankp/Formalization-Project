/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/UnderImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Over

/-!
# Images in a category of objects under a fixed object

## Main definitions

* `DCAG.UnderImages.monoFactorisation`, `DCAG.UnderImages.isImage`: the image of a morphism under
  `Y` is that of its underlying morphism.

## Main results

* `DCAG.UnderImages.hasImages`: if `C` has images and pullbacks, then `CategoryTheory.Under Y` has
  images.

## Implementation notes

The factorisations are reducible, so that `rw` sees the structure morphism of the image.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.UnderImages

noncomputable section

variable {C : Type*} [Category C] [HasImages C] [HasPullbacks C] {Y : C}

/-- The mono factorisation in `C` given by a mono factorisation of a morphism under `Y`. -/
@[reducible]
def rightMonoFactorisation {A B : Under Y} {f : A ⟶ B} (F' : MonoFactorisation f) :
    MonoFactorisation f.right where
  I := F'.I.right
  m := F'.m.right
  m_mono := Under.mono_right_of_mono F'.m
  e := F'.e.right
  fac := congrArg Under.Hom.right F'.fac

/-- The factorisation of a morphism under `Y` through the image of its underlying morphism. -/
@[reducible]
def monoFactorisation {A B : Under Y} (f : A ⟶ B) : MonoFactorisation f where
  I := Under.mk (A.hom ≫ factorThruImage f.right)
  m := Under.homMk (image.ι f.right) (by
    change (A.hom ≫ factorThruImage f.right) ≫ image.ι f.right = B.hom
    rw [Category.assoc, image.fac]
    exact Under.w f)
  m_mono := inferInstance
  e := Under.homMk (factorThruImage f.right) rfl
  fac := by ext; exact image.fac f.right

/-- The factorisation of a morphism under `Y` through the image of its underlying morphism is its
image. -/
def isImage {A B : Under Y} (f : A ⟶ B) : IsImage (monoFactorisation f) where
  lift F' := Under.homMk (image.lift (rightMonoFactorisation F')) (by
    change (A.hom ≫ factorThruImage f.right) ≫ image.lift (rightMonoFactorisation F')
      = F'.I.hom
    rw [Category.assoc, image.fac_lift]
    exact Under.w F'.e)
  lift_fac F' := by ext; exact image.lift_fac (rightMonoFactorisation F')

/-- A morphism under `Y` has an image. -/
instance hasImage {A B : Under Y} (f : A ⟶ B) : HasImage f :=
  HasImage.mk ⟨_, isImage f⟩

/-- The category of objects under `Y` has images. -/
instance hasImages : HasImages (Under Y) where
  has_image f := hasImage f

end

end DCAG.UnderImages
