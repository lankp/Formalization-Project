/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/CommRingImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Images of commutative rings

The image of a morphism of commutative rings in the sense of category theory is its range.

## Main definitions

* `DCAG.CommRingImages.monoFactorisation`: the factorization through the range
* `DCAG.CommRingImages.liftHom`: the map from the range to any factorization
* `DCAG.CommRingImages.isImage`: the range is the image

## Main results

* `DCAG.CommRingImages.hasImages`: `CommRingCat` has images.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.CommRingImages

variable {R S : CommRingCat.{u}}

/-- The factorization of a morphism of commutative rings through its range. -/
def monoFactorisation (f : R ⟶ S) : MonoFactorisation f where
  I := CommRingCat.of f.hom.range
  m := CommRingCat.ofHom f.hom.range.subtype
  m_mono := ConcreteCategory.mono_of_injective _ Subtype.val_injective
  e := CommRingCat.ofHom f.hom.rangeRestrict
  fac := by ext x; rfl

/-- The middle object of `monoFactorisation f` is the range of `f`. -/
@[simp]
theorem monoFactorisation_I (f : R ⟶ S) :
    (monoFactorisation f).I = CommRingCat.of f.hom.range :=
  rfl

variable (f : R ⟶ S) (F' : MonoFactorisation f)

/-- The map from the range of `f` to the middle object of a factorization `F'`: the image under
`F'.e` of a chosen preimage. -/
noncomputable def liftFun (y : f.hom.range) : F'.I :=
  F'.e.hom (RingHom.mem_range.mp y.2).choose

/-- The map `liftFun f F'` followed by `F'.m` is the inclusion of the range. -/
theorem m_liftFun (y : f.hom.range) : F'.m.hom (liftFun f F' y) = y.val := by
  exact (ConcreteCategory.congr_hom F'.fac _).trans (RingHom.mem_range.mp y.2).choose_spec

/-- The map `liftFun f F'` as a homomorphism of rings. -/
noncomputable def liftHom : f.hom.range →+* F'.I where
  toFun := liftFun f F'
  map_one' := ConcreteCategory.injective_of_mono_of_preservesPullback F'.m
    (by rw [m_liftFun, map_one]; rfl)
  map_mul' a b := ConcreteCategory.injective_of_mono_of_preservesPullback F'.m
    (by rw [m_liftFun, map_mul, m_liftFun, m_liftFun]; rfl)
  map_zero' := ConcreteCategory.injective_of_mono_of_preservesPullback F'.m
    (by rw [m_liftFun, map_zero]; rfl)
  map_add' a b := ConcreteCategory.injective_of_mono_of_preservesPullback F'.m
    (by rw [m_liftFun, map_add, m_liftFun, m_liftFun]; rfl)

/-- The range of a morphism of commutative rings is its image. -/
noncomputable def isImage : IsImage (monoFactorisation f) where
  lift F' := CommRingCat.ofHom (liftHom f F')
  lift_fac F' := by ext y; exact m_liftFun f F' y

/-- A morphism of commutative rings has an image. -/
instance hasImage (f : R ⟶ S) : HasImage f :=
  HasImage.mk ⟨_, isImage f⟩

/-- The category of commutative rings has images. -/
instance hasImages : HasImages CommRingCat.{u} where
  has_image f := hasImage f

end DCAG.CommRingImages
