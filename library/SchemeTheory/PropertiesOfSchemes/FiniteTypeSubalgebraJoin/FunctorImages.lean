/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/FunctorImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Images in a functor category

If `C` has images, maps of images and pullbacks, then `J ⥤ C` has images, and they are computed
pointwise. Mathlib has this for functors to types.

## Main definitions

* `DCAG.FunctorImages.imageFunctor`: the pointwise image of a natural transformation
* `DCAG.FunctorImages.imageInclusion` and `DCAG.FunctorImages.imageProjection`: its factorization
* `DCAG.FunctorImages.isImage`: the pointwise image is the image

## Main results

* `DCAG.FunctorImages.hasImages`

## Implementation notes

`imageFunctor` and `appMonoFactorisation` are reducible: their values are the types of the morphisms
that `rw` and `simp` meet in the proofs. For the same reason `imageFunctor` is not a composite with
`CategoryTheory.Limits.im`.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.FunctorImages

variable {J : Type*} [Category J] {C : Type*} [Category C]
  [HasImages C] [HasImageMaps C] {F G : J ⥤ C}

/-- The naturality square of `f` at `φ : a ⟶ b`, as a morphism from `f.app a` to `f.app b` in the
arrow category. -/
def imageSq (f : F ⟶ G) {a b : J} (φ : a ⟶ b) :
    Arrow.mk (f.app a) ⟶ Arrow.mk (f.app b) :=
  Arrow.homMk' (F.map φ) (G.map φ) (f.naturality φ)

omit [HasImages C] [HasImageMaps C] in
/-- The right leg of `imageSq f φ` is `G.map φ`. -/
@[simp]
theorem imageSq_right (f : F ⟶ G) {a b : J} (φ : a ⟶ b) :
    Arrow.Hom.right (imageSq f φ) = G.map φ :=
  rfl

omit [HasImages C] [HasImageMaps C] in
/-- The left leg of `imageSq f φ` is `F.map φ`. -/
@[simp]
theorem imageSq_left (f : F ⟶ G) {a b : J} (φ : a ⟶ b) :
    Arrow.Hom.left (imageSq f φ) = F.map φ :=
  rfl

omit [HasImages C] [HasImageMaps C] in
/-- The naturality square of `f` at an identity is the identity. -/
theorem imageSq_id (f : F ⟶ G) (j : J) : imageSq f (𝟙 j) = 𝟙 (Arrow.mk (f.app j)) :=
  Arrow.hom_ext _ _ (F.map_id j) (G.map_id j)

omit [HasImages C] [HasImageMaps C] in
/-- The naturality square of `f` at a composite is the composite of the naturality squares. -/
theorem imageSq_comp (f : F ⟶ G) {a b c : J} (φ : a ⟶ b) (ψ : b ⟶ c) :
    imageSq f (φ ≫ ψ) = imageSq f φ ≫ imageSq f ψ :=
  Arrow.hom_ext _ _ (F.map_comp φ ψ) (G.map_comp φ ψ)

/-- The pointwise image of a natural transformation. -/
@[reducible]
def imageFunctor (f : F ⟶ G) : J ⥤ C where
  obj j := image (f.app j)
  map φ := image.map (imageSq f φ)
  map_id j := by rw [imageSq_id]; exact image.map_id _
  map_comp φ ψ := by rw [imageSq_comp]; exact image.map_comp _ _

/-- The inclusion of the pointwise image into the target. -/
def imageInclusion (f : F ⟶ G) : imageFunctor f ⟶ G where
  app j := image.ι (f.app j)
  naturality _ _ φ := image.map_ι (imageSq f φ)

/-- The map from the source to the pointwise image. -/
def imageProjection (f : F ⟶ G) : F ⟶ imageFunctor f where
  app j := factorThruImage (f.app j)
  naturality _ _ φ := (image.factor_map (imageSq f φ)).symm

/-- The inclusion of the pointwise image is a monomorphism. -/
instance monoImageInclusion (f : F ⟶ G) : Mono (imageInclusion f) :=
  have : ∀ j, Mono ((imageInclusion f).app j) := fun j ↦
    show Mono (image.ι (f.app j)) from inferInstance
  NatTrans.mono_of_mono_app _

/-- The factorization of a natural transformation through its pointwise image. -/
def monoFactorisation (f : F ⟶ G) : MonoFactorisation f where
  I := imageFunctor f
  m := imageInclusion f
  e := imageProjection f
  fac := by ext j; exact image.fac (f.app j)

section Pullbacks

variable [HasPullbacks C]

/-- The value at `j` of a factorization through a monomorphism in `J ⥤ C`. -/
@[reducible]
def appMonoFactorisation {f : F ⟶ G} (F' : MonoFactorisation f) (j : J) :
    MonoFactorisation (f.app j) where
  I := F'.I.obj j
  m := F'.m.app j
  m_mono := ((NatTrans.mono_iff_mono_app F'.m).mp F'.m_mono) j
  e := F'.e.app j
  fac := by rw [← NatTrans.comp_app, F'.fac]

omit [HasImageMaps C] in
/-- The lift of the image of `f.app j` to a factorization `F'` at `j`, followed by the monomorphism
of `F'`, is the inclusion of the image. -/
@[reassoc (attr := simp)]
theorem liftApp_fac {f : F ⟶ G} (F' : MonoFactorisation f) (j : J) :
    image.lift (appMonoFactorisation F' j) ≫ F'.m.app j = image.ι (f.app j) :=
  image.lift_fac _

/-- The map from the pointwise image to any factorization through a monomorphism. -/
def liftNatTrans {f : F ⟶ G} (F' : MonoFactorisation f) : imageFunctor f ⟶ F'.I where
  app j := image.lift (appMonoFactorisation F' j)
  naturality a b φ := by
    have hm : Mono (F'.m.app b) := (appMonoFactorisation F' b).m_mono
    rw [← cancel_mono (F'.m.app b)]
    simp only [Category.assoc, liftApp_fac, F'.m.naturality, liftApp_fac_assoc]
    exact image.map_ι (imageSq f φ)

/-- The pointwise image of a natural transformation is its image. -/
def isImage (f : F ⟶ G) : IsImage (monoFactorisation f) where
  lift F' := liftNatTrans F'
  lift_fac F' := by ext j; exact image.lift_fac (appMonoFactorisation F' j)

/-- A natural transformation of functors to `C` has an image. -/
instance hasImage (f : F ⟶ G) : HasImage f :=
  HasImage.mk ⟨_, isImage f⟩

/-- A functor category to a category with images, maps of images and pullbacks has images. -/
instance hasImages : HasImages (J ⥤ C) where
  has_image f := hasImage f

end Pullbacks

end DCAG.FunctorImages
