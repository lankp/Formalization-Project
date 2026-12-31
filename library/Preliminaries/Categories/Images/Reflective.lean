/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Images/Reflective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Images in a reflective subcategory

Let `i : D ⥤ C` be fully faithful with a left adjoint `L` that preserves monomorphisms. If `C` has
images, so has `D`: the image of `f : X ⟶ Y` is `L.obj (image (i.map f))`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace DCAG.ReflectiveImages

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {i : D ⥤ C}

section Construction

variable [i.Full] [i.Faithful] [i.PreservesMonomorphisms] [HasImages C]
  [L.PreservesMonomorphisms]

/-- The image under `i` of a mono factorisation. -/
@[reducible]
def mapMonoFactorisation {X Y : D} {f : X ⟶ Y} (F' : MonoFactorisation f) :
    MonoFactorisation (i.map f) where
  I := i.obj F'.I
  m := i.map F'.m
  m_mono := i.map_mono F'.m
  e := i.map F'.e
  fac := by rw [← i.map_comp, F'.fac]

/-- The reflection of the image factorisation of `i.map f`, as a factorisation of `f`. -/
noncomputable def monoFactorisation (adj : L ⊣ i) {X Y : D} (f : X ⟶ Y) :
    MonoFactorisation f where
  I := L.obj (image (i.map f))
  m := L.map (image.ι (i.map f)) ≫ adj.counit.app Y
  m_mono := mono_comp _ _
  e := inv (adj.counit.app X) ≫ L.map (factorThruImage (i.map f))
  fac := by
    rw [Category.assoc, ← Category.assoc (L.map (factorThruImage (i.map f))), ← L.map_comp,
      image.fac, adj.counit_naturality, IsIso.inv_hom_id_assoc]

/-- The reflected image factorisation is the image. -/
noncomputable def isImage (adj : L ⊣ i) {X Y : D} (f : X ⟶ Y) :
    IsImage (monoFactorisation adj f) where
  lift F' := L.map (image.lift (mapMonoFactorisation F')) ≫ adj.counit.app F'.I
  lift_fac F' := by
    have h : image.lift (mapMonoFactorisation F') ≫ i.map F'.m = image.ι (i.map f) :=
      image.lift_fac (mapMonoFactorisation F')
    have hn : adj.counit.app F'.I ≫ F'.m = L.map (i.map F'.m) ≫ adj.counit.app Y :=
      (adj.counit_naturality F'.m).symm
    change (L.map (image.lift (mapMonoFactorisation F')) ≫ adj.counit.app F'.I) ≫ F'.m
      = L.map (image.ι (i.map f)) ≫ adj.counit.app Y
    rw [Category.assoc, hn, ← Category.assoc, ← L.map_comp, h]

/-- Every morphism of `D` has an image. -/
theorem hasImage (adj : L ⊣ i) {X Y : D} (f : X ⟶ Y) : HasImage f :=
  HasImage.mk ⟨_, isImage adj f⟩

end Construction

/-- A reflective subcategory of a category with images has images if the reflector preserves
monomorphisms. -/
theorem hasImages_of_reflective (adj : L ⊣ i) [i.Full] [i.Faithful] [HasImages C]
    [L.PreservesMonomorphisms] : HasImages D :=
  have := i.preservesMonomorphisms_of_adjunction adj
  { has_image := fun f ↦ hasImage adj f }

end DCAG.ReflectiveImages
