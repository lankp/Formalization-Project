/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/IndexHomUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.FinallySmall

/-!
# Cofiltered limits of schemes at an unrestricted index morphism universe

The results of `Mathlib.AlgebraicGeometry.AffineTransitionLimit` hold for an index category
`I : Type u` with morphisms in any universe: the diagram factors through the full image of its
functor, whose morphisms lie in the universe of the schemes. The results so obtained carry a prime.

## Main definitions

* `CategoryTheory.Functor.FullImage`: the full image of a functor, on the objects of its source.
* `CategoryTheory.Functor.FullImage.isLimitCone`: a limit cone over a functor is one over its full
  image.

## Main results

* `AlgebraicGeometry.exists_map_eq_top'`: if the inverse image in the limit of an open of a stage is
  everything, so is that at a later stage.
-/

@[expose] public section

universe w v uI u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {I : Type uI} [Category.{v} I] {C : Type w} [Category.{u} C] (D : I ⥤ C)

/-- The full image of a functor `D : I ⥤ C`: the objects are those of `I`, and the morphisms are the
morphisms of `C` lying in the image of `D`. -/
structure FullImage (D : I ⥤ C) where
  /-- The index of `I` underlying an object of the full image. -/
  as : I

namespace FullImage

/-- The category structure on the full image: a morphism `j ⟶ k` is a morphism
`D.obj j.as ⟶ D.obj k.as` of `C` in the image of `D`, with the composition and identities of `C`. -/
instance : Category.{u} (FullImage D) where
  Hom j k := {g : D.obj j.as ⟶ D.obj k.as // ∃ f : j.as ⟶ k.as, D.map f = g}
  id j := ⟨𝟙 (D.obj j.as), 𝟙 j.as, D.map_id _⟩
  comp {_ _ _} g h := ⟨g.1 ≫ h.1, by
    obtain ⟨f, hf⟩ := g.2
    obtain ⟨f', hf'⟩ := h.2
    exact ⟨f ≫ f', by rw [D.map_comp, hf, hf']⟩⟩

/-- Two morphisms of the full image are equal as soon as their underlying morphisms of `C` are. -/
@[ext]
lemma hom_ext {j k : FullImage D} {g h : j ⟶ k} (H : g.1 = h.1) : g = h := Subtype.ext H

/-- The underlying morphism of `C` of an identity of the full image is the identity. -/
@[simp]
lemma id_val (j : FullImage D) : (𝟙 j : j ⟶ j).1 = 𝟙 (D.obj j.as) := rfl

/-- The underlying morphism of `C` of a composite in the full image is the composite of the
underlying morphisms. -/
@[simp]
lemma comp_val {j k l : FullImage D} (g : j ⟶ k) (h : k ⟶ l) :
    (g ≫ h).1 = g.1 ≫ h.1 := rfl

/-- The projection of the full image of `D` to the target category. -/
@[simps]
def ι : FullImage D ⥤ C where
  obj j := D.obj j.as
  map g := g.1

/-- The factorization of `D` through its full image. -/
@[simps]
def toFullImage : I ⥤ FullImage D where
  obj j := ⟨j⟩
  map f := ⟨D.map f, f, rfl⟩

/-- A choice of index morphism realizing a morphism of the full image of `D`. -/
noncomputable def hom {j k : FullImage D} (g : j ⟶ k) : j.as ⟶ k.as := g.2.choose

/-- The index morphism `hom D g` is sent by `D` to the morphism of `C` underlying `g`. -/
lemma map_hom {j k : FullImage D} (g : j ⟶ k) : D.map (hom D g) = (ι D).map g :=
  g.2.choose_spec

/-- The factorization of `D` through its full image is full: a morphism of the full image is by
definition the image of an index morphism. -/
instance : (toFullImage D).Full where
  map_surjective g := ⟨g.2.choose, hom_ext D g.2.choose_spec⟩

/-- The projection of the full image of `D` to the target category is faithful. -/
instance : (ι D).Faithful where
  map_injective h := hom_ext D h

/-- The full image of a functor out of a cofiltered (or empty) category is cofiltered (or empty):
two parallel morphisms are images of two index morphisms, and the image of an index morphism
equalizing those equalizes them. -/
instance [IsCofilteredOrEmpty I] : IsCofilteredOrEmpty (FullImage D) where
  cone_objs j k := by
    obtain ⟨l, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs j.as k.as
    exact ⟨⟨l⟩, ⟨D.map f, f, rfl⟩, ⟨D.map g, g, rfl⟩, trivial⟩
  cone_maps j k g h := by
    obtain ⟨f, hf⟩ := g.2
    obtain ⟨f', hf'⟩ := h.2
    obtain ⟨l, e, he⟩ := IsCofilteredOrEmpty.cone_maps f f'
    refine ⟨⟨l⟩, ⟨D.map e, e, rfl⟩, hom_ext D ?_⟩
    simp only [comp_val]
    rw [← hf, ← hf', ← D.map_comp, ← D.map_comp, he]

/-- The full image of a functor out of a cofiltered category is cofiltered. -/
instance [IsCofiltered I] : IsCofiltered (FullImage D) where
  nonempty := ⟨⟨IsCofiltered.nonempty.some⟩⟩

/-- The full image is `u`-small when `I` is, its objects being those of `I`. -/
instance [Small.{u} I] : Small.{u} (FullImage D) :=
  small_of_injective (f := FullImage.as) (fun ⟨_⟩ ⟨_⟩ h ↦ by simpa using h)

/-- The full image is always locally `u`-small: its hom types are subtypes of hom types of `C`. -/
instance : LocallySmall.{u} (FullImage D) where
  hom_small _ _ := small_self _

/-- The full image is essentially `u`-small when `I` is `u`-small. -/
instance [Small.{u} I] : EssentiallySmall.{u} (FullImage D) :=
  essentiallySmall_of_small_of_locallySmall _

/-- The factorization of `D` through its full image is an initial functor: an object of the
costructured-arrow category at `d` is an index `j` together with a morphism of the full image
`⟨j⟩ ⟶ d`, and such a morphism is by definition the image of an index morphism `j ⟶ d.as`, which
is a morphism to the costructured arrow `𝟙 d`. So every object of that category maps to a single
one, which makes it connected. -/
instance : (toFullImage D).Initial where
  out d := by
    have hhub : ∀ x : CostructuredArrow (toFullImage D) d,
        Nonempty (x ⟶ CostructuredArrow.mk (S := toFullImage D) (T := d) (Y := d.as) (𝟙 d)) := by
      intro x
      obtain ⟨f, hf⟩ := x.hom.2
      exact ⟨CostructuredArrow.homMk f (hom_ext D ((Category.comp_id (D.map f)).trans hf))⟩
    have : Nonempty (CostructuredArrow (toFullImage D) d) :=
      ⟨CostructuredArrow.mk (S := toFullImage D) (T := d) (Y := d.as) (𝟙 d)⟩
    refine zigzag_isConnected fun x y ↦ ?_
    exact (Zigzag.of_hom (hhub x).some).trans (Zigzag.of_inv (hhub y).some)

/-- The full image of a diagram is initially small if the index category is. -/
instance [InitiallySmall.{u} I] : InitiallySmall.{u} (FullImage D) :=
  InitiallySmall.mk' (fromInitialModel.{u} I ⋙ toFullImage D)

/-- A cone over `D` is a cone over the projection of the full image of `D`. -/
@[simps]
def cone (c : Cone D) : Cone (ι D) where
  pt := c.pt
  π :=
    { app := fun j ↦ c.π.app j.as
      naturality := fun _ _ g ↦ by
        obtain ⟨f, hf⟩ := g.2
        simp [ι, ← hf] }

/-- A cone over the projection of the full image of `D` is a cone over `D`. -/
@[simps]
def coneOfι (s : Cone (ι D)) : Cone D where
  pt := s.pt
  π :=
    { app := fun j ↦ s.π.app ⟨j⟩
      naturality := fun _ _ f ↦ s.π.naturality ((toFullImage D).map f) }

/-- A limit cone over `D` is a limit cone over the projection of the full image of `D`. -/
def isLimitCone {c : Cone D} (hc : IsLimit c) : IsLimit (cone D c) where
  lift s := hc.lift (coneOfι D s)
  fac s j := hc.fac (coneOfι D s) j.as
  uniq s m hm := hc.uniq (coneOfι D s) m fun j ↦ hm ⟨j⟩

end FullImage

end CategoryTheory.Functor

namespace AlgebraicGeometry

open CategoryTheory.Functor CategoryTheory.Functor.FullImage

/-! ### Transfer of the hypotheses of the diagram to its full image -/

section Transfer

variable {I : Type uI} [Category.{v} I] (D : I ⥤ Scheme.{u})

/-- The objects of the projection of the full image of `D` are quasi-compact when those of `D`
are. -/
instance compactSpace_fullImage_obj [∀ i : I, CompactSpace (D.obj i)]
    (j : FullImage D) : CompactSpace ((ι D).obj j) :=
  inferInstanceAs (CompactSpace (D.obj j.as))

/-- The objects of the projection of the full image of `D` are quasi-separated when those of `D`
are. -/
instance quasiSeparatedSpace_fullImage_obj [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (j : FullImage D) : QuasiSeparatedSpace ((ι D).obj j) :=
  inferInstanceAs (QuasiSeparatedSpace (D.obj j.as))

/-- The objects of the projection of the full image of `D` are nonempty when those of `D` are. -/
instance nonempty_fullImage_obj [∀ i : I, Nonempty (D.obj i)]
    (j : FullImage D) : Nonempty ((ι D).obj j) :=
  inferInstanceAs (Nonempty (D.obj j.as))

/-- The morphisms of the projection of the full image of `D` are affine when the transition
morphisms of `D` are. -/
instance isAffineHom_fullImage_map [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    {j k : FullImage D} (g : j ⟶ k) : IsAffineHom ((ι D).map g) :=
  map_hom D g ▸ (inferInstance : IsAffineHom (D.map (hom D g)))

end Transfer

/-! ### Limits of schemes -/

variable {I : Type u} [Category.{v} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

section

variable [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [IsCofiltered I]

include c in
/-- `AlgebraicGeometry.Scheme.compactSpace_of_isLimit` with the index morphism universe
unrestricted. -/
lemma Scheme.compactSpace_of_isLimit' (hc : IsLimit c)
    [∀ i : I, CompactSpace (D.obj i)] : CompactSpace c.pt :=
  Scheme.compactSpace_of_isLimit (ι D) (cone D c) (isLimitCone D hc)

include c in
/-- `AlgebraicGeometry.exists_map_eq_top` with the index morphism universe unrestricted. -/
lemma exists_map_eq_top' (hc : IsLimit c) [∀ i : I, CompactSpace (D.obj i)]
    {i : I} (U : (D.obj i).Opens) (hU : c.π.app i ⁻¹ᵁ U = ⊤) :
    ∃ (j : I) (f : j ⟶ i), D.map f ⁻¹ᵁ U = ⊤ := by
  obtain ⟨j, g, hj⟩ := exists_map_eq_top (ι D) (cone D c) (isLimitCone D hc) (i := ⟨i⟩) U hU
  exact ⟨j.as, hom D g, map_hom D g ▸ hj⟩

end

end AlgebraicGeometry
