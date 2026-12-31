/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingSubsheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Subsheaves of a sheaf of commutative rings, and images

A morphism of sheaves of commutative rings on a site has an image: the sections of the target that
are locally in the range.

## Main definitions

* `DCAG.CategoryTheory.RingSubpresheaf`: a subring of the ring of sections over every object,
  stable under restriction.
* `DCAG.CategoryTheory.RingSubpresheaf.sheafify`: its sheafification.
* `DCAG.CategoryTheory.RingSubpresheaf.range`: the range of a morphism of presheaves of
  commutative rings.
* `DCAG.CategoryTheory.Sheaf.ringImage`: the image of a morphism of sheaves of commutative rings.

## Main results

* `DCAG.CategoryTheory.RingSubpresheaf.sheafify_isSheaf` and
  `DCAG.CategoryTheory.RingSubpresheaf.sheafify_le`: the sheafification of a subpresheaf of rings
  of a sheaf is the smallest subsheaf of rings that contains it.
* `DCAG.CategoryTheory.Sheaf.ringImageFactorisation`: the image factorization. Hence sheaves of
  commutative rings have images.

## Implementation notes

The rings live in the universe `max v u`, since only there is a presheaf of rings known to be a
sheaf if and only if its presheaf of sets is one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w v u

namespace DCAG.CategoryTheory

/-- A subpresheaf of rings of a presheaf of commutative rings `F`: a subring of the sections of `F`
over every object, stable under restriction. -/
@[ext]
structure RingSubpresheaf {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ CommRingCat.{w}) where
  /-- The subring of sections over an object. -/
  obj (U : Cᵒᵖ) : Subring (F.obj U)
  /-- The subrings are stable under the restriction maps of `F`. -/
  map {U V : Cᵒᵖ} (i : U ⟶ V) (x : F.obj U) (hx : x ∈ obj U) : (F.map i).hom x ∈ obj V

namespace RingSubpresheaf

variable {C : Type u} [Category.{v} C] {F F' F'' : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Subpresheaves of rings are ordered by inclusion of the subrings over every object. -/
instance : PartialOrder (RingSubpresheaf F) :=
  PartialOrder.lift obj fun _ _ ↦ RingSubpresheaf.ext

variable (G : RingSubpresheaf F)

/-- The subpresheaf of sets of a subpresheaf of rings. -/
@[simps obj]
def toSubfunctor : Subfunctor (F ⋙ forget CommRingCat) where
  obj U := (G.obj U : Set (F.obj U))
  map i x hx := G.map i x hx

/-- The presheaf of commutative rings of a subpresheaf of rings. -/
@[simps obj]
def toPresheaf : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := CommRingCat.of (G.obj U)
  map {U V} i :=
    CommRingCat.ofHom ((F.map i).hom.restrict (G.obj U) (G.obj V) fun x hx ↦ G.map i x hx)
  map_id U := by
    ext x
    change (F.map (𝟙 U)).hom x.val = x.val
    simp
  map_comp i j := by
    ext x
    change (F.map (i ≫ j)).hom x.val = (F.map j).hom ((F.map i).hom x.val)
    simp

/-- The inclusion of a subpresheaf of rings. -/
@[simps app]
def ι : G.toPresheaf ⟶ F where
  app U := CommRingCat.ofHom (G.obj U).subtype
  naturality _ _ _ := rfl

/-- The inclusion of a subpresheaf of rings is injective on sections. -/
theorem ι_app_injective (U : Cᵒᵖ) : Function.Injective (G.ι.app U).hom :=
  Subtype.val_injective

/-- The presheaf of sets of `G.toPresheaf` is the one of `G.toSubfunctor`. -/
def forgetIso : G.toPresheaf ⋙ forget CommRingCat ≅ G.toSubfunctor.toFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The inclusion of a subpresheaf of rings into a larger one. -/
@[simps app]
def homOfLE {G G' : RingSubpresheaf F} (h : G ≤ G') : G.toPresheaf ⟶ G'.toPresheaf where
  app U := CommRingCat.ofHom (Subring.inclusion (h U))
  naturality _ _ _ := rfl

/-- The composite of `homOfLE h` with the inclusion of `G'` is the inclusion of `G`. -/
@[reassoc]
theorem homOfLE_ι {G G' : RingSubpresheaf F} (h : G ≤ G') : homOfLE h ≫ G'.ι = G.ι :=
  rfl

section Lift

variable (f : F' ⟶ F) {G}

/-- A morphism of presheaves of commutative rings with values in a subpresheaf of rings factors
through it. -/
@[simps app]
def lift (hf : ∀ (U : Cᵒᵖ) (x : F'.obj U), (f.app U).hom x ∈ G.obj U) : F' ⟶ G.toPresheaf where
  app U := CommRingCat.ofHom ((f.app U).hom.codRestrict (G.obj U) (hf U))
  naturality U V i := by
    ext x
    exact Subtype.ext (congrArg (fun g : F'.obj U ⟶ F.obj V ↦ g.hom x) (f.naturality i))

/-- The composite of `lift f hf` with the inclusion is `f`. -/
@[reassoc]
theorem lift_ι (hf : ∀ (U : Cᵒᵖ) (x : F'.obj U), (f.app U).hom x ∈ G.obj U) :
    lift f hf ≫ G.ι = f :=
  rfl

end Lift

section Range

/-- The range of a morphism of presheaves of commutative rings. -/
@[simps obj]
def range (f : F' ⟶ F) : RingSubpresheaf F where
  obj U := (f.app U).hom.range
  map {U V} i x hx := by
    obtain ⟨y, rfl⟩ := RingHom.mem_range.mp hx
    exact RingHom.mem_range.mpr
      ⟨(F'.map i).hom y, congrArg (fun g : F'.obj U ⟶ F.obj V ↦ g.hom y) (f.naturality i)⟩

/-- The range of `f` is contained in `G` if and only if all values of `f` lie in `G`. -/
theorem range_le_iff {f : F' ⟶ F} {G : RingSubpresheaf F} :
    range f ≤ G ↔ ∀ (U : Cᵒᵖ) (x : F'.obj U), (f.app U).hom x ∈ G.obj U := by
  refine ⟨fun h U x ↦ h U (RingHom.mem_range_self _ x), fun h U x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_range.mp hx
  exact h U y

/-- The factorization of a morphism of presheaves of commutative rings through its range. -/
def toRange (f : F' ⟶ F) : F' ⟶ (range f).toPresheaf :=
  lift f fun _ x ↦ RingHom.mem_range.mpr ⟨x, rfl⟩

/-- The composite of `toRange f` with the inclusion of the range is `f`. -/
@[reassoc]
theorem toRange_ι (f : F' ⟶ F) : toRange f ≫ (range f).ι = f :=
  lift_ι f _

/-- A morphism of presheaves of commutative rings that is injective on sections is an isomorphism
onto its range. -/
theorem isIso_toRange (f : F' ⟶ F) (h : ∀ U, Function.Injective (f.app U).hom) :
    IsIso (toRange f) := by
  have : ∀ U, IsIso ((toRange f).app U) := fun U ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ h U (congrArg Subtype.val hxy), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := RingHom.mem_range.mp y.2
    exact ⟨x, Subtype.ext hx⟩
  exact NatIso.isIso_of_isIso_app _

end Range

section Sheafify

variable (J : GrothendieckTopology C)

/-- The sheafification of a subpresheaf of rings: the sections that lie in it locally. -/
def sheafify : RingSubpresheaf F where
  obj U :=
    { carrier := (G.toSubfunctor.sheafify J).obj U
      mul_mem' := fun {x y} hx hy ↦ J.superset_covering
        (S := G.toSubfunctor.sieveOfSection x ⊓ G.toSubfunctor.sieveOfSection y)
        (fun V g hg ↦ (congrArg (· ∈ G.obj (op V)) (map_mul (F.map g.op).hom x y)).mpr
          (mul_mem hg.1 hg.2)) (J.intersection_covering hx hy)
      one_mem' := J.superset_covering
        (fun V g _ ↦ (congrArg (· ∈ G.obj (op V)) (map_one (F.map g.op).hom)).mpr (one_mem _))
        (J.top_mem _)
      add_mem' := fun {x y} hx hy ↦ J.superset_covering
        (S := G.toSubfunctor.sieveOfSection x ⊓ G.toSubfunctor.sieveOfSection y)
        (fun V g hg ↦ (congrArg (· ∈ G.obj (op V)) (map_add (F.map g.op).hom x y)).mpr
          (add_mem hg.1 hg.2)) (J.intersection_covering hx hy)
      zero_mem' := J.superset_covering
        (fun V g _ ↦ (congrArg (· ∈ G.obj (op V)) (map_zero (F.map g.op).hom)).mpr (zero_mem _))
        (J.top_mem _)
      neg_mem' := fun {x} hx ↦ J.superset_covering
        (fun V g hg ↦ (congrArg (· ∈ G.obj (op V)) (map_neg (F.map g.op).hom x)).mpr
          (neg_mem hg)) hx }
  map i _ hx := (G.toSubfunctor.sheafify J).map i hx

/-- A section lies in `G.sheafify J` if and only if the sieve on which it restricts into `G` is
covering. -/
theorem mem_sheafify_iff {U : Cᵒᵖ} {x : F.obj U} :
    x ∈ (G.sheafify J).obj U ↔ G.toSubfunctor.sieveOfSection x ∈ J (unop U) :=
  Iff.rfl

/-- A subpresheaf of rings is contained in its sheafification. -/
theorem le_sheafify : G ≤ G.sheafify J :=
  G.toSubfunctor.le_sheafify J

variable {G J}

/-- If `F` is a sheaf, then the sheafification of `G` is contained in every subsheaf of rings that
contains `G`. -/
theorem sheafify_le {G G' : RingSubpresheaf F} (h : G ≤ G')
    (hF : Presieve.IsSheaf J (F ⋙ forget CommRingCat))
    (hG' : Presieve.IsSheaf J G'.toSubfunctor.toFunctor) : G.sheafify J ≤ G' :=
  Subfunctor.sheafify_le (G := G.toSubfunctor) (G' := G'.toSubfunctor) h hF hG'

/-- If `F` is a sheaf, then the presheaf of sets of `G.sheafify J` is a sheaf. -/
theorem sheafify_isSheaf (hF : Presieve.IsSheaf J (F ⋙ forget CommRingCat)) :
    Presieve.IsSheaf J (G.sheafify J).toSubfunctor.toFunctor :=
  G.toSubfunctor.sheafify_isSheaf hF

end Sheafify

end RingSubpresheaf

namespace RingSubpresheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {F F' : Cᵒᵖ ⥤ CommRingCat.{max v u}}

/-- A presheaf of commutative rings is a sheaf if and only if its presheaf of sets is one. -/
theorem isSheaf_iff_isSheaf_forget (F : Cᵒᵖ ⥤ CommRingCat.{max v u}) :
    Presheaf.IsSheaf J F ↔ Presieve.IsSheaf J (F ⋙ forget CommRingCat) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J F (forget CommRingCat),
    isSheaf_iff_isSheaf_of_type]

/-- The presheaf `G.toPresheaf` is a sheaf if and only if the presheaf of sets of `G` is one. -/
theorem isSheaf_toPresheaf_iff (G : RingSubpresheaf F) :
    Presheaf.IsSheaf J G.toPresheaf ↔ Presieve.IsSheaf J G.toSubfunctor.toFunctor :=
  (isSheaf_iff_isSheaf_forget J G.toPresheaf).trans
    ⟨Presieve.isSheaf_iso J G.forgetIso, Presieve.isSheaf_iso J G.forgetIso.symm⟩

/-- If `F` is a sheaf, then the presheaf of rings of `G.sheafify J` is a sheaf. -/
theorem isSheaf_toPresheaf_sheafify (G : RingSubpresheaf F) (hF : Presheaf.IsSheaf J F) :
    Presheaf.IsSheaf J (G.sheafify J).toPresheaf :=
  (isSheaf_toPresheaf_iff J _).mpr (G.sheafify_isSheaf ((isSheaf_iff_isSheaf_forget J F).mp hF))

/-- The inclusion of a subpresheaf of rings is a monomorphism. -/
instance mono_ι (G : RingSubpresheaf F) : Mono G.ι :=
  (NatTrans.mono_iff_mono_app G.ι).mpr fun U ↦
    ConcreteCategory.mono_of_injective _ (G.ι_app_injective U)

end RingSubpresheaf

namespace Sheaf

open RingSubpresheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : CategoryTheory.Sheaf J CommRingCat.{max v u}}

/-- The image of a morphism of sheaves of commutative rings: the sheafification of its range. -/
def ringImage (f : F ⟶ G) : CategoryTheory.Sheaf J CommRingCat.{max v u} :=
  ⟨((range f.hom).sheafify J).toPresheaf, isSheaf_toPresheaf_sheafify J _ G.property⟩

/-- The inclusion of the image of a morphism of sheaves of commutative rings. -/
def ringImageι (f : F ⟶ G) : ringImage f ⟶ G :=
  ObjectProperty.homMk ((range f.hom).sheafify J).ι

/-- The factorization of a morphism of sheaves of commutative rings through its image. -/
def toRingImage (f : F ⟶ G) : F ⟶ ringImage f :=
  ObjectProperty.homMk (lift f.hom fun U x ↦
    le_sheafify _ J U (RingHom.mem_range.mpr ⟨x, rfl⟩))

/-- The composite of `toRingImage f` with the inclusion of the image is `f`. -/
@[reassoc]
theorem toRingImage_ringImageι (f : F ⟶ G) : toRingImage f ≫ ringImageι f = f :=
  ObjectProperty.hom_ext _ (lift_ι _ _)

/-- The inclusion of the image is a monomorphism. -/
instance mono_ringImageι (f : F ⟶ G) : Mono (ringImageι f) :=
  have : Mono (ringImageι f).hom := mono_ι _
  CategoryTheory.Sheaf.Hom.mono_of_presheaf_mono _ _ (ringImageι f)

section MonoFactorisation

variable {f : F ⟶ G}

/-- The middle object of a factorization of `f` through a monomorphism is isomorphic to the range of
the monomorphism. -/
noncomputable def monoFactorisationRangeIso (I : Limits.MonoFactorisation f) :
    I.I.obj ≅ (range I.m.hom).toPresheaf :=
  have hm : Mono I.m.hom := (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono J _ _).mp I.m_mono
  have hinj : ∀ U, Function.Injective (I.m.hom.app U).hom := fun U ↦ by
    have : Mono (I.m.hom.app U) := (NatTrans.mono_iff_mono_app I.m.hom).mp hm U
    exact ConcreteCategory.injective_of_mono_of_preservesPullback _
  have := isIso_toRange _ hinj
  asIso (toRange I.m.hom)

/-- The morphism of `monoFactorisationRangeIso I` is `toRange I.m.hom`. -/
theorem monoFactorisationRangeIso_hom (I : Limits.MonoFactorisation f) :
    (monoFactorisationRangeIso I).hom = toRange I.m.hom :=
  rfl

/-- The composite of the inverse of `monoFactorisationRangeIso I` with `I.m` is the inclusion of the
range of `I.m`. -/
@[reassoc]
theorem monoFactorisationRangeIso_inv_comp (I : Limits.MonoFactorisation f) :
    (monoFactorisationRangeIso I).inv ≫ I.m.hom = (range I.m.hom).ι := by
  rw [Iso.inv_comp_eq, monoFactorisationRangeIso_hom, toRange_ι]

/-- The image of `f` is contained in the range of every monomorphism through which `f` factors. -/
theorem sheafify_range_le (I : Limits.MonoFactorisation f) :
    (range f.hom).sheafify J ≤ range I.m.hom := by
  have hsheaf : Presieve.IsSheaf J (range I.m.hom).toSubfunctor.toFunctor :=
    (isSheaf_toPresheaf_iff J _).mp
      ((Presheaf.isSheaf_of_iso_iff (monoFactorisationRangeIso I)).mp I.I.property)
  refine sheafify_le ?_ ((isSheaf_iff_isSheaf_forget J G.obj).mp G.property) hsheaf
  rw [range_le_iff]
  intro U x
  refine RingHom.mem_range.mpr ⟨(I.e.hom.app U).hom x, ?_⟩
  exact congrArg (fun g : F ⟶ G ↦ (g.hom.app U).hom x) I.fac

end MonoFactorisation

/-- The factorization of a morphism of sheaves of commutative rings through its image is an image
factorization. -/
noncomputable def ringImageFactorisation (f : F ⟶ G) : Limits.ImageFactorisation f where
  F :=
    { I := ringImage f
      m := ringImageι f
      e := toRingImage f
      fac := toRingImage_ringImageι f }
  isImage :=
    { lift := fun I ↦ ObjectProperty.homMk
        (RingSubpresheaf.homOfLE (sheafify_range_le I) ≫ (monoFactorisationRangeIso I).inv)
      lift_fac := fun I ↦ ObjectProperty.hom_ext _ (by
        change (RingSubpresheaf.homOfLE (sheafify_range_le I) ≫
          (monoFactorisationRangeIso I).inv) ≫ I.m.hom = ((range f.hom).sheafify J).ι
        rw [Category.assoc, monoFactorisationRangeIso_inv_comp, homOfLE_ι]) }

/-- Sheaves of commutative rings have images. -/
instance hasImages : Limits.HasImages (CategoryTheory.Sheaf J CommRingCat.{max v u}) :=
  ⟨fun f ↦ ⟨⟨ringImageFactorisation f⟩⟩⟩

end Sheaf

end DCAG.CategoryTheory

namespace TopCat.Sheaf

universe u'

/-- Sheaves of commutative rings on a topological space have images. -/
instance hasImages (X : TopCat.{u'}) :
    CategoryTheory.Limits.HasImages (TopCat.Sheaf CommRingCat.{u'} X) :=
  inferInstanceAs
    (CategoryTheory.Limits.HasImages
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u'}))

end TopCat.Sheaf
