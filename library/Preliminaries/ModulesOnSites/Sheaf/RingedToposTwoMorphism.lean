/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposTwoMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp

/-!
# 2-morphisms of ringed topoi

Let `f` and `g` be morphisms of ringed topoi `(Sh(C), O_C) ⟶ (Sh(D), O_D)`.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.TwoMorphism`: a morphism of functors `f_* ⟶ g_*` that is
  compatible with the structure maps.
* `AlgebraicGeometry.RingedToposHom.TwoIso`: an isomorphism with this property, with its composition
  and its associator.

## References

* [Stacks Project, Definition 18.2.2 (Tag 04IC)](https://stacks.math.columbia.edu/tag/04IC)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe v u w v' u' w'

/-! ## 2-morphisms and 2-isomorphisms -/

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.ToposPushforward

universe v₁ u₁ w₁ v₂ u₂ w₂ v₃ u₃ w₃ v₄ u₄ w₄

variable {A : RingedTopos.{v₁, u₁, w₁}} {B : RingedTopos.{v₂, u₂, w₂}}
  [A.J.HasSheafCompose (forget RingCat.{w₁})]
  [B.J.HasSheafCompose (forget RingCat.{w₂})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]

/-- The structure map of a morphism of ringed topoi on underlying sheaves of sets, as a map `O_D ⟶
f_*O_C` of sheaves of sets. -/
noncomputable def forgetFSharp (f : RingedToposHom A B) :
    B.forgetRing.obj B.O ⟶ f.toToposHom.pushforward.obj (A.forgetRing.obj A.O) :=
  B.forgetRing.map f.fSharp

/-- A 2-morphism between two morphisms of ringed topoi: a morphism of functors `f_* ⟶ g_*` that is
compatible with the structure maps. -/
@[stacks 04IC "for morphisms given by adjoint pairs"]
structure TwoMorphism (f g : RingedToposHom A B) where
  /-- The underlying 2-morphism of the morphisms of topoi. -/
  t : f.toToposHom.pushforward ⟶ g.toToposHom.pushforward
  /-- Compatibility with the two maps from the structure sheaf of the target. -/
  commutes : forgetFSharp f ≫ t.app (A.forgetRing.obj A.O) = forgetFSharp g

/-- A 2-*isomorphism* of morphisms of ringed topoi: an isomorphism of the underlying direct image
functors which is compatible with the two structure maps. -/
structure TwoIso (f g : RingedToposHom A B) where
  /-- The underlying isomorphism of the direct-image functors. -/
  e : f.toToposHom.pushforward ≅ g.toToposHom.pushforward
  /-- Compatibility with the two maps from the structure sheaf of the target. -/
  commutes : forgetFSharp f ≫ e.hom.app (A.forgetRing.obj A.O) = forgetFSharp g

namespace TwoIso

variable {f g h : RingedToposHom A B}

/-- The 2-morphism underlying a 2-isomorphism of ringed topoi. -/
def toTwoMorphism (s : TwoIso f g) : TwoMorphism f g where
  t := s.e.hom
  commutes := s.commutes

/-- The underlying transformation of the 2-morphism of a 2-isomorphism `s` is `s.e.hom`. -/
@[simp]
theorem toTwoMorphism_t (s : TwoIso f g) : s.toTwoMorphism.t = s.e.hom := rfl

/-- The 2-morphism underlying a 2-isomorphism of ringed topoi is invertible. -/
instance isIso_toTwoMorphism_t (s : TwoIso f g) : IsIso s.toTwoMorphism.t :=
  inferInstanceAs (IsIso s.e.hom)

/-- The identity 2-isomorphism. -/
def refl (f : RingedToposHom A B) : TwoIso f f where
  e := Iso.refl f.toToposHom.pushforward
  commutes := Category.comp_id _

/-- The inverse of a 2-isomorphism of ringed topoi. -/
def symm (s : TwoIso f g) : TwoIso g f where
  e := s.e.symm
  commutes := by
    rw [← s.commutes, Category.assoc, Iso.symm_hom, s.e.hom_inv_id_app, Category.comp_id]

/-- Vertical composition of 2-isomorphisms of ringed topoi. -/
def trans (s : TwoIso f g) (s' : TwoIso g h) : TwoIso f h where
  e := s.e ≪≫ s'.e
  commutes := by
    rw [Iso.trans_hom, NatTrans.comp_app, ← Category.assoc, s.commutes, s'.commutes]

end TwoIso

/-! ### Whiskering and associativity -/

section Whiskering

variable {C : RingedTopos.{v₃, u₃, w₃}} {D : RingedTopos.{v₄, u₄, w₄}}
  [C.J.HasSheafCompose (forget RingCat.{w₃})]
  [D.J.HasSheafCompose (forget RingCat.{w₄})]
  [C.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]
  [D.J.HasSheafCompose (forget₂ CommRingCat.{w₄} RingCat.{w₄})]

attribute [local implicit_reducible] AlgebraicGeometry.RingedToposHom.comp MorphismOfTopoi.comp

/-- The structure map of a composite of morphisms of ringed topoi, on underlying sheaves of sets, is
the composite of the two structure maps. -/
theorem forgetFSharp_comp (g : RingedToposHom B C) (f : RingedToposHom A B) :
    forgetFSharp (g.comp f) =
      forgetFSharp g ≫ g.toToposHom.pushforward.map (forgetFSharp f) :=
  comp_fSharp_forget g f

namespace TwoIso

/-- Whiskering a 2-isomorphism on the right by a morphism of ringed topoi out of its target:
from `g ∘ f₁` to `g ∘ f₂`. -/
def whiskerRight {f₁ f₂ : RingedToposHom A B} (s : TwoIso f₁ f₂) (g : RingedToposHom B C) :
    TwoIso (g.comp f₁) (g.comp f₂) where
  e := Functor.isoWhiskerRight s.e g.toToposHom.pushforward
  commutes := by
    rw [forgetFSharp_comp g f₁, forgetFSharp_comp g f₂, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp, s.commutes]

/-- Whiskering a 2-isomorphism on the left by a morphism of ringed topoi into its source:
from `g₁ ∘ f` to `g₂ ∘ f`. -/
def whiskerLeft (f : RingedToposHom A B) {g₁ g₂ : RingedToposHom B C} (s : TwoIso g₁ g₂) :
    TwoIso (g₁.comp f) (g₂.comp f) where
  e := Functor.isoWhiskerLeft f.toToposHom.pushforward s.e
  commutes := by
    rw [forgetFSharp_comp g₁ f, forgetFSharp_comp g₂ f, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Category.assoc, s.e.hom.naturality, ← Category.assoc,
      s.commutes]

/-- Reassociating a composite of three morphisms of ringed topoi is a 2-isomorphism: the two
composites have the same direct image, and the two structure maps agree. -/
def associator (f : RingedToposHom A B) (g : RingedToposHom B C) (h : RingedToposHom C D) :
    TwoIso (h.comp (g.comp f)) ((h.comp g).comp f) where
  e := Functor.associator f.toToposHom.pushforward g.toToposHom.pushforward
    h.toToposHom.pushforward
  commutes := by
    have key : forgetFSharp (h.comp (g.comp f)) = forgetFSharp ((h.comp g).comp f) := by
      rw [forgetFSharp_comp h (g.comp f), forgetFSharp_comp g f,
        forgetFSharp_comp (h.comp g) f, forgetFSharp_comp h g, Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    exact (Category.comp_id _).trans key

end TwoIso

end Whiskering

end AlgebraicGeometry.RingedToposHom

end
