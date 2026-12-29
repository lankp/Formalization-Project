/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/Trivialization/AdjunctionForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The commutative-ring image adjunction on underlying sheaves of sets

The adjunction `f⁻¹ ⊣ f_*` for sheaves of commutative rings along a morphism of topoi,
`DCAG.Sheaves.ToposPushforward.commRingImageAdjunction`, is obtained from the ring-valued
adjunction by restriction along the fully faithful inclusion of sheaves of commutative rings.
This file computes its unit, its counit and the inverse of its hom-set bijection on *underlying
sheaves of sets*, where they are the unit, the counit and the hom-set bijection of the
adjunction `f⁻¹ ⊣ f_*` of sheaves of sets.

Two consequences are recorded: the inverse-image form of the structure map of a morphism of
ringed topoi is the geometric adjunct of its direct-image form, and the direct image of sheaves
of commutative rings is an equivalence whenever the direct image of sheaves of sets is.

## Main results

* `DCAG.Sheaves.ToposPushforward.commRingImageAdjunction_unit_forget` and
  `.commRingImageAdjunction_counit_forget`: the unit and counit are those of `f⁻¹ ⊣ f_*`.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget`: on underlying sheaves of sets,
  the inverse-image form of the structure map is the adjunct of the direct-image form, written
  through the counit. This is the result that
  `library/Preliminaries/ModulesOnSites/Sheaf/RingedToposHom.lean` describes in its module
  documentation; it is named `_forget` rather than `_hom` because in this repository `_hom`
  denotes an iso's `.hom` component.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv`: the same with the
  adjunct written through the hom-set bijection of `f⁻¹ ⊣ f_*`.  This is the form to use when a
  computation needs the hom-set bijection rather than the counit.

There is no separate lemma saying that the inverse hom-set bijection of the ring-valued
adjunction is that of `f⁻¹ ⊣ f_*`.  The usable statements are
`fSharpInverseImage_forget_homEquiv` just named, together with the unit and counit lemmas above,
out of which a hom-set statement is recovered by `CategoryTheory.Adjunction.homEquiv_counit`.

## Implementation notes

The two comparison isomorphisms that `commRingImageAdjunction` restricts along,
`DCAG.Sheaves.ToposPullback.forgetCommRingSheafCompPullbackIso`, have identity components;
`forgetCommRingSheafCompPullbackIso_hom_app` and `_inv_app` record that, which is what collapses
`CategoryTheory.Adjunction.map_restrictFullyFaithful_unit_app` and
`.map_restrictFullyFaithful_counit_app` to the ring-valued unit and counit.

That the direct image is an equivalence is deduced from the adjunction rather than transported:
`sheafCompose J (forget CommRingCat)` reflects isomorphisms, because `forget CommRingCat` does,
so it suffices that the unit and counit be isomorphisms on underlying sheaves of sets, which is
what the lemmas above reduce them to.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]

/-- Forgetting commutativity commutes with the inverse image by the identity. -/
@[simp]
lemma forgetCommRingSheafCompPullbackIso_hom_app (A : Sheaf K CommRingCat.{ww'}) :
    (forgetCommRingSheafCompPullbackIso J Φ).hom.app A =
      𝟙 ((DCAG.forgetCommRingSheaf K ⋙ pullbackRingSheafFunctor J Φ).obj A) :=
  rfl

/-- The inverse comparison is also the identity. -/
@[simp]
lemma forgetCommRingSheafCompPullbackIso_inv_app (A : Sheaf K CommRingCat.{ww'}) :
    (forgetCommRingSheafCompPullbackIso J Φ).inv.app A =
      𝟙 ((pullbackCommRingSheafFunctor J Φ ⋙ DCAG.forgetCommRingSheaf J).obj A) :=
  rfl

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPushforward

open DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- Forgetting commutativity carries the counit of the commutative-ring image adjunction to the
counit of the ring image adjunction. -/
lemma commRingImageAdjunction_counit_forgetCommRing (O : Sheaf J CommRingCat.{ww}) :
    (DCAG.forgetCommRingSheaf J).map ((commRingImageAdjunction f).counit.app O) =
      ringCounit f (SheafOfModules.Tensor.ringSheaf O) := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (ringImageAdjunction f)
    (fullyFaithfulForgetCommRingSheaf K) (fullyFaithfulForgetCommRingSheaf J)
    (forgetCommRingSheafCompPullbackIso J f.inverseImage)
    (forgetCommRingSheafCompPullbackIso K f.pushforward) O
  rw [forgetCommRingSheafCompPullbackIso_inv_app,
    forgetCommRingSheafCompPullbackIso_inv_app] at h
  refine h.trans ?_
  have e : (inverseImageRingFunctor f).map
        (𝟙 ((pullbackCommRingSheafFunctor K f.pushforward ⋙
          DCAG.forgetCommRingSheaf K).obj O)) ≫
        ringCounit f (SheafOfModules.Tensor.ringSheaf O) =
          ringCounit f (SheafOfModules.Tensor.ringSheaf O) :=
    (congrArg (fun m ↦ m ≫ ringCounit f (SheafOfModules.Tensor.ringSheaf O))
      ((inverseImageRingFunctor f).map_id _)).trans (Category.id_comp _)
  exact (Category.id_comp _).trans e

/-- On underlying sheaves of sets, the counit of the commutative-ring image adjunction is the
counit of `f⁻¹ ⊣ f_*`. -/
@[simp]
lemma commRingImageAdjunction_counit_forget (O : Sheaf J CommRingCat.{ww}) :
    (sheafCompose J (forget CommRingCat.{ww})).map ((commRingImageAdjunction f).counit.app O) =
      f.adj.counit.app ((sheafCompose J (forget CommRingCat.{ww})).obj O) := by
  change (sheafCompose J (forget RingCat.{ww})).map
      ((DCAG.forgetCommRingSheaf J).map ((commRingImageAdjunction f).counit.app O)) = _
  rw [commRingImageAdjunction_counit_forgetCommRing]
  exact ringSheafMap_ringCounit f (SheafOfModules.Tensor.ringSheaf O)

end DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry

namespace RingedToposHom

open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- **The adjunctness of the two forms of the structure map**, described in the module
documentation of `library/Preliminaries/ModulesOnSites/Sheaf/RingedToposHom.lean`. On
underlying sheaves of sets, the inverse-image form `f⁻¹O_D ⟶ O_C` of the structure map of a morphism
of ringed topoi is the adjunct, under `f⁻¹ ⊣ f_*` for sheaves of sets, of the direct-image form. -/
lemma fSharpInverseImage_forget (f : RingedToposHom X Y) :
    X.forgetRing.map f.fSharpInverseImage =
      f.toToposHom.inverseImage.map (Y.forgetRing.map f.fSharp) ≫
        f.toToposHom.adj.counit.app (X.forgetRing.obj X.O) := by
  have h1 : f.fSharpInverseImage =
      (inverseImageCommRingFunctor f.toToposHom).map f.fSharp ≫
        (commRingImageAdjunction f.toToposHom).counit.app X.O :=
    (commRingImageAdjunction f.toToposHom).homEquiv_counit Y.O X.O f.fSharp
  have h2 : X.forgetRing.map ((inverseImageCommRingFunctor f.toToposHom).map f.fSharp) =
      f.toToposHom.inverseImage.map (Y.forgetRing.map f.fSharp) :=
    underlyingRingSheaf_map_pullbackCommRingSheafMap X.J (Φ := f.toToposHom.inverseImage) f.fSharp
  rw [h1, CategoryTheory.Functor.map_comp, h2, commRingImageAdjunction_counit_forget]
  rfl

/-- The same statement with the adjunct written through the hom-set bijection of
`f⁻¹ ⊣ f_*`. -/
lemma fSharpInverseImage_forget_homEquiv (f : RingedToposHom X Y) :
    X.forgetRing.map f.fSharpInverseImage =
      (f.toToposHom.adj.homEquiv (Y.forgetRing.obj Y.O) (X.forgetRing.obj X.O)).symm
        (Y.forgetRing.map f.fSharp) :=
  (fSharpInverseImage_forget f).trans
    (f.toToposHom.adj.homEquiv_counit (Y.forgetRing.obj Y.O) (X.forgetRing.obj X.O)
      (Y.forgetRing.map f.fSharp)).symm

end RingedToposHom

end AlgebraicGeometry
