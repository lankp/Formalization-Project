/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/Trivialization/AdjunctionForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom

/-!
# The image adjunction for sheaves of commutative rings, on sheaves of sets

For a morphism of topoi `f`, the adjunction of `f⁻¹` and `f_*` on sheaves of commutative rings has
the unit, the counit and the bijection of the adjunction on sheaves of sets.

## Main results

* `DCAG.Sheaves.ToposPushforward.commRingImageAdjunction_counit_forget`: this statement for the
  counit.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget`: the form `f⁻¹O_D ⟶ O_C` of the
  structure map of a morphism of ringed topoi corresponds to the form `O_D ⟶ f_*O_C`, on sheaves of
  sets.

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

/-- On sheaves of sets, the form `f⁻¹O_D ⟶ O_C` of the structure map corresponds to the form `O_D ⟶
f_*O_C` under the adjunction. -/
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
  rw [h1, CategoryTheory.Functor.map_comp, h2]
  exact congrArg _ (commRingImageAdjunction_counit_forget ..)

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
