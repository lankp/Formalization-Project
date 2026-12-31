/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposCommRingForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# The image adjunction for sheaves of commutative rings, on sheaves of sets

Let `f` be a morphism of topoi.

## Main results

* `DCAG.Sheaves.ToposPushforward.forget_map_commRingImageAdjunction_unit_app`: on sheaves of sets,
  the unit of the adjunction of `f⁻¹` and `f_*` for sheaves of commutative rings is that for sheaves
  of sets.
* `DCAG.Sheaves.ToposPushforward.forget_map_commRingImageAdjunction_homEquiv`: the same for the
  bijection of the adjunction.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.ToposPushforward

open DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

section Forget

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

omit [J.HasSheafCompose (forget CommRingCat.{ww})] in
/-- On sheaves of sets, the unit of the adjunction for sheaves of commutative rings is that for
sheaves of sets. -/
theorem forget_map_commRingImageAdjunction_unit_app (O : Sheaf K CommRingCat.{ww'}) :
    (sheafCompose K (forget CommRingCat.{ww'})).map ((commRingImageAdjunction f).unit.app O) =
      f.adj.unit.app ((sheafCompose K (forget CommRingCat.{ww'})).obj O) :=
  have h1 : (pushforwardRingFunctor f).map
        ((forgetCommRingSheafCompPullbackIso J f.inverseImage).hom.app O) ≫
      (forgetCommRingSheafCompPullbackIso K f.pushforward).hom.app
        ((inverseImageCommRingFunctor f).obj O) =
      𝟙 ((pushforwardRingFunctor f).obj
        ((DCAG.forgetCommRingSheaf K ⋙ pullbackRingSheafFunctor J f.inverseImage).obj O)) :=
    (Category.comp_id _).trans (CategoryTheory.Functor.map_id (pushforwardRingFunctor f)
      ((DCAG.forgetCommRingSheaf K ⋙ pullbackRingSheafFunctor J f.inverseImage).obj O))
  have hUnit : (DCAG.forgetCommRingSheaf K).map ((commRingImageAdjunction f).unit.app O) =
      ringUnit f (SheafOfModules.Tensor.ringSheaf O) :=
    (Adjunction.map_restrictFullyFaithful_unit_app (ringImageAdjunction f)
        (fullyFaithfulForgetCommRingSheaf K) (fullyFaithfulForgetCommRingSheaf J)
        (forgetCommRingSheafCompPullbackIso J f.inverseImage)
        (forgetCommRingSheafCompPullbackIso K f.pushforward) O).trans
      ((congrArg (fun m ↦ ringUnit f (SheafOfModules.Tensor.ringSheaf O) ≫ m) h1).trans
        (Category.comp_id _))
  (congrArg (sheafCompose K (forget RingCat.{ww'})).map hUnit).trans
    (DCAG.Sheaves.RingedToposModules.ringSheafMap_ringUnit f (SheafOfModules.Tensor.ringSheaf O))

/-- On sheaves of sets, the bijection of the adjunction for sheaves of commutative rings is that for
sheaves of sets. -/
theorem forget_map_commRingImageAdjunction_homEquiv (O : Sheaf K CommRingCat.{ww'})
    (R : Sheaf J CommRingCat.{ww}) (x : (inverseImageCommRingFunctor f).obj O ⟶ R) :
    (sheafCompose K (forget CommRingCat.{ww'})).map
        ((commRingImageAdjunction f).homEquiv O R x) =
      f.adj.homEquiv ((sheafCompose K (forget CommRingCat.{ww'})).obj O)
        ((sheafCompose J (forget CommRingCat.{ww})).obj R)
        ((sheafCompose J (forget CommRingCat.{ww})).map x) :=
  (congrArg (sheafCompose K (forget CommRingCat.{ww'})).map
      (Adjunction.homEquiv_apply (commRingImageAdjunction f) O R x)).trans
    (((sheafCompose K (forget CommRingCat.{ww'})).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (forget_map_commRingImageAdjunction_unit_app f O)
          (underlyingRingSheaf_map_pullbackCommRingSheafMap K (Φ := f.pushforward) x)).trans
        (Adjunction.homEquiv_apply f.adj _ _ _).symm))

end Forget

end DCAG.Sheaves.ToposPushforward

end
