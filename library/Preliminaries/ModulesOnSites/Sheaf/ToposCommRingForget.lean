/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposCommRingForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback

/-!
# Forgetting the ring operations of the adjunction of Stacks 00YV

The inverse image of a sheaf of commutative rings along a finite-product-preserving functor of
sheaves of sets, `DCAG.Sheaves.ToposPullback.pullbackCommRingSheaf`, carries the transported ring
structure on the *same* underlying sheaf of sets: its sections over an object are by construction
the sections of the image of the underlying sheaf of sets of the given sheaf of rings. Forgetting
the ring operations therefore commutes with the inverse image on the nose, and this file carries
that fact up to the adjunction `f⁻¹ ⊣ f_*` on sheaves of commutative rings of Stacks 00YV: both
the unit and the hom-set bijection of the commutative-ring adjunction become those of the
set-level adjunction after forgetting the ring operations.

The comparison isomorphisms themselves are
`DCAG.Sheaves.ToposPullback.forgetPullbackCommRingSheafIso`,
`DCAG.Sheaves.ToposPushforward.inverseImageCommRingForgetIso` (both in
`library/Preliminaries/ModulesOnSites/Simplicial/ComponentRingedTopos/CommRingPullback.lean`) and
`DCAG.Sheaves.ToposPushforward.pushforwardCommRingForgetIso` (in
`library/Preliminaries/ModulesOnSites/Sheaf/ToposPushforwardModules/CommRingModuleData.lean`),
all of which are the identity in each component.

## Main results

* `DCAG.Sheaves.ToposPushforward.forget_map_commRingImageAdjunction_unit_app` and
  `DCAG.Sheaves.ToposPushforward.forget_map_commRingImageAdjunction_homEquiv`: forgetting the
  ring operations carries the unit and the hom-set bijection of Stacks 00YV on sheaves of
  commutative rings to those of `f⁻¹ ⊣ f_*` on sheaves of sets.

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
/-- Forgetting the ring operations carries the unit of the adjunction of Stacks 00YV on sheaves of
commutative rings to the unit of `f⁻¹ ⊣ f_*` on sheaves of sets.

The proof is in term mode throughout. The two comparison isomorphisms appearing in Mathlib's
formula for the unit of `CategoryTheory.Adjunction.restrictFullyFaithful` are identities, but their
source and target are two different *spellings* of one object, so `rw` and `simp` — which
type-check their motives at reducible transparency — cannot cancel them; `Eq.trans` and `congrArg`
elaborate at default transparency and can. -/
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

/-- Forgetting the ring operations carries the hom-set bijection of the adjunction of Stacks 00YV
on sheaves of commutative rings to the hom-set bijection of `f⁻¹ ⊣ f_*` on sheaves of sets. -/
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
