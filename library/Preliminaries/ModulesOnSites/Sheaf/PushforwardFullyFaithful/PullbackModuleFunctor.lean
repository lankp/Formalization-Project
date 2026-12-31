/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardFullyFaithful/PullbackModuleFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules

/-!
# Fully faithful functors on sheaves of modules

Let `Φ` be a functor between categories of sheaves of sets that preserves finite products.

## Main results

* `DCAG.Sheaves.ToposPullback.faithful_pullbackModuleFunctor`,
  `DCAG.Sheaves.ToposPullback.full_pullbackModuleFunctor`: if `Φ` is faithful, or fully faithful,
  then so is its action on sheaves of modules.
* `DCAG.Sheaves.ToposPushforward.fullyFaithfulPushforwardModuleFunctor`: the direct image of sheaves
  of modules along an embedding of topoi is fully faithful.

## References

* [Stacks Project, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Functor
open DCAG.Sheaves.RingedToposModules

universe ww ww' vv uu vv' uu'

namespace DCAG.Sheaves.ToposPullback

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'}) {G G' : SheafOfModules.{ww'} O}

/-- A square upstairs commutes if its `F`-image does, once both sides are rewritten through
comparison maps `c`, `c'` and a square `key` downstairs, for faithful `F`. -/
private theorem comp_eq_of_map_comp_eq {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    [F.Faithful] {X Y X' Y' : A} {a : X ⟶ Y} {a' : X' ⟶ Y'} {p : X ⟶ X'} {h : Y ⟶ Y'}
    {Z Z' : B} {c : F.obj X ⟶ Z} {c' : F.obj X' ⟶ Z'} {α : Z ⟶ F.obj Y} {α' : Z' ⟶ F.obj Y'}
    {q : Z ⟶ Z'} (hα : F.map a = c ≫ α) (hα' : F.map a' = c' ≫ α')
    (nat : F.map p ≫ c' = c ≫ q) (key : α ≫ F.map h = q ≫ α') : a ≫ h = p ≫ a' := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, hα, hα', Category.assoc, key, ← Category.assoc, ← nat,
    Category.assoc]

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- A morphism of the underlying sheaves of sets of two sheaves of `O`-modules whose `Φ`-image is
the underlying morphism of a morphism of the transported sheaves of modules is additive. -/
lemma moduleAddHom_comp_of_map_eq [Φ.Faithful]
    (g : (pullbackModuleFunctor J Φ O).obj G ⟶ (pullbackModuleFunctor J Φ O).obj G')
    (h : moduleSheaf O G ⟶ moduleSheaf O G')
    (hmap : Φ.map h = (moduleSheafFunctor (pullbackRingSheaf J Φ O)).map g) :
    moduleAddHom O G ≫ h = Limits.prod.map h h ≫ moduleAddHom O G' := by
  have key : moduleAddHom (pullbackRingSheaf J Φ O) ((pullbackModuleFunctor J Φ O).obj G) ≫
      Φ.map h = Limits.prod.map (Φ.map h) (Φ.map h) ≫
        moduleAddHom (pullbackRingSheaf J Φ O) ((pullbackModuleFunctor J Φ O).obj G') := by
    rw [hmap]
    exact moduleAddHom_comp_moduleSheafFunctor_map g
  exact comp_eq_of_map_comp_eq Φ (moduleAdd_map_aux' J Φ O G) (moduleAdd_map_aux' J Φ O G')
    (Limits.prodComparison_natural Φ h h) key

/-- A morphism of sheaves of sets between sheaves of modules commutes with scalar multiplication if
its image under `Φ` is a morphism of sheaves of modules. -/
lemma moduleSMulHom_comp_of_map_eq [Φ.Faithful]
    (g : (pullbackModuleFunctor J Φ O).obj G ⟶ (pullbackModuleFunctor J Φ O).obj G')
    (h : moduleSheaf O G ⟶ moduleSheaf O G')
    (hmap : Φ.map h = (moduleSheafFunctor (pullbackRingSheaf J Φ O)).map g) :
    moduleSMulHom O G ≫ h =
      Limits.prod.map (𝟙 (Sheaf.ringSheaf O)) h ≫ moduleSMulHom O G' := by
  have key := ((congrArg (fun t ↦ moduleSMulHom (pullbackRingSheaf J Φ O)
      ((pullbackModuleFunctor J Φ O).obj G) ≫ t) hmap).trans
    (moduleSMulHom_comp_moduleSheafFunctor_map g)).trans
      (congrArg (fun t ↦ Limits.prod.map (𝟙 (Sheaf.ringSheaf (pullbackRingSheaf J Φ O))) t ≫
        moduleSMulHom (pullbackRingSheaf J Φ O) ((pullbackModuleFunctor J Φ O).obj G'))
        hmap.symm)
  have nat : Φ.map (Limits.prod.map (𝟙 (Sheaf.ringSheaf O)) h) ≫
        Limits.prodComparison Φ (Sheaf.ringSheaf O) (moduleSheaf O G') =
      Limits.prodComparison Φ (Sheaf.ringSheaf O) (moduleSheaf O G) ≫
        Limits.prod.map (𝟙 (Φ.obj (Sheaf.ringSheaf O))) (Φ.map h) :=
    (Limits.prodComparison_natural Φ (𝟙 (Sheaf.ringSheaf O)) h).trans
      (congrArg (fun t ↦ Limits.prodComparison Φ (Sheaf.ringSheaf O) (moduleSheaf O G) ≫
        Limits.prod.map t (Φ.map h)) (Φ.map_id (Sheaf.ringSheaf O)))
  exact comp_eq_of_map_comp_eq Φ (moduleSMul_map_aux' J Φ O G) (moduleSMul_map_aux' J Φ O G')
    nat key

/-- The action on sheaves of modules of a faithful functor is faithful. -/
instance faithful_pullbackModuleFunctor [Φ.Faithful] :
    (pullbackModuleFunctor J Φ O).Faithful := by
  have h : (pullbackModuleFunctor J Φ O ⋙
      moduleSheafFunctor (pullbackRingSheaf J Φ O)).Faithful := by
    rw [show pullbackModuleFunctor J Φ O ⋙ moduleSheafFunctor (pullbackRingSheaf J Φ O) =
      moduleSheafFunctor O ⋙ Φ from rfl]
    infer_instance
  exact Functor.Faithful.of_comp (pullbackModuleFunctor J Φ O)
    (moduleSheafFunctor (pullbackRingSheaf J Φ O))

/-- Transport of sheaves of modules along a fully faithful functor is full. -/
instance full_pullbackModuleFunctor [Φ.Full] [Φ.Faithful] :
    (pullbackModuleFunctor J Φ O).Full where
  map_surjective {G G'} g := by
    refine ⟨homEquivSubtype.symm
      ⟨Φ.preimage ((moduleSheafFunctor (pullbackRingSheaf J Φ O)).map g),
        moduleAddHom_comp_of_map_eq Φ O g _ (Φ.map_preimage _),
        moduleSMulHom_comp_of_map_eq Φ O g _ (Φ.map_preimage _)⟩, ?_⟩
    exact hom_ext_moduleSheafFunctor (Φ.map_preimage _)

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPushforward

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww'))) (O : Sheaf J RingCat.{ww})

/-- The direct image of sheaves of modules along a morphism of topoi whose direct image on
sheaves of sets is faithful is faithful. -/
instance faithful_pushforwardModuleFunctor [f.pushforward.Faithful] :
    (pushforwardModuleFunctor f O).Faithful :=
  DCAG.Sheaves.ToposPullback.faithful_pullbackModuleFunctor f.pushforward O

/-- The direct image of sheaves of modules along a morphism of topoi whose direct image on
sheaves of sets is fully faithful is full. -/
instance full_pushforwardModuleFunctor [f.pushforward.Full] [f.pushforward.Faithful] :
    (pushforwardModuleFunctor f O).Full :=
  DCAG.Sheaves.ToposPullback.full_pullbackModuleFunctor f.pushforward O

/-- If the direct image of sheaves of sets is fully faithful, then so is the direct image of sheaves
of modules. -/
noncomputable def fullyFaithfulPushforwardModuleFunctor
    [f.pushforward.Full] [f.pushforward.Faithful] :
    (pushforwardModuleFunctor f O).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

end DCAG.Sheaves.ToposPushforward

end
