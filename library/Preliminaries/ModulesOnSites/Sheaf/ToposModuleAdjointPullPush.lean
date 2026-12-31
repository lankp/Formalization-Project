/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleAdjointPullPush.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules

/-!
# The counit for sheaves of rings along a morphism of topoi

Let `f` be a morphism of topoi and `O` a sheaf of rings on its source.

## Main definitions

* `DCAG.Sheaves.ToposPushforward.ringCounit`: the morphism of sheaves of rings `f⁻¹f_*O ⟶ O`.

## References

* [Stacks Project, Tag 03D4](https://stacks.math.columbia.edu/tag/03D4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite
open CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.ToposPushforward

universe ww ww' vv uu vv' uu'

section RingCounit

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf J RingCat.{ww})

/-- The counit of the adjunction `f⁻¹ ⊣ f_*`, whiskered with the sections functor over a
fixed object of the source site. -/
noncomputable def counitSections (X : Cᵒᵖ) :
    (f.pushforward ⋙ f.inverseImage) ⋙ Sheaf.sectionsFunctor J X ⟶
      Sheaf.sectionsFunctor J X where
  app A := (Sheaf.sectionsFunctor J X).map (f.adj.counit.app A)
  naturality A B m := by
    dsimp
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg _ (f.adj.counit.naturality m)

/-- The canonical map `f⁻¹f_*O ⟶ O`, on sections over a fixed object, as a map of rings. -/
noncomputable def ringCounitApp (X : Cᵒᵖ) :
    (inverseImageRingSheaf f (pushforwardRingSheaf f O)).obj.obj X ⟶ O.obj.obj X :=
  letI := Sheaf.ringObjRing (pushforwardRingSheaf f O)
    (f.inverseImage ⋙ Sheaf.sectionsFunctor J X)
  RingCat.ofHom
    { toFun := (Sheaf.sectionsFunctor J X).map (f.adj.counit.app (Sheaf.ringSheaf O))
      map_add' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor J X).map (f.adj.counit.app (Sheaf.ringSheaf O)))
            (ringAddObj_comp K f.pushforward O
              (f.inverseImage ⋙ Sheaf.sectionsFunctor J X) x y)).trans
          ((Sheaf.ringAddObj_naturality O (counitSections f X) x y).trans
            (Sheaf.sectionsFunctor_map_ringAddHom O X _ _))
      map_mul' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor J X).map (f.adj.counit.app (Sheaf.ringSheaf O)))
            (ringMulObj_comp K f.pushforward O
              (f.inverseImage ⋙ Sheaf.sectionsFunctor J X) x y)).trans
          ((Sheaf.ringMulObj_naturality O (counitSections f X) x y).trans
            (Sheaf.sectionsFunctor_map_ringMulHom O X _ _))
      map_zero' :=
        (congrArg ((Sheaf.sectionsFunctor J X).map (f.adj.counit.app (Sheaf.ringSheaf O)))
            (ringZeroObj_comp K f.pushforward O
              (f.inverseImage ⋙ Sheaf.sectionsFunctor J X))).trans
          ((Sheaf.ringZeroObj_naturality O (counitSections f X)).trans
            (Sheaf.sectionsFunctor_map_ringZeroHom O X default))
      map_one' :=
        (congrArg ((Sheaf.sectionsFunctor J X).map (f.adj.counit.app (Sheaf.ringSheaf O)))
            (ringOneObj_comp K f.pushforward O
              (f.inverseImage ⋙ Sheaf.sectionsFunctor J X))).trans
          ((Sheaf.ringOneObj_naturality O (counitSections f X)).trans
            (Sheaf.sectionsFunctor_map_ringOneHom O X default)) }

/-- The canonical map `f⁻¹f_*O ⟶ O` as a morphism of sheaves of rings. -/
noncomputable def ringCounit :
    inverseImageRingSheaf f (pushforwardRingSheaf f O) ⟶ O where
  hom :=
    { app := fun X ↦ ringCounitApp f O X
      naturality := fun X Y g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact NatTrans.naturality_apply (f.adj.counit.app (Sheaf.ringSheaf O)).hom g x }

/-- The underlying morphism of sheaves of sets of `f⁻¹f_*O ⟶ O` is the counit of
`f⁻¹ ⊣ f_*` at the underlying sheaf of sets of `O`. -/
lemma ringSheafMap_ringCounit :
    (sheafCompose J (forget RingCat.{ww})).map (ringCounit f O) =
      f.adj.counit.app (Sheaf.ringSheaf O) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

/-- The composite `f_*O ⟶ f_*f⁻¹f_*O ⟶ f_*O` of the unit `ringUnit` and the direct image of the
counit `ringCounit` is the identity, read on underlying sheaves of sets. -/
lemma ringSheafMap_ringUnit_comp_pushforward_map_ringCounit :
    (sheafCompose K (forget RingCat.{ww'})).map
          (DCAG.Sheaves.ToposPushforward.ringUnit f (pushforwardRingSheaf f O)) ≫
        f.pushforward.map ((sheafCompose J (forget RingCat.{ww})).map (ringCounit f O)) =
      𝟙 (f.pushforward.obj (Sheaf.ringSheaf O)) := by
  rw [DCAG.Sheaves.RingedToposModules.ringSheafMap_ringUnit f (pushforwardRingSheaf f O),
    ringSheafMap_ringCounit f O]
  exact f.adj.right_triangle_components (Sheaf.ringSheaf O)

end RingCounit

end DCAG.Sheaves.ToposPushforward
