/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/FilteredColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.StrictCocone
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The strictification of a pseudofunctor on a category with a terminal object

A pseudofunctor on the category `I` with a terminal object added is a pseudofunctor on `I` with a
pseudonatural cocone. This file applies the strictification to it, after a lift of the categories to
a common universe, and states the coherence of the result in terms of the given pseudofunctor.

## Main definitions

* `CategoryTheory.Pseudofunctor.Strictification.smallTerminalDiagram`,
  `CategoryTheory.Pseudofunctor.Strictification.smallTerminalCocone`: the pseudofunctor on `I` and
  the cocone of its strictification

## Main results

* `CategoryTheory.Pseudofunctor.Strictification.smallTerminalTransition_id`,
  `CategoryTheory.Pseudofunctor.Strictification.smallTerminalTransition_comp`,
  `CategoryTheory.Pseudofunctor.Strictification.smallTerminalLeg_compatibility`: the coherence
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor.Strictification

section

universe uIndex vIndex uObject vMorphism

variable {Index : Type uIndex} [Category.{vIndex} Index]
variable (diagram : LocallyDiscrete (WithTerminal Index) ⥤ᵖ Cat.{vMorphism, uObject})

/-- The restriction to `Index` of a pseudofunctor on `WithTerminal Index`. -/
abbrev terminalRestriction : LocallyDiscrete Index ⥤ᵖ Cat.{vMorphism, uObject} :=
  (WithTerminal.incl : Index ⥤ WithTerminal Index).toPseudofunctor.comp diagram

/-- The composition isomorphism of `terminalRestriction diagram` is that of `diagram`. -/
lemma terminalRestriction_mapComp_hom_app {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (object : (terminalRestriction diagram).obj ⟨source⟩) :
    ((terminalRestriction diagram).mapComp first.toLoc second.toLoc).hom.toNatTrans.app object =
      (diagram.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map first).toLoc
        ((WithTerminal.incl : Index ⥤ WithTerminal Index).map second).toLoc).hom.toNatTrans.app
          object :=
  (congrArg (· ≫ _) (diagram.map₂_eqToHom_app rfl object)).trans (Category.id_comp _)

/-- The inverse composition isomorphism of `terminalRestriction diagram` is that of `diagram`. -/
lemma terminalRestriction_mapComp_inv_app {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (object : (terminalRestriction diagram).obj ⟨source⟩) :
    ((terminalRestriction diagram).mapComp first.toLoc second.toLoc).inv.toNatTrans.app object =
      (diagram.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map first).toLoc
        ((WithTerminal.incl : Index ⥤ WithTerminal Index).map second).toLoc).inv.toNatTrans.app
          object :=
  (congrArg (_ ≫ ·) (diagram.map₂_eqToHom_app rfl object)).trans (Category.comp_id _)

/-- The unit isomorphism of `terminalRestriction diagram` is that of `diagram`. -/
lemma terminalRestriction_mapId_hom_app (stage : Index)
    (object : (terminalRestriction diagram).obj ⟨stage⟩) :
    ((terminalRestriction diagram).mapId ⟨stage⟩).hom.toNatTrans.app object =
      (diagram.mapId ⟨WithTerminal.of stage⟩).hom.toNatTrans.app object :=
  (congrArg (· ≫ _) (diagram.map₂_eqToHom_app rfl object)).trans (Category.id_comp _)

/-- The inverse unit isomorphism of `terminalRestriction diagram` is that of `diagram`. -/
lemma terminalRestriction_mapId_inv_app (stage : Index)
    (object : (terminalRestriction diagram).obj ⟨stage⟩) :
    ((terminalRestriction diagram).mapId ⟨stage⟩).inv.toNatTrans.app object =
      (diagram.mapId ⟨WithTerminal.of stage⟩).inv.toNatTrans.app object :=
  (congrArg (_ ≫ ·) (diagram.map₂_eqToHom_app rfl object)).trans (Category.comp_id _)

/-- The cocone over `terminalRestriction diagram` with apex the value of `diagram` at the terminal
object, whose legs are the transition functors to the terminal object. -/
def terminalConeData : ConeData (terminalRestriction diagram)
    (diagram.obj ⟨WithTerminal.star⟩) where
  leg stage := (diagram.map (WithTerminal.homFrom stage).toLoc).toFunctor
  comparison {source target} arrow :=
    (Cat.Hom.toNatIso (diagram.mapComp
      ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow).toLoc
      (WithTerminal.homFrom target).toLoc)).symm
  comp {source middle target} first second object := by
    rw [terminalRestriction_mapComp_hom_app]
    exact (diagram.map_mapComp_hom_app_mapComp_inv_app _ _ _ object).trans (Category.comp_id _)

/-- The comparison isomorphism of `terminalConeData diagram` along an identity is the leg of the
unit isomorphism of `terminalRestriction diagram`. -/
lemma terminalConeData_unit (stage : Index)
    (object : (terminalRestriction diagram).obj ⟨stage⟩) :
    ((terminalConeData diagram).comparison (𝟙 stage)).hom.app object =
      ((terminalConeData diagram).leg stage).map
        (((terminalRestriction diagram).mapId ⟨stage⟩).hom.toNatTrans.app object) := by
  rw [terminalRestriction_mapId_hom_app]
  exact (diagram.mapComp_id_inv_app _ object).trans (Category.comp_id _)

end

section

universe w vSource uSource vTarget uTarget

variable {Source : Type uSource} [Category.{vSource} Source]
variable {Target : Type uTarget} [Category.{vTarget} Target]

/-- The unit of `equivalence.trans AsSmall.equiv.symm` is the unit of `equivalence`. -/
lemma transAsSmall_unit (equivalence : Source ≌ AsSmall.{w} Target) (object : Source) :
    (equivalence.trans AsSmall.equiv.symm).unitIso.hom.app object =
      equivalence.unitIso.hom.app object := by
  calc
    _ = equivalence.unitIso.hom.app object ≫
        equivalence.inverse.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ := rfl
    _ = _ := by simp

/-- The counit of `equivalence.trans AsSmall.equiv.symm` is the image under `AsSmall.down` of the
counit of `equivalence`. -/
lemma transAsSmall_counit (equivalence : Source ≌ AsSmall.{w} Target) (object : Target) :
    (equivalence.trans AsSmall.equiv.symm).counitIso.hom.app object =
      AsSmall.down.map (equivalence.counitIso.hom.app (AsSmall.up.obj object)) := by
  refine Eq.trans (b := 𝟙 _ ≫ AsSmall.down.map (𝟙 _ ≫
    equivalence.counitIso.hom.app (AsSmall.up.obj object) ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
  simp only [Category.comp_id, Category.id_comp]

end

section

universe w uIndex vIndex uObject

variable {Index : Type uIndex} [Category.{vIndex} Index]
variable (diagram : LocallyDiscrete Index ⥤ᵖ Cat.{uObject, uObject})

/-- On underlying objects, the inverse unit isomorphism of `diagram.comp smallCatPseudofunctor` is
that of `diagram`. -/
lemma small_mapId_inv_app (stage : Index) (object : diagram.obj ⟨stage⟩) :
    ULift.down (((diagram.comp smallCatPseudofunctor.{w, uObject, uObject}).mapId
      ⟨stage⟩).inv.toNatTrans.app (ULift.up object)) =
      (diagram.mapId ⟨stage⟩).inv.toNatTrans.app object :=
  (congrArg (· ≫ _) (congrArg ULift.down (Cat.eqToHom_app _ _ rfl _))).trans (Category.id_comp _)

/-- On underlying objects, the inverse composition isomorphism of
`diagram.comp smallCatPseudofunctor` is that of `diagram`. -/
lemma small_mapComp_inv_app {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target) (object : diagram.obj ⟨source⟩) :
    ULift.down (((diagram.comp smallCatPseudofunctor.{w, uObject, uObject}).mapComp
      first.toLoc second.toLoc).inv.toNatTrans.app (ULift.up object)) =
      (diagram.mapComp first.toLoc second.toLoc).inv.toNatTrans.app object :=
  (congrArg (· ≫ _) (congrArg ULift.down (Cat.eqToHom_app _ _ rfl _))).trans (Category.id_comp _)

/-- On underlying objects, the composition isomorphism of `diagram.comp smallCatPseudofunctor` is
that of `diagram`. -/
lemma small_mapComp_hom_app {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target) (object : diagram.obj ⟨source⟩) :
    ULift.down (((diagram.comp smallCatPseudofunctor.{w, uObject, uObject}).mapComp
      first.toLoc second.toLoc).hom.toNatTrans.app (ULift.up object)) =
      (diagram.mapComp first.toLoc second.toLoc).hom.toNatTrans.app object :=
  (congrArg (_ ≫ ·) (congrArg ULift.down (Cat.eqToHom_app _ _ rfl _))).trans (Category.comp_id _)

end

section

universe uIndex vIndex uObject

variable {Index : Type uIndex} [Category.{vIndex} Index]
variable (original : LocallyDiscrete (WithTerminal Index) ⥤ᵖ Cat.{uObject, uObject})

/-- The restriction to `Index` of the composite of `original` with `smallCatPseudofunctor`. -/
abbrev smallTerminalDiagram :=
  terminalRestriction (original.comp smallCatPseudofunctor.{max uIndex vIndex, uObject, uObject})

/-- `ULift.down` of a composite in a stage of `smallTerminalDiagram original` is the composite of
the `ULift.down`s. -/
lemma smallTerminal_down_comp (stage : Index)
    {source middle target : (smallTerminalDiagram original).obj ⟨stage⟩}
    (first : source ⟶ middle) (second : middle ⟶ target) :
    ULift.down (first ≫ second) = ULift.down first ≫ ULift.down second := rfl

/-- On underlying morphisms, the transition functors of `smallTerminalDiagram original` are those
of `original`. -/
lemma smallTerminal_down_map {source target : Index} (arrow : source ⟶ target)
    {first second : (smallTerminalDiagram original).obj ⟨source⟩} (morphism : first ⟶ second) :
    ULift.down (((smallTerminalDiagram original).map arrow.toLoc).toFunctor.map morphism) =
      (original.map ((WithTerminal.incl : Index ⥤ WithTerminal Index).map
        arrow).toLoc).toFunctor.map
        (ULift.down morphism) := rfl

/-- On underlying objects, the inverse unit isomorphism of `smallTerminalDiagram original` is that
of `original`. -/
lemma smallTerminal_mapId_inv_app (stage : Index)
    (object : original.obj ⟨WithTerminal.of stage⟩) :
    ULift.down (((smallTerminalDiagram original).mapId ⟨stage⟩).inv.toNatTrans.app (ULift.up
      object)) =
      (original.mapId ⟨WithTerminal.of stage⟩).inv.toNatTrans.app object :=
  (congrArg ULift.down (terminalRestriction_mapId_inv_app _ stage _)).trans
    (small_mapId_inv_app.{max uIndex vIndex} original (WithTerminal.of stage) object)

/-- On underlying objects, the inverse composition isomorphism of `smallTerminalDiagram original`
is that of `original`. -/
lemma smallTerminal_mapComp_inv_app {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (object : original.obj ⟨WithTerminal.of source⟩) :
    ULift.down (((smallTerminalDiagram original).mapComp first.toLoc
      second.toLoc).inv.toNatTrans.app
      (ULift.up object)) =
      (original.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map first).toLoc
        ((WithTerminal.incl : Index ⥤ WithTerminal Index).map second).toLoc).inv.toNatTrans.app
          object :=
  (congrArg ULift.down (terminalRestriction_mapComp_inv_app _ first second _)).trans
    (small_mapComp_inv_app.{max uIndex vIndex} original _ _ object)

/-- The equivalence between the stage of `strictDiagram (smallTerminalDiagram original)` at
`stage` and the value of `original` at `stage`. -/
def smallTerminalStageEquivalence (stage : Index) :
    (strictDiagram (smallTerminalDiagram original)).obj stage ≌
      original.obj ⟨WithTerminal.of stage⟩ :=
  (canonicalStageEquivalence (smallTerminalDiagram original) stage).trans
    AsSmall.equiv.{uObject, uObject, max uIndex vIndex}.symm

/-- Under the equivalences `smallTerminalStageEquivalence`, the transition functor of
`strictDiagram (smallTerminalDiagram original)` along `arrow` is isomorphic to that of
`original`. -/
def smallTerminalTransitionIso {source target : Index} (arrow : source ⟶ target) :
    (smallTerminalStageEquivalence original source).inverse ⋙
        ((strictDiagram (smallTerminalDiagram original)).map arrow).toFunctor ⋙
        (smallTerminalStageEquivalence original target).functor ≅
      (original.map ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow).toLoc).toFunctor :=
  Functor.isoWhiskerLeft (AsSmall.up.{uObject, uObject, max uIndex vIndex})
    (Functor.isoWhiskerRight (canonicalTransitionIso (smallTerminalDiagram original) arrow)
      AsSmall.down.{uObject, uObject, max uIndex vIndex})

/-- The unit coherence of `smallTerminalTransitionIso`: at the identity of `stage` it is the
composite of the identity transport, the counit of `smallTerminalStageEquivalence` and the
inverse unit isomorphism of `original`. -/
lemma smallTerminalTransition_id (stage : Index)
    (object : original.obj ⟨WithTerminal.of stage⟩) :
    let G := strictDiagram (smallTerminalDiagram original)
    let eG := smallTerminalStageEquivalence original
    let identityIso : (G.map (𝟙 stage)).toFunctor ≅ 𝟭 (G.obj stage) :=
      eqToIso (congrArg Cat.Hom.toFunctor (G.map_id stage))
    (eG stage).functor.map (identityIso.hom.app ((eG stage).inverse.obj object)) ≫
      (eG stage).counitIso.hom.app object ≫
      (original.mapId ⟨WithTerminal.of stage⟩).inv.toNatTrans.app object =
        (smallTerminalTransitionIso original (𝟙 stage)).hom.app object := by
  dsimp only
  have counit : (smallTerminalStageEquivalence original stage).counitIso.hom.app object =
      AsSmall.down.{uObject, uObject, max uIndex vIndex}.map
        ((canonicalStageEquivalence (smallTerminalDiagram original) stage).counitIso.hom.app
          (ULift.up object)) :=
    transAsSmall_counit
      (show Stage (smallTerminalDiagram original) stage ≌
          AsSmall.{max uIndex vIndex} (original.obj ⟨WithTerminal.of stage⟩) from
        canonicalStageEquivalence (smallTerminalDiagram original) stage) object
  rw [counit]
  have coherence := canonicalTransition_id (smallTerminalDiagram original) stage (ULift.up object)
  have projected := congrArg ULift.down coherence
  simp only [smallTerminal_down_comp, smallTerminal_mapId_inv_app] at projected
  exact projected

/-- The unit of `smallTerminalStageEquivalence` is that of `canonicalStageEquivalence`. -/
private lemma smallTerminalStageEquivalence_unit_app (stage : Index)
    (object : Stage (smallTerminalDiagram original) stage) :
    (smallTerminalStageEquivalence original stage).unitIso.hom.app object =
      (canonicalStageEquivalence (smallTerminalDiagram original) stage).unitIso.hom.app object :=
  transAsSmall_unit
    (show Stage (smallTerminalDiagram original) stage ≌
        AsSmall.{max uIndex vIndex} (original.obj ⟨WithTerminal.of stage⟩) from
      canonicalStageEquivalence (smallTerminalDiagram original) stage) object

/-- The composition coherence of `smallTerminalTransitionIso`: along `first ≫ second` it is the
composite of the composition transport, the unit of `smallTerminalStageEquivalence`, the
isomorphisms along `second` and `first`, and the inverse composition isomorphism of
`original`. -/
lemma smallTerminalTransition_comp {source middle target : Index}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (object : original.obj ⟨WithTerminal.of source⟩) :
    let G := strictDiagram (smallTerminalDiagram original)
    let eG := smallTerminalStageEquivalence original
    let compositionIso : (G.map (first ≫ second)).toFunctor ≅
        (G.map first).toFunctor ⋙ (G.map second).toFunctor :=
      eqToIso (congrArg Cat.Hom.toFunctor (G.map_comp first second))
    let representative := (eG source).inverse.obj object
    let intermediate := (eG middle).functor.obj ((G.map first).toFunctor.obj representative)
    (eG target).functor.map (compositionIso.hom.app representative) ≫
      (eG target).functor.map ((G.map second).toFunctor.map
        ((eG middle).unitIso.hom.app ((G.map first).toFunctor.obj representative))) ≫
      (smallTerminalTransitionIso original second).hom.app intermediate ≫
      (original.map ((WithTerminal.incl : Index ⥤ WithTerminal Index).map
        second).toLoc).toFunctor.map
        ((smallTerminalTransitionIso original first).hom.app object) ≫
      (original.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map first).toLoc
        ((WithTerminal.incl : Index ⥤ WithTerminal Index).map second).toLoc).inv.toNatTrans.app
          object =
      (smallTerminalTransitionIso original (first ≫ second)).hom.app object := by
  intro G eG compositionIso representative intermediate
  rw [smallTerminalStageEquivalence_unit_app original middle ((G.map first).toFunctor.obj
    representative)]
  have coherence :=
    canonicalTransition_comp (smallTerminalDiagram original) first second (ULift.up object)
  have projected := congrArg ULift.down coherence
  simp only [smallTerminal_down_comp, smallTerminal_mapComp_inv_app,
    smallTerminal_down_map] at projected
  exact projected

/-- The cocone `terminalConeData` of the composite of `original` with `smallCatPseudofunctor`. -/
abbrev smallTerminalCone :=
  terminalConeData (original.comp smallCatPseudofunctor.{max uIndex vIndex, uObject, uObject})

/-- The cocone `strictCocone` over `strictDiagram (smallTerminalDiagram original)` determined by
`smallTerminalCone original`. -/
abbrev smallTerminalCocone :=
  strictCocone (smallTerminalDiagram original) (smallTerminalCone original)

/-- The functor from the apex of `smallTerminalCocone original` to the value of `original` at the
terminal object. -/
abbrev smallTerminalEvaluation :=
  limitEvaluation (smallTerminalDiagram original) (smallTerminalCone original) ⋙
    AsSmall.down.{uObject, uObject, max uIndex vIndex}

/-- Under `smallTerminalStageEquivalence`, the leg of `smallTerminalCocone original` at `stage`
followed by `smallTerminalEvaluation` is isomorphic to the transition functor of `original` to
the terminal object. -/
def smallTerminalLegIso (stage : Index) :
    (smallTerminalStageEquivalence original stage).inverse ⋙
        ((smallTerminalCocone original).ι.app stage).toFunctor ⋙ smallTerminalEvaluation original ≅
      (original.map (WithTerminal.homFrom stage).toLoc).toFunctor :=
  Functor.isoWhiskerLeft (AsSmall.up.{uObject, uObject, max uIndex vIndex})
    (Functor.isoWhiskerRight
      (canonicalLegIso (smallTerminalDiagram original) (smallTerminalCone original) stage)
      AsSmall.down.{uObject, uObject, max uIndex vIndex})

/-- On underlying objects, the comparison isomorphism of `smallTerminalCone original` is the
inverse composition isomorphism of `original`. -/
lemma smallTerminalComparison_hom {source target : Index} (arrow : source ⟶ target)
    (object : original.obj ⟨WithTerminal.of source⟩) :
    ULift.down (((smallTerminalCone original).comparison arrow).hom.app (ULift.up object)) =
      (original.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow).toLoc
        (WithTerminal.homFrom target).toLoc).inv.toNatTrans.app object :=
  small_mapComp_inv_app.{max uIndex vIndex, uIndex, vIndex, uObject} original
    ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow) (WithTerminal.homFrom target)
      object

/-- On underlying objects, the inverse comparison isomorphism of `smallTerminalCone original` is
the composition isomorphism of `original`. -/
lemma smallTerminalComparison_inv {source target : Index} (arrow : source ⟶ target)
    (object : original.obj ⟨WithTerminal.of source⟩) :
    ULift.down (((smallTerminalCone original).comparison arrow).inv.app (ULift.up object)) =
      (original.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow).toLoc
        (WithTerminal.homFrom target).toLoc).hom.toNatTrans.app object :=
  small_mapComp_hom_app.{max uIndex vIndex, uIndex, vIndex, uObject} original
    ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow) (WithTerminal.homFrom target)
      object

/-- The isomorphisms `smallTerminalLegIso` are compatible with the cocone condition of
`smallTerminalCocone original`, with `smallTerminalTransitionIso` and with the composition
isomorphisms of `original`. -/
lemma smallTerminalLeg_compatibility {source target : Index} (arrow : source ⟶ target)
    (object : original.obj ⟨WithTerminal.of source⟩) :
    let G := strictDiagram (smallTerminalDiagram original)
    let eG := smallTerminalStageEquivalence original
    let cocone := smallTerminalCocone original
    let mapCoconeIso : (G.map arrow).toFunctor ⋙ (cocone.ι.app target).toFunctor ≅
        (cocone.ι.app source).toFunctor :=
      eqToIso (congrArg Cat.Hom.toFunctor (cocone.w arrow))
    let representative := (eG source).inverse.obj object
    let intermediate := (eG target).functor.obj ((G.map arrow).toFunctor.obj representative)
    (smallTerminalEvaluation original).map (mapCoconeIso.hom.app representative) ≫
        (smallTerminalLegIso original source).hom.app object =
      ((cocone.ι.app target).toFunctor ⋙ smallTerminalEvaluation original).map
          ((eG target).unitIso.hom.app ((G.map arrow).toFunctor.obj representative)) ≫
        (smallTerminalLegIso original target).hom.app intermediate ≫
        (original.map (WithTerminal.homFrom target).toLoc).toFunctor.map
          ((smallTerminalTransitionIso original arrow).hom.app object) ≫
        (original.mapComp ((WithTerminal.incl : Index ⥤ WithTerminal Index).map arrow).toLoc
          (WithTerminal.homFrom target).toLoc).inv.toNatTrans.app object := by
  intro G eG cocone mapCoconeIso representative intermediate
  rw [smallTerminalStageEquivalence_unit_app original target ((G.map arrow).toFunctor.obj
    representative)]
  have coherence :=
    canonicalLeg_compatibility (smallTerminalDiagram original) (smallTerminalCone original)
    (terminalConeData_unit (original.comp
      smallCatPseudofunctor.{max uIndex vIndex, uObject, uObject}))
    arrow (ULift.up object)
  have projected := congrArg ULift.down coherence
  exact projected.trans (congrArg (_ ≫ _ ≫ _ ≫ ·)
    (smallTerminalComparison_hom original arrow object))

end

end CategoryTheory.Pseudofunctor.Strictification
