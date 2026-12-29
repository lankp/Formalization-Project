/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidRestriction/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Composition

/-!
# Restriction of a groupoid in algebraic spaces: the restriction (Stacks 044B)

Part of the restriction of a groupoid in algebraic spaces along a morphism `g : U' ⟶ G.objects`.
This file contains the specification `Restriction` of the restriction, its construction
`restrict`, and **Stacks 044B**, `restrict_isRestriction`: the restriction is a groupoid in
algebraic spaces over `B` with objects `U'` and arrows the fibre product
`U' ×_{g, U, t} R ×_{s, U, g} U'`, and on `T`-points, and on `T`-points over any point of `B(T)`,
its canonical morphism to `G` is the restriction of the groupoid of points of `G` along
`U'(T) ⟶ U(T)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

namespace GroupoidInAlgebraicSpaces

/-- Specification of the canonical restriction of a groupoid in algebraic spaces. -/
public structure Restriction
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) where
  /-- The restricted groupoid, with object space `U'`. -/
  groupoid : GroupoidInAlgebraicSpaces C S hS B
  objects_eq : groupoid.objects = U'
  arrows_eq : groupoid.arrows = restrictionArrows G g
  objectsToBase_eq : groupoid.objectsToBase =
    eqToHom objects_eq ≫ g ≫ G.objectsToBase
  arrowsToBase_eq : groupoid.arrowsToBase =
    eqToHom arrows_eq ≫ restrictionArrowsToArrows G g ≫ G.arrowsToBase
  source_eq : groupoid.source =
    eqToHom arrows_eq ≫ restrictionSource G g ≫ eqToHom objects_eq.symm
  target_eq : groupoid.target =
    eqToHom arrows_eq ≫ restrictionTarget G g ≫ eqToHom objects_eq.symm
  /-- The morphism from the restricted groupoid to `G`. -/
  hom : GroupoidInAlgebraicSpaces.Hom groupoid G
  mapObjects_eq : hom.toGroupoidHom.mapObjects = (eqToHom objects_eq ≫ g).hom
  mapArrows_eq : hom.toGroupoidHom.mapArrows =
    (eqToHom arrows_eq ≫ restrictionArrowsToArrows G g).hom
  /-- On sections over every `T`, the functor induced by `hom` is fully faithful. -/
  evaluation_fullyFaithful :
    ∀ T : (BigFppfOver C S hS)ᵒᵖ,
      Nonempty (hom.toGroupoidHom.evaluation T).FullyFaithful

/-- Restriction along an arbitrary map to the object space, with its canonical
composition law and functor to the original groupoid. -/
@[stacks 044C "the restriction of the groupoid to U'",
  stacks 04RN "the fibre-product diagram defining R' with its source and target maps"]
public noncomputable def restrict
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    Restriction G g := by
  classical
  let P := restrictionArrows G g
  let src := restrictionSource G g
  let tgt := restrictionTarget G g
  let arr := restrictionArrowsToArrows G g
  let H : GroupoidInAlgebraicSpaces C S hS B := {
    objects := U'
    arrows := P
    objectsToBase := g ≫ G.objectsToBase
    arrowsToBase := arr ≫ G.arrowsToBase
    source := src
    target := tgt
    source_over := by
      calc
        src ≫ (g ≫ G.objectsToBase) = (src ≫ g) ≫ G.objectsToBase := by
          simp [Category.assoc]
        _ = (arr ≫ G.source) ≫ G.objectsToBase := by
          rw [restriction_condition]
        _ = arr ≫ G.arrowsToBase := by
          calc
            (arr ≫ G.source) ≫ G.objectsToBase =
                arr ≫ (G.source ≫ G.objectsToBase) := Category.assoc _ _ _
            _ = arr ≫ G.arrowsToBase := congrArg (arr ≫ ·) G.source_over
    target_over := by
      calc
        tgt ≫ (g ≫ G.objectsToBase) = (tgt ≫ g) ≫ G.objectsToBase := by
          simp [Category.assoc]
        _ = (arr ≫ G.target) ≫ G.objectsToBase := by
          rw [(restriction_condition' G g).symm]
        _ = arr ≫ G.arrowsToBase := by
          calc
            (arr ≫ G.target) ≫ G.objectsToBase =
                arr ≫ (G.target ≫ G.objectsToBase) := Category.assoc _ _ _
            _ = arr ≫ G.arrowsToBase := congrArg (arr ≫ ·) G.target_over
    comp := restrictionComp G g
    comp_over := by
      change ((restrictionCompositionData G g).hom ≫
        restrictionArrowsToArrows G g) ≫ G.arrowsToBase = _
      rw [((restrictionCompositionData G g).hom_comp)]
      apply ObjectProperty.hom_ext
      ext T z
      let a := arr.hom.app T ((pullback.fst src.hom tgt.hom).app T z)
      let b := arr.hom.app T ((pullback.snd src.hom tgt.hom).app T z)
      have hab : G.source.hom.app T a = G.target.hom.app T b := by
        calc
          G.source.hom.app T a = g.hom.app T (src.hom.app T
              ((pullback.fst src.hom tgt.hom).app T z)) := by
            exact congrArg (fun f => f.hom.app T ((pullback.fst src.hom tgt.hom).app T z))
              (restriction_condition G g).symm
          _ = g.hom.app T (tgt.hom.app T
              ((pullback.snd src.hom tgt.hom).app T z)) := by
            exact congrArg (g.hom.app T)
              (pullback_condition_app src.hom tgt.hom T z)
          _ = G.target.hom.app T b := by
            exact (congrArg (fun f => f.hom.app T ((pullback.snd src.hom tgt.hom).app T z))
              (restriction_condition' G g)).symm
      let p : (Deformation.composableArrows G.objects.obj G.arrows.obj
          G.source.hom G.target.hom).obj T := ⟨(a, b), hab⟩
      let cp := composableToPullback G.source.hom G.target.hom
      let firstMap : Deformation.composableArrows G.objects.obj G.arrows.obj
        G.source.hom G.target.hom ⟶ G.arrows.obj := {
        app := fun _ => ↾ fun p => p.1.1
        naturality := by intro X Y f; ext q; rfl }
      have hcomp := congrArg
        (fun f => f.hom.app T (cp.app T p))
        G.comp_over
      have hlift : cp ≫ pullback.fst G.source.hom G.target.hom = firstMap := by
        dsimp [cp, composableToPullback]
        simp [firstMap]
      have hcp : (cp ≫ pullback.fst G.source.hom G.target.hom).app T p = p.val.1 := by
        have heq := congrArg (fun k => (ConcreteCategory.hom (k.app T)) p) hlift
        simpa [firstMap] using heq
      have hfst : (pullback.fst G.source.hom G.target.hom).app T
          (cp.app T p) = a := by
        calc
          _ = (cp ≫ pullback.fst G.source.hom G.target.hom).app T p := by
            simp [NatTrans.comp_app]
          _ = p.val.1 := hcp
          _ = a := rfl
      have hbase : G.arrowsToBase.hom.app T (G.comp.hom.app T (cp.app T p)) =
          G.arrowsToBase.hom.app T a := by
        calc
          _ = (G.comp ≫ G.arrowsToBase).hom.app T (cp.app T p) := by
            rfl
          _ = (fiberProductFst G.source G.target ≫
              G.arrowsToBase).hom.app T (cp.app T p) := hcomp
          _ = G.arrowsToBase.hom.app T
              ((pullback.fst G.source.hom G.target.hom).app T (cp.app T p)) := by
            rfl
          _ = G.arrowsToBase.hom.app T a :=
            congrArg (G.arrowsToBase.hom.app T) hfst
      have hcompApp := congrArg (fun k => k p)
        (NatTrans.comp_app cp G.comp.hom T)
      calc
        _ = G.arrowsToBase.hom.app T (G.comp.hom.app T (cp.app T p)) :=
          congrArg (G.arrowsToBase.hom.app T) hcompApp
        _ = _ := hbase
    pointwiseGroupoid := fun T => by
      let : Groupoid (G.objects.obj.obj T) := G.toGroupoidInFunctors.evaluationGroupoid T
      let F : U'.obj.obj T → G.objects.obj.obj T := g.hom.app T
      let : Groupoid (U'.obj.obj T) := InducedCategory.groupoid _ F
      refine ⟨{
        groupoid := inferInstance
        arrowEquiv := fun x y =>
          (InducedCategory.homEquiv (F := F)).trans
            (restrictionHomEquiv G g T x y)
        comp_eq := by
          intro x y z f h
          simp only [InducedCategory.homEquiv, Equiv.trans_apply]
          apply (restrictionArrowDataEquiv G g T).injective
          let e := restrictionArrowDataEquiv G g T
          let q := G.toGroupoidInFunctors.evaluationArrowEquiv T (F x) (F z)
          let f₀ := (InducedCategory.homEquiv (F := F) (X := x) (Y := y)) f
          let h₀ := (InducedCategory.homEquiv (F := F) (X := y) (Y := z)) h
          let qR := G.toGroupoidInFunctors.evaluationArrowEquiv T (F y) (F z)
          let qL := G.toGroupoidInFunctors.evaluationArrowEquiv T (F x) (F y)
          let d₀ : RestrictionArrowData G g T :=
            ⟨x, (q (f₀ ≫ h₀)).1, z, (q (f₀ ≫ h₀)).2.2.symm,
              (q (f₀ ≫ h₀)).2.1⟩
          let dR : RestrictionArrowData G g T :=
            ⟨y, (qR h₀).1, z, (qR h₀).2.2.symm, (qR h₀).2.1⟩
          let dL : RestrictionArrowData G g T :=
            ⟨x, (qL f₀).1, y, (qL f₀).2.2.symm, (qL f₀).2.1⟩
          let rh := restrictionHomEquiv G g T y z h₀
          let rf := restrictionHomEquiv G g T x y f₀
          have rhData : e rh.1 = dR := by
            exact e.apply_symm_apply dR
          have rfData : e rf.1 = dL := by
            exact e.apply_symm_apply dL
          have hmid : src.hom.app T rh.1 = tgt.hom.app T rf.1 :=
            rh.2.1.trans rf.2.2.symm
          let pH : (Deformation.composableArrows U'.obj P.obj src.hom tgt.hom).obj T :=
            ⟨(rh.1, rf.1), hmid⟩
          let cp := composableToPullback src.hom tgt.hom
          let zH : (AlgebraicSpaces.fiberProduct C S hS src tgt).obj.obj T := cp.app T pH
          let firstMap : Deformation.composableArrows U'.obj P.obj src.hom tgt.hom ⟶
              P.obj := {
            app := fun _ => ↾ fun p => p.1.1
            naturality := by intro X Y f; ext q; rfl }
          let secondMap : Deformation.composableArrows U'.obj P.obj src.hom tgt.hom ⟶
              P.obj := {
            app := fun _ => ↾ fun p => p.1.2
            naturality := by intro X Y f; ext q; rfl }
          have hcpFst : cp ≫ pullback.fst src.hom tgt.hom = firstMap := by
            dsimp [cp, composableToPullback]
            simp [firstMap]
          have hcpSnd : cp ≫ pullback.snd src.hom tgt.hom = secondMap := by
            dsimp [cp, composableToPullback]
            simp [secondMap]
          have hfst : (pullback.fst src.hom tgt.hom).app T (cp.app T pH) = rh.1 := by
            have hh := congrArg (fun k => (ConcreteCategory.hom (k.app T)) pH) hcpFst
            simpa [firstMap, pH] using hh
          have hsnd : (pullback.snd src.hom tgt.hom).app T (cp.app T pH) = rf.1 := by
            have hh := congrArg (fun k => (ConcreteCategory.hom (k.app T)) pH) hcpSnd
            simpa [secondMap, pH] using hh
          have hfst' : (fiberProductFst src tgt).hom.app T zH = rh.1 := by
            change (pullback.fst src.hom tgt.hom).app T zH = rh.1
            simpa [zH] using hfst
          have hsnd' : (fiberProductSnd src tgt).hom.app T zH = rf.1 := by
            change (pullback.snd src.hom tgt.hom).app T zH = rf.1
            simpa [zH] using hsnd
          have hrh : arr.hom.app T rh.1 =
              (qR h₀).1 := by
            calc
              _ = (e rh.1).arrow := (restrictionArrowDataEquiv_arrow G g T rh.1).symm
              _ = dR.arrow := congrArg RestrictionArrowData.arrow rhData
              _ = _ := rfl
          have hrf : arr.hom.app T rf.1 =
              (qL f₀).1 := by
            calc
              _ = (e rf.1).arrow := (restrictionArrowDataEquiv_arrow G g T rf.1).symm
              _ = dL.arrow := congrArg RestrictionArrowData.arrow rfData
              _ = _ := rfl
          have hleft : e ((restrictionHomEquiv G g T x z (f₀ ≫ h₀)).1) = d₀ := by
            exact e.apply_symm_apply d₀
          change e ((restrictionHomEquiv G g T x z (f₀ ≫ h₀)).1) =
            e ((restrictionCompForGroupoid G g).hom.app T zH)
          rw [hleft]
          apply RestrictionArrowData.ext
          · rw [restrictionArrowDataEquiv_source]
            change x = src.hom.app T
              ((restrictionCompositionData G g).hom.hom.app T zH)
            rw [restrictionCompositionData_hom_source_app, hsnd']
            exact rf.2.1.symm
          · rw [restrictionArrowDataEquiv_arrow]
            change (q (f₀ ≫ h₀)).1 = arr.hom.app T
              ((restrictionCompositionData G g).hom.hom.app T zH)
            rw [restrictionCompositionData_hom_arrow_app]
            let aa := arr.hom.app T
              ((fiberProductFst src tgt).hom.app T zH)
            let bb := arr.hom.app T
              ((fiberProductSnd src tgt).hom.app T zH)
            have haa : aa = (qR h₀).1 := by
              exact (congrArg (arr.hom.app T) hfst').trans (by simpa using hrh)
            have hbb : bb = (qL f₀).1 := by
              exact (congrArg (arr.hom.app T) hsnd').trans (by simpa using hrf)
            have hAA : G.source.hom.app T aa = G.target.hom.app T bb := by
              calc
                G.source.hom.app T aa = g.hom.app T (src.hom.app T
                    ((fiberProductFst src tgt).hom.app T zH)) := by
                  exact congrArg (fun f => f.hom.app T
                    ((fiberProductFst src tgt).hom.app T zH))
                    (restriction_condition G g).symm
                _ = g.hom.app T (tgt.hom.app T
                    ((fiberProductSnd src tgt).hom.app T zH)) := by
                  exact congrArg (g.hom.app T)
                    (pullback_condition_app src.hom tgt.hom T zH)
                _ = G.target.hom.app T bb := by
                  exact (congrArg (fun f => f.hom.app T
                    ((fiberProductSnd src tgt).hom.app T zH))
                    (restriction_condition' G g)).symm
            have hQ : G.source.hom.app T (qR h₀).1 =
                G.target.hom.app T (qL f₀).1 :=
              (qR h₀).2.1.trans (qL f₀).2.2.symm
            have hpair :
                (⟨(aa, bb), hAA⟩ :
                  (Deformation.composableArrows G.objects.obj G.arrows.obj
                    G.source.hom G.target.hom).obj T) =
                ⟨((qR h₀).1, (qL f₀).1), hQ⟩ := by
              apply Subtype.ext
              exact Prod.ext haa hbb
            have hlast : G.toGroupoidInFunctors.comp.app T ⟨(aa, bb), hAA⟩ =
                (restrictionCompositionData G g).underlying.hom.app T zH := by
              simpa only [aa, bb,
                GroupoidInAlgebraicSpaces.toGroupoidInFunctors] using
                (restrictionCompositionData_underlying_comp_app G g T zH).symm
            exact (G.toGroupoidInFunctors.evaluationArrowEquiv_comp T f₀ h₀).trans
              ((congrArg (fun p => G.toGroupoidInFunctors.comp.app T p) hpair.symm).trans
                hlast)
          · rw [restrictionArrowDataEquiv_target]
            change z = tgt.hom.app T
              ((restrictionCompositionData G g).hom.hom.app T zH)
            rw [restrictionCompositionData_hom_target_app, hfst']
            exact rh.2.2.symm
      }⟩ }
  have compMap : ∀ (T : (BigFppfOver C S hS)ᵒᵖ)
      (a b : P.obj.obj T) (h : src.hom.app T a = tgt.hom.app T b)
      (hG : G.source.hom.app T (arr.hom.app T a) =
        G.target.hom.app T (arr.hom.app T b)),
      G.toGroupoidInFunctors.compose T (arr.hom.app T a) (arr.hom.app T b) hG =
        arr.hom.app T (H.toGroupoidInFunctors.compose T a b h) := by
    intro T a b h hG
    let cp := composableToPullback src.hom tgt.hom
    let p : (Deformation.composableArrows U'.obj P.obj src.hom tgt.hom).obj T :=
      ⟨(a, b), h⟩
    let z : (AlgebraicSpaces.fiberProduct C S hS src tgt).obj.obj T := cp.app T p
    let firstMap : Deformation.composableArrows U'.obj P.obj src.hom tgt.hom ⟶ P.obj := {
      app := fun _ => ↾ fun p => p.1.1
      naturality := by intro X Y f; ext q; rfl }
    let secondMap : Deformation.composableArrows U'.obj P.obj src.hom tgt.hom ⟶ P.obj := {
      app := fun _ => ↾ fun p => p.1.2
      naturality := by intro X Y f; ext q; rfl }
    have hcpFst : cp ≫ pullback.fst src.hom tgt.hom = firstMap := by
      dsimp [cp, composableToPullback]
      simp [firstMap]
    have hcpSnd : cp ≫ pullback.snd src.hom tgt.hom = secondMap := by
      dsimp [cp, composableToPullback]
      simp [secondMap]
    have hfst : (pullback.fst src.hom tgt.hom).app T (cp.app T p) = a := by
      have hh := congrArg (fun k => (ConcreteCategory.hom (k.app T)) p) hcpFst
      simpa [firstMap, p] using hh
    have hsnd : (pullback.snd src.hom tgt.hom).app T (cp.app T p) = b := by
      have hh := congrArg (fun k => (ConcreteCategory.hom (k.app T)) p) hcpSnd
      simpa [secondMap, p] using hh
    have hfst' : (fiberProductFst src tgt).hom.app T z = a := by
      change (pullback.fst src.hom tgt.hom).app T z = a
      simpa [z] using hfst
    have hsnd' : (fiberProductSnd src tgt).hom.app T z = b := by
      change (pullback.snd src.hom tgt.hom).app T z = b
      simpa [z] using hsnd
    let aa := arr.hom.app T ((fiberProductFst src tgt).hom.app T z)
    let bb := arr.hom.app T ((fiberProductSnd src tgt).hom.app T z)
    have haa : aa = arr.hom.app T a := by
      exact congrArg (arr.hom.app T) hfst'
    have hbb : bb = arr.hom.app T b := by
      exact congrArg (arr.hom.app T) hsnd'
    have hAA : G.source.hom.app T aa = G.target.hom.app T bb := by
      calc
        G.source.hom.app T aa = g.hom.app T
            (src.hom.app T ((fiberProductFst src tgt).hom.app T z)) := by
          exact congrArg (fun f => f.hom.app T
            ((fiberProductFst src tgt).hom.app T z)) (restriction_condition G g).symm
        _ = g.hom.app T
            (tgt.hom.app T ((fiberProductSnd src tgt).hom.app T z)) := by
          exact congrArg (g.hom.app T)
            (pullback_condition_app src.hom tgt.hom T z)
        _ = G.target.hom.app T bb := by
          exact (congrArg (fun f => f.hom.app T
            ((fiberProductSnd src tgt).hom.app T z)) (restriction_condition' G g)).symm
    have hpair :
        (⟨(aa, bb), hAA⟩ :
          (Deformation.composableArrows G.toGroupoidInFunctors.objects
            G.toGroupoidInFunctors.arrows G.toGroupoidInFunctors.source
            G.toGroupoidInFunctors.target).obj T) =
        ⟨(arr.hom.app T a, arr.hom.app T b), hG⟩ := by
      apply Subtype.ext
      exact Prod.ext haa hbb
    have hlast : G.toGroupoidInFunctors.comp.app T ⟨(aa, bb), hAA⟩ =
        (restrictionCompositionData G g).underlying.hom.app T z := by
      simpa only [aa, bb,
        GroupoidInAlgebraicSpaces.toGroupoidInFunctors] using
        (restrictionCompositionData_underlying_comp_app G g T z).symm
    have hcompData : G.toGroupoidInFunctors.comp.app T
        ⟨(arr.hom.app T a, arr.hom.app T b), hG⟩ =
        (restrictionCompositionData G g).underlying.hom.app T z := by
      exact (congrArg (fun p => G.toGroupoidInFunctors.comp.app T p)
        hpair.symm).trans hlast
    exact hcompData.trans
      ((restrictionCompositionData_hom_arrow_app G g T z).symm.trans rfl)
  have mapSource : ∀ (T : (BigFppfOver C S hS)ᵒᵖ)
      (z : P.obj.obj T),
      G.source.hom.app T (arr.hom.app T z) = g.hom.app T (src.hom.app T z) := by
    intro T z
    exact congrArg (fun f => f.hom.app T z) (restriction_condition G g).symm
  have mapTarget : ∀ (T : (BigFppfOver C S hS)ᵒᵖ)
      (z : P.obj.obj T),
      G.target.hom.app T (arr.hom.app T z) = g.hom.app T (tgt.hom.app T z) := by
    intro T z
    exact congrArg (fun f => f.hom.app T z) (restriction_condition' G g)
  let F : Deformation.GroupoidInFunctors.Hom
      H.toGroupoidInFunctors G.toGroupoidInFunctors := {
    mapObjects := g.hom
    mapArrows := arr.hom
    map_source := mapSource
    map_target := mapTarget
    map_id := by
      intro T x
      let : Groupoid (H.objects.obj.obj T) := H.toGroupoidInFunctors.evaluationGroupoid T
      let : Groupoid (G.objects.obj.obj T) := G.toGroupoidInFunctors.evaluationGroupoid T
      let ih := H.toGroupoidInFunctors.identity T x
      let im := arr.hom.app T ih
      have hsource : H.toGroupoidInFunctors.source.app T ih = x := by
        change H.toGroupoidInFunctors.source.app T
          (H.toGroupoidInFunctors.identity T x) = x
        unfold Deformation.GroupoidInFunctors.identity
        exact (H.toGroupoidInFunctors.evaluationArrowEquiv T x x (𝟙 x)).2.1
      have htarget : H.toGroupoidInFunctors.target.app T ih = x := by
        change H.toGroupoidInFunctors.target.app T
          (H.toGroupoidInFunctors.identity T x) = x
        unfold Deformation.GroupoidInFunctors.identity
        exact (H.toGroupoidInFunctors.evaluationArrowEquiv T x x (𝟙 x)).2.2
      have hxx : src.hom.app T ih = tgt.hom.app T ih := hsource.trans htarget.symm
      have himSource : G.source.hom.app T im = g.hom.app T x := by
        calc
          G.source.hom.app T im = g.hom.app T (src.hom.app T ih) := mapSource T ih
          _ = g.hom.app T x := congrArg (g.hom.app T) hsource
      have himTarget : G.target.hom.app T im = g.hom.app T x := by
        calc
          G.target.hom.app T im = g.hom.app T (tgt.hom.app T ih) := mapTarget T ih
          _ = g.hom.app T x := congrArg (g.hom.app T) htarget
      have hG : G.source.hom.app T im = G.target.hom.app T im :=
        himSource.trans himTarget.symm
      have hHcomp : H.toGroupoidInFunctors.compose T ih ih hxx = ih := by
        have hc := H.toGroupoidInFunctors.evaluationArrowEquiv_comp T (𝟙 x) (𝟙 x)
        simpa only [Category.id_comp,
          Deformation.GroupoidInFunctors.evaluationArrowEquiv_id] using hc.symm
      have hImComp :
          G.toGroupoidInFunctors.compose T im im hG = im := by
        exact (compMap T ih ih hxx hG).trans (congrArg (arr.hom.app T) hHcomp)
      let qG := G.toGroupoidInFunctors.evaluationArrowEquiv T
        (g.hom.app T x) (g.hom.app T x)
      let fcat := qG.symm ⟨im, himSource, himTarget⟩
      have hfa : (qG fcat).1 = im := by
        exact congrArg Subtype.val (qG.apply_symm_apply ⟨im, himSource, himTarget⟩)
      have hIdem : fcat ≫ fcat = fcat := by
        apply qG.injective
        apply Subtype.ext
        have hc := G.toGroupoidInFunctors.evaluationArrowEquiv_comp T fcat fcat
        have hEval :
            (qG (fcat ≫ fcat)).1 =
              G.toGroupoidInFunctors.compose T im im hG := by
          calc
            _ = G.toGroupoidInFunctors.compose T (qG fcat).1 (qG fcat).1 _ := hc
            _ = G.toGroupoidInFunctors.compose T im im hG := by
              congr 1
        exact hEval.trans (hImComp.trans hfa.symm)
      have hfcat : fcat = 𝟙 (g.hom.app T x) :=
        eq_id_of_idempotent_isIso fcat hIdem
      have himId : im = G.toGroupoidInFunctors.identity T (g.hom.app T x) := by
        have hv := congrArg (fun f => (qG f).1) hfcat
        exact hfa.symm.trans hv
      exact himId
    map_comp := by
      intro T a b h
      let hG : G.source.hom.app T (arr.hom.app T a) =
          G.target.hom.app T (arr.hom.app T b) :=
        (mapSource T a).trans ((congrArg (g.hom.app T) h).trans (mapTarget T b).symm)
      exact compMap T a b h hG }
  let hom : GroupoidInAlgebraicSpaces.Hom H G := {
    toGroupoidHom := F
    mapObjects_over := by
      rfl
    mapArrows_over := by
      rfl }
  refine {
    groupoid := H
    objects_eq := rfl
    arrows_eq := rfl
    objectsToBase_eq := ?_
    arrowsToBase_eq := ?_
    source_eq := ?_
    target_eq := ?_
    hom := hom
    mapObjects_eq := by
      change g.hom = (eqToHom rfl ≫ g).hom
      simp
    mapArrows_eq := by
      change arr.hom = (eqToHom rfl ≫ arr).hom
      simp
    evaluation_fullyFaithful := fun T => by
      let : Groupoid (H.objects.obj.obj T) := H.toGroupoidInFunctors.evaluationGroupoid T
      let : Groupoid (G.objects.obj.obj T) := G.toGroupoidInFunctors.evaluationGroupoid T
      let qH := H.toGroupoidInFunctors.evaluationArrowEquiv T
      let qG := G.toGroupoidInFunctors.evaluationArrowEquiv T
      let e := restrictionArrowDataEquiv G g T
      have hArrowObj : H.toGroupoidInFunctors.arrows.obj T = P.obj.obj T := by
        rfl
      let : Functor.Full (F.evaluation T) := ⟨by
        intro x y f
        let q := G.toGroupoidInFunctors.evaluationArrowEquiv T
          (g.hom.app T x) (g.hom.app T y)
        let d : RestrictionArrowData G g T :=
          ⟨x, (q f).1, y, (q f).2.2.symm, (q f).2.1⟩
        let zval := e.symm d
        have hzs : src.hom.app T zval = x := by
          rw [← restrictionArrowDataEquiv_source]
          rw [e.apply_symm_apply d]
        have hzt : tgt.hom.app T zval = y := by
          rw [← restrictionArrowDataEquiv_target]
          rw [e.apply_symm_apply d]
        let z : {z : P.obj.obj T // src.hom.app T z = x ∧ tgt.hom.app T z = y} :=
          ⟨zval, hzs, hzt⟩
        let f' := (qH x y).symm z
        refine ⟨f', ?_⟩
        apply q.injective
        apply Subtype.ext
        have hm := Deformation.GroupoidInFunctors.Hom.evaluation_map_arrow F T f'
        have hdata : (e zval).arrow = (q f).1 := by
          rw [e.apply_symm_apply]
        have harr : arr.hom.app T zval = (q f).1 := by
          simpa only [e, restrictionArrowDataEquiv_arrow] using hdata
        have hq : (qH x y) f' = z := (qH x y).apply_symm_apply z
        have harr' : arr.hom.app T ((qH x y) f').1 = (q f).1 := by
          exact (congrArg (fun w : {z : P.obj.obj T //
            src.hom.app T z = x ∧ tgt.hom.app T z = y} => arr.hom.app T w.1) hq).trans harr
        exact hm.trans harr'
      ⟩
      let : Functor.Faithful (F.evaluation T) := ⟨by
        intro x y f h hEq
        apply (qH x y).injective
        apply Subtype.ext
        let zf : P.obj.obj T := hArrowObj ▸ ((qH x y) f).1
        let zh : P.obj.obj T := hArrowObj ▸ ((qH x y) h).1
        apply e.injective
        apply RestrictionArrowData.ext
        · change (e zf).sourceLift = (e zh).sourceLift
          rw [restrictionArrowDataEquiv_source, restrictionArrowDataEquiv_source]
          have hsf : src.hom.app T zf = x := by
            exact ((qH x y) f).2.1
          have hsh : src.hom.app T zh = x := by
            exact ((qH x y) h).2.1
          exact hsf.trans hsh.symm
        · have hm := congrArg
            (fun k => (G.toGroupoidInFunctors.evaluationArrowEquiv T
              ((F.evaluation T).obj x) ((F.evaluation T).obj y) k).1) hEq
          have hf := Deformation.GroupoidInFunctors.Hom.evaluation_map_arrow F T f
          have hh := Deformation.GroupoidInFunctors.Hom.evaluation_map_arrow F T h
          have hzf : zf = ((qH x y) f).1 := by
            dsimp only [zf]
          have hzh : zh = ((qH x y) h).1 := by
            dsimp only [zh]
          have hm' := hm
          rw [hf, hh] at hm'
          have hArr : arr.hom.app T zf = arr.hom.app T zh := by
            calc
              arr.hom.app T zf = arr.hom.app T ((qH x y) f).1 :=
                congrArg (arr.hom.app T) hzf
              _ = arr.hom.app T ((qH x y) h).1 := by
                exact hm'
              _ = arr.hom.app T zh := congrArg (arr.hom.app T) hzh.symm
          change (e zf).arrow = (e zh).arrow
          rw [restrictionArrowDataEquiv_arrow, restrictionArrowDataEquiv_arrow]
          exact hArr
        · change (e zf).targetLift = (e zh).targetLift
          rw [restrictionArrowDataEquiv_target, restrictionArrowDataEquiv_target]
          have htf : tgt.hom.app T zf = y := by
            exact ((qH x y) f).2.2
          have hth : tgt.hom.app T zh = y := by
            exact ((qH x y) h).2.2
          exact htf.trans hth.symm
      ⟩
      exact ⟨Functor.FullyFaithful.ofFullyFaithful (F.evaluation T)⟩ }
  · simp [H]
  · simp [H, arr]
  · simp [H, src]
  · simp [H, tgt]

end GroupoidInAlgebraicSpaces

end AlgebraicGeometry

end
