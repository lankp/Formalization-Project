/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidRestriction/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Arrows

/-!
# Restriction of a groupoid in algebraic spaces: sections of arrows and composition

Part of the restriction of a groupoid in algebraic spaces along a morphism `g : U' ⟶ G.objects`: its
arrows are the arrows of `G` with lifts of source and target to `U'`. This file describes the
sections over `T` of the restricted arrow space (`RestrictionArrowData`,
`restrictionArrowDataEquiv`), identifies the arrows between two sections of `U'` with arrows of the
evaluated groupoid of `G` (`restrictionHomEquiv`), and constructs the composition law of the
restriction (`restrictionComp`, `restrictionCompForGroupoid`) together with the computation of the
source, target and underlying arrow of a composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

namespace GroupoidInAlgebraicSpaces

/-- A section over `T` of the arrow space of a restriction, unpacked: an arrow of `G` together
with a lift along `g` of each of its two endpoints. -/
public structure RestrictionArrowData
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) where
  /-- The lift along `g` of the source of `arrow`. -/
  sourceLift : U'.obj.obj T
  /-- The underlying arrow of `G`. -/
  arrow : G.arrows.obj.obj T
  /-- The lift along `g` of the target of `arrow`. -/
  targetLift : U'.obj.obj T
  target_eq : g.hom.app T targetLift = G.target.hom.app T arrow
  source_eq : G.source.hom.app T arrow = g.hom.app T sourceLift

/-- Such a datum is determined by its arrow and its two lifts; the two compatibilities it
carries are propositions. -/
public theorem RestrictionArrowData.ext
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    {G : GroupoidInAlgebraicSpaces C S hS B}
    {U' : AlgebraicSpaces C S hS} {g : U' ⟶ G.objects}
    {T : (BigFppfOver C S hS)ᵒᵖ}
    {d d' : RestrictionArrowData G g T}
    (hs : d.sourceLift = d'.sourceLift) (ha : d.arrow = d'.arrow)
    (ht : d.targetLift = d'.targetLift) : d = d' := by
  cases d with
  | mk s a t hta hsa =>
    cases d' with
    | mk s' a' t' hta' hsa' =>
      dsimp at hs ha ht
      subst s'
      subst a'
      subst t'
      rfl

/-- The arrow of `G` with a lift of each endpoint given by a section over `T` of the arrow space of
the restriction. -/
public noncomputable def restrictionArrowsToData
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (z : (restrictionArrows G g).obj.obj T) :
    RestrictionArrowData G g T :=
  let v := pullbackAppEquiv (pullback.snd g.hom G.target.hom) (pullback.fst G.source.hom g.hom) T z
  let a := pullbackAppEquiv g.hom G.target.hom T v.1.1
  let b := pullbackAppEquiv G.source.hom g.hom T v.1.2
  ⟨b.1.2, a.1.2, a.1.1, a.2, (congrArg (G.source.hom.app T)
    ((pullbackAppEquiv_snd g.hom G.target.hom T v.1.1).trans
      (v.2.trans (pullbackAppEquiv_fst G.source.hom g.hom T v.1.2).symm))).trans b.2⟩

/-- The section over `T` of the arrow space of the restriction given by an arrow of `G` with a lift
of each endpoint. -/
public noncomputable def restrictionArrowsOfData
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (d : RestrictionArrowData G g T) :
    (restrictionArrows G g).obj.obj T :=
  (pullbackAppEquiv (pullback.snd g.hom G.target.hom) (pullback.fst G.source.hom g.hom) T).symm
    ⟨((pullbackAppEquiv g.hom G.target.hom T).symm ⟨(d.targetLift, d.arrow), d.target_eq⟩,
      (pullbackAppEquiv G.source.hom g.hom T).symm ⟨(d.arrow, d.sourceLift), d.source_eq⟩), by
      rw [← pullbackAppEquiv_snd, ← pullbackAppEquiv_fst, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]⟩

/-- Sections over `T` of the arrow space of the restriction are precisely the data of an arrow
of `G` with a lift of each endpoint. -/
public noncomputable def restrictionArrowDataEquiv
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) :
    (restrictionArrows G g).obj.obj T ≃ RestrictionArrowData G g T where
  toFun := restrictionArrowsToData G g T
  invFun := restrictionArrowsOfData G g T
  left_inv z := by
    apply (pullbackAppEquiv (pullback.snd g.hom G.target.hom)
      (pullback.fst G.source.hom g.hom) T).injective
    refine (Equiv.apply_symm_apply _ _).trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact (pullbackAppEquiv g.hom G.target.hom T).symm_apply_apply _
    · refine (Equiv.symm_apply_eq _).2 (Subtype.ext (Prod.ext ?_ rfl))
      exact (pullbackAppEquiv_snd g.hom G.target.hom T _).trans
        ((pullbackAppEquiv _ _ T z).2.trans (pullbackAppEquiv_fst G.source.hom g.hom T _).symm)
  right_inv d := by
    cases d
    simp [restrictionArrowsToData, restrictionArrowsOfData]

/-- The source lift of `restrictionArrowDataEquiv` is the source map of the restriction. -/
public theorem restrictionArrowDataEquiv_source
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (z : (restrictionArrows G g).obj.obj T) :
    (restrictionArrowDataEquiv G g T z).sourceLift =
      (restrictionSource G g).hom.app T z := by
  let p := pullback.snd g.hom G.target.hom
  let q := pullback.fst G.source.hom g.hom
  let e₀ := pullbackAppEquiv p q T
  let e₂ := pullbackAppEquiv G.source.hom g.hom T
  have h₀ := pullbackAppEquiv_snd p q T z
  have h₂ := pullbackAppEquiv_snd G.source.hom g.hom T ((pullback.snd p q).app T z)
  rw [← h₀] at h₂
  unfold restrictionArrowDataEquiv
  calc
    (e₂ ((e₀ z).1.2)).1.2 =
        (pullback.snd G.source.hom g.hom).app T ((e₀ z).1.2) := h₂
    _ = (pullback.snd G.source.hom g.hom).app T ((pullback.snd p q).app T z) :=
      congrArg (fun r => (pullback.snd G.source.hom g.hom).app T r) h₀
    _ = (restrictionSource G g).hom.app T z := rfl

/-- The target lift of `restrictionArrowDataEquiv` is the target map of the restriction. -/
public theorem restrictionArrowDataEquiv_target
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (z : (restrictionArrows G g).obj.obj T) :
    (restrictionArrowDataEquiv G g T z).targetLift =
      (restrictionTarget G g).hom.app T z := by
  let p := pullback.snd g.hom G.target.hom
  let q := pullback.fst G.source.hom g.hom
  let e₀ := pullbackAppEquiv p q T
  let e₁ := pullbackAppEquiv g.hom G.target.hom T
  have h₀ := pullbackAppEquiv_fst p q T z
  have h₁ := pullbackAppEquiv_fst g.hom G.target.hom T ((pullback.fst p q).app T z)
  rw [← h₀] at h₁
  unfold restrictionArrowDataEquiv
  calc
    (e₁ ((e₀ z).1.1)).1.1 =
        (pullback.fst g.hom G.target.hom).app T ((e₀ z).1.1) := h₁
    _ = (pullback.fst g.hom G.target.hom).app T ((pullback.fst p q).app T z) :=
      congrArg (fun r => (pullback.fst g.hom G.target.hom).app T r) h₀
    _ = (restrictionTarget G g).hom.app T z := rfl

/-- The arrow of `restrictionArrowDataEquiv` is the canonical map to the original arrows. -/
public theorem restrictionArrowDataEquiv_arrow
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (z : (restrictionArrows G g).obj.obj T) :
    (restrictionArrowDataEquiv G g T z).arrow =
      (restrictionArrowsToArrows G g).hom.app T z := by
  let p := pullback.snd g.hom G.target.hom
  let q := pullback.fst G.source.hom g.hom
  let e₀ := pullbackAppEquiv p q T
  let e₁ := pullbackAppEquiv g.hom G.target.hom T
  have h₀ := pullbackAppEquiv_fst p q T z
  have h₁ := pullbackAppEquiv_snd g.hom G.target.hom T
    ((pullback.fst p q).app T z)
  unfold restrictionArrowDataEquiv
  change (e₁ ((e₀ z).1.1)).1.2 = _
  calc
    _ = (pullback.snd g.hom G.target.hom).app T
        ((pullback.fst p q).app T z) := by
      conv_lhs => rw [h₀]
      exact h₁
    _ = (restrictionArrowsToArrows G g).hom.app T z := rfl

/-- The arrows of `G` between the images of two sections of `U'` are the sections of the restricted
arrow space having those two sections as source and target. -/
public noncomputable def restrictionArrowsBetweenEquiv
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (x y : U'.obj.obj T) :
    {a : G.arrows.obj.obj T //
        G.source.hom.app T a = g.hom.app T x ∧ G.target.hom.app T a = g.hom.app T y} ≃
      {z : (restrictionArrows G g).obj.obj T //
        (restrictionSource G g).hom.app T z = x ∧
        (restrictionTarget G g).hom.app T z = y} where
  toFun a := ⟨(restrictionArrowDataEquiv G g T).symm ⟨x, a.1, y, a.2.2.symm, a.2.1⟩, by
    rw [← restrictionArrowDataEquiv_source, Equiv.apply_symm_apply], by
    rw [← restrictionArrowDataEquiv_target, Equiv.apply_symm_apply]⟩
  invFun z := ⟨(restrictionArrowDataEquiv G g T z.1).arrow,
    (restrictionArrowDataEquiv G g T z.1).source_eq.trans (congrArg (g.hom.app T)
      ((restrictionArrowDataEquiv_source G g T z.1).trans z.2.1)),
    (restrictionArrowDataEquiv G g T z.1).target_eq.symm.trans (congrArg (g.hom.app T)
      ((restrictionArrowDataEquiv_target G g T z.1).trans z.2.2))⟩
  left_inv a := Subtype.ext (congrArg RestrictionArrowData.arrow (Equiv.apply_symm_apply _ _))
  right_inv z := Subtype.ext ((Equiv.symm_apply_eq _).2 (RestrictionArrowData.ext
    ((restrictionArrowDataEquiv_source G g T z.1).trans z.2.1).symm rfl
    ((restrictionArrowDataEquiv_target G g T z.1).trans z.2.2).symm))

/-- The arrows of the evaluated groupoid of `G` between the images of two sections of `U'` are
precisely the sections of the restricted arrow space having those two sections as source and
target.  This is pointwise full faithfulness of the canonical morphism, in equivalence form. -/
public noncomputable def restrictionHomEquiv
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (x y : U'.obj.obj T) :
    @Quiver.Hom (G.objects.obj.obj T)
      (G.toGroupoidInFunctors.evaluationGroupoid T).toCategory.toQuiver
      (g.hom.app T x) (g.hom.app T y) ≃
      {z : (restrictionArrows G g).obj.obj T //
        (restrictionSource G g).hom.app T z = x ∧
        (restrictionTarget G g).hom.app T z = y} :=
  (G.toGroupoidInFunctors.evaluationArrowEquiv T (g.hom.app T x) (g.hom.app T y)).trans
    (restrictionArrowsBetweenEquiv G g T x y)

/-- The composition law of a restriction, together with the composite arrow of `G` underlying
it and the three identities pinning both down. -/
public structure RestrictionCompositionData
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) where
  /-- The composition law on the arrow space of the restriction. -/
  hom : AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g) ⟶ restrictionArrows G g
  /-- The composite arrow of `G` underlying `hom`. -/
  underlying : AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g) ⟶ G.arrows
  hom_comp : hom ≫ restrictionArrowsToArrows G g = underlying
  hom_source : hom ≫ restrictionSource G g =
    fiberProductSnd (restrictionSource G g) (restrictionTarget G g) ≫
      restrictionSource G g
  hom_target : hom ≫ restrictionTarget G g =
    fiberProductFst (restrictionSource G g) (restrictionTarget G g) ≫
      restrictionTarget G g

/-- The arrows of `G` underlying a composable pair of arrows of the restriction are composable. -/
public theorem restriction_composable
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ) (z : (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj.obj T) :
    G.source.hom.app T ((restrictionArrowsToArrows G g).hom.app T
        ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z)) =
      G.target.hom.app T ((restrictionArrowsToArrows G g).hom.app T
        ((fiberProductSnd (restrictionSource G g) (restrictionTarget G g)).hom.app T z)) :=
  (congrArg (fun f => f.hom.app T ((fiberProductFst (restrictionSource G g)
      (restrictionTarget G g)).hom.app T z)) (restriction_condition G g).symm).trans
    ((congrArg (g.hom.app T) (pullback_condition_app (restrictionSource G g).hom
      (restrictionTarget G g).hom T z)).trans
      (congrArg (fun f => f.hom.app T ((fiberProductSnd (restrictionSource G g)
        (restrictionTarget G g)).hom.app T z)) (restriction_condition' G g)).symm)

/-- The composable pair of arrows of `G` underlying a composable pair of arrows of the
restriction. -/
public noncomputable def restrictionComposablePair
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj ⟶
      Deformation.composableArrows G.objects.obj G.arrows.obj G.source.hom G.target.hom where
  app T := ↾ fun z =>
    ⟨((restrictionArrowsToArrows G g).hom.app T
        ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z),
      (restrictionArrowsToArrows G g).hom.app T
        ((fiberProductSnd (restrictionSource G g) (restrictionTarget G g)).hom.app T z)),
      restriction_composable G g T z⟩
  naturality X Y f := by
    ext z
    apply Subtype.ext
    apply Prod.ext
    · exact NatTrans.naturality_apply ((fiberProductFst (restrictionSource G g)
        (restrictionTarget G g)).hom ≫ (restrictionArrowsToArrows G g).hom) f z
    · exact NatTrans.naturality_apply ((fiberProductSnd (restrictionSource G g)
        (restrictionTarget G g)).hom ≫ (restrictionArrowsToArrows G g).hom) f z

/-- The composite in `G` of the two arrows underlying a composable pair of arrows of the
restriction. -/
public noncomputable def restrictionCompUnderlying
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g) ⟶ G.arrows :=
  ObjectProperty.homMk (restrictionComposablePair G g ≫ G.toGroupoidInFunctors.comp)

/-- The target of the composite arrow is the target of the arrow composed last. -/
public theorem restrictionCompUnderlying_target
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    restrictionCompUnderlying G g ≫ G.target =
      (fiberProductFst (restrictionSource G g) (restrictionTarget G g) ≫
        restrictionTarget G g) ≫ g := by
  rw [Category.assoc, ← restriction_condition' G g]
  apply ObjectProperty.hom_ext
  ext T z
  exact functorGroupoid_comp_target G.toGroupoidInFunctors T _ _ (restriction_composable G g T z)

/-- The source of the composite arrow is the source of the arrow composed first. -/
public theorem restrictionCompUnderlying_source
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    restrictionCompUnderlying G g ≫ G.source =
      (fiberProductSnd (restrictionSource G g) (restrictionTarget G g) ≫
        restrictionSource G g) ≫ g := by
  rw [Category.assoc, restriction_condition G g]
  apply ObjectProperty.hom_ext
  ext T z
  exact functorGroupoid_comp_source G.toGroupoidInFunctors T _ _ (restriction_composable G g T z)

/-- The composition law of a restriction exists: compose the two underlying arrows in `G` and
lift the result along the two fibre-product squares defining the restricted arrow space. -/
public noncomputable def restrictionCompositionData
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    RestrictionCompositionData G g :=
  let sqp := AlgebraicSpaces.isPullback_fiberProduct C S hS g G.target
  let sqq := AlgebraicSpaces.isPullback_fiberProduct C S hS G.source g
  let sq := AlgebraicSpaces.isPullback_fiberProduct C S hS (fiberProductSnd g G.target)
    (fiberProductFst G.source g)
  let hp := sqp.lift _ _ (restrictionCompUnderlying_target G g).symm
  let hq := sqq.lift _ _ (restrictionCompUnderlying_source G g)
  have h : hp ≫ fiberProductSnd g G.target = hq ≫ fiberProductFst G.source g :=
    (sqp.lift_snd _ _ _).trans (sqq.lift_fst _ _ _).symm
  { hom := sq.lift hp hq h
    underlying := restrictionCompUnderlying G g
    hom_comp := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fiberProductSnd g G.target) (sq.lift_fst hp hq h)).trans
        (sqp.lift_snd _ _ _))
    hom_source := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fiberProductSnd G.source g) (sq.lift_snd hp hq h)).trans
        (sqq.lift_snd _ _ _))
    hom_target := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fiberProductFst g G.target) (sq.lift_fst hp hq h)).trans
        (sqp.lift_fst _ _ _)) }

/-- The composition law of a restriction. -/
public noncomputable def restrictionComp
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g) (restrictionTarget G g) ⟶
      restrictionArrows G g := (restrictionCompositionData G g).hom

/-- Evaluating an equality of composites of morphisms of algebraic spaces at a section. -/
private theorem hom_app_app_of_comp_eq
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {X Y Z : AlgebraicSpaces C S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (T : (BigFppfOver C S hS)ᵒᵖ) (z : X.obj.obj T) :
    g.hom.app T (f.hom.app T z) = h.hom.app T z := by
  simpa [CategoryTheory.hom_comp, NatTrans.comp_app] using congrArg (fun f => f.hom.app T z) e

/-- The source of a composite section of the restricted arrow space is the source of the
section composed first. -/
public theorem restrictionCompositionData_hom_source_app
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ)
    (z : (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj.obj T) :
    (restrictionSource G g).hom.app T
        ((restrictionCompositionData G g).hom.hom.app T z) =
      (restrictionSource G g).hom.app T
        ((fiberProductSnd (restrictionSource G g) (restrictionTarget G g)).hom.app T z) := by
  exact hom_app_app_of_comp_eq (restrictionCompositionData G g).hom_source T z

/-- The target of a composite section of the restricted arrow space is the target of the
section composed last. -/
public theorem restrictionCompositionData_hom_target_app
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ)
    (z : (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj.obj T) :
    (restrictionTarget G g).hom.app T
        ((restrictionCompositionData G g).hom.hom.app T z) =
      (restrictionTarget G g).hom.app T
        ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z) := by
  exact hom_app_app_of_comp_eq (restrictionCompositionData G g).hom_target T z

/-- The arrow of `G` underlying a composite section of the restricted arrow space. -/
public theorem restrictionCompositionData_hom_arrow_app
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ)
    (z : (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj.obj T) :
    (restrictionArrowsToArrows G g).hom.app T
        ((restrictionCompositionData G g).hom.hom.app T z) =
      (restrictionCompositionData G g).underlying.hom.app T z := by
  exact hom_app_app_of_comp_eq (restrictionCompositionData G g).hom_comp T z

/-- That underlying arrow is the composite in `G` of the two underlying arrows. -/
public theorem restrictionCompositionData_underlying_comp_app
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects)
    (T : (BigFppfOver C S hS)ᵒᵖ)
    (z : (AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g)
      (restrictionTarget G g)).obj.obj T) :
    (restrictionCompositionData G g).underlying.hom.app T z =
      G.toGroupoidInFunctors.comp.app T
        ⟨((restrictionArrowsToArrows G g).hom.app T
            ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z),
          (restrictionArrowsToArrows G g).hom.app T
            ((fiberProductSnd (restrictionSource G g) (restrictionTarget G g)).hom.app T z)), by
          calc
            G.source.hom.app T ((restrictionArrowsToArrows G g).hom.app T
                ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z)) =
                g.hom.app T ((restrictionSource G g).hom.app T
                  ((fiberProductFst (restrictionSource G g)
                    (restrictionTarget G g)).hom.app T z)) := by
              exact congrArg (fun f => f.hom.app T
                ((fiberProductFst (restrictionSource G g) (restrictionTarget G g)).hom.app T z))
                (restriction_condition G g).symm
            _ = g.hom.app T ((restrictionTarget G g).hom.app T
                ((fiberProductSnd (restrictionSource G g)
                  (restrictionTarget G g)).hom.app T z)) := by
              congr 1
              exact pullback_condition_app (restrictionSource G g).hom
                (restrictionTarget G g).hom T z
            _ = G.target.hom.app T ((restrictionArrowsToArrows G g).hom.app T
                ((fiberProductSnd (restrictionSource G g)
                  (restrictionTarget G g)).hom.app T z)) := by
              exact (congrArg (fun f => f.hom.app T
                ((fiberProductSnd (restrictionSource G g) (restrictionTarget G g)).hom.app T z))
                (restriction_condition' G g)).symm⟩ := by
  rfl

/-- The composition law of a restriction, at the shape the `comp` field of
`AlgebraicGeometry.GroupoidInAlgebraicSpaces` expects. -/
public noncomputable abbrev restrictionCompForGroupoid
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B)
    {U' : AlgebraicSpaces C S hS} (g : U' ⟶ G.objects) :
    AlgebraicSpaces.fiberProduct C S hS (restrictionSource G g) (restrictionTarget G g) ⟶
      restrictionArrows G g := restrictionComp G g

end GroupoidInAlgebraicSpaces

end AlgebraicGeometry

end
