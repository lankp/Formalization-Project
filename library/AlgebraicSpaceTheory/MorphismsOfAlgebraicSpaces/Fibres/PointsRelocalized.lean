/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/PointsRelocalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsSmallerBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.Topology.Homeomorph.TransferInstance
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# The points of an algebraic space do not depend on the base scheme

Let `S ⟶ S'` be a morphism of the big fppf site. A presheaf over `S` is, by its extension (Tag
03I5), a presheaf over `S'`. It has the same points over `S` and over `S'`, and for an algebraic
space these points have the same topology.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 0A1A](https://stacks.math.columbia.edu/tag/0A1A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.OverShriek

/-- Two equal pairs with the same first component have the same second component. -/
private theorem eq_of_sigma_mk_eq {C : Type v} [Category.{u} C] {X T : C}
    (F : (Over T)ᵒᵖ ⥤ Type u) {χ : X ⟶ T} {s t : F.obj (op (Over.mk χ))}
    (h : (⟨χ, s⟩ : Σ χ : X ⟶ T, F.obj (op (Over.mk χ))) = ⟨χ, t⟩) : s = t :=
  eq_of_heq (Sigma.mk.inj h).2

/-- The morphism from the extension of `F` along `g : T ⟶ S` to the presheaf given by `g`. It maps a
section, which is a morphism to `T` with a section of `F`, to the morphism. -/
def viewStructureMap {C : Type v} [Category.{u} C] {S T : C} (g : T ⟶ S)
    (F : (Over T)ᵒᵖ ⥤ Type u) :
    (relocalizePresheafFunctor g).obj F ⟶ yoneda.obj (Over.mk g) where
  app A := ↾fun s ↦ Over.homMk s.1.1 s.2
  naturality {A A'} a := by
    ext s
    rfl

end CategoryTheory.OverShriek

namespace AlgebraicGeometry.Space

/-- A section over `A` of the extension of `F` along `k : S ⟶ S'` is a morphism `ψ : A ⟶ S` over
`S'` with a section of `F` over `(A, ψ)`. -/
def relocalizedSectionEquiv (B : BigFppfSite.{u}) (S S' : Scheme.{u}) (hS : B.Contains S)
    (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (A : BigFppfOver B S' hS') :
    ((OverShriek.relocalizePresheafFunctor k).obj F).obj (op A) ≃
      {p : Σ ψ : A.left ⟶ B.obj hS, F.obj (op (Over.mk ψ)) // p.1 ≫ k = A.hom} := by
  dsimp [OverShriek.relocalizePresheafFunctor, OverShriek.presheaf,
    OverShriek.presheafFunctor, OverShriek.presheafFunctorToOver, OverShriek.fiberFunctor,
    OverShriek.fiber, OverShriek.presheafToYoneda, Functor.toOver,
    Functor.toCostructuredArrow]
  exact {
    toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
    invFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

variable (B : BigFppfSite.{u}) (S Z : Scheme.{u}) (hS : B.Contains S) (hZ : B.Contains Z)

/-- A field-valued point of `F` as a field-valued point of the extension of `F` along `g`. -/
noncomputable def relocalizedFieldPoint (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (p : FieldValuedPoint B S hS F) :
    FieldValuedPoint B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F) := by
  classical
  refine { carrier := p.carrier, field := p.field, contained := p.contained
           toBase := B.inclusion.map (p.siteObject.hom ≫ g), value := ?_ }
  let A : BigFppfOver B Z hZ := (Over.map g).obj p.siteObject
  change ((OverShriek.relocalizePresheafFunctor g).obj F).obj (op A)
  exact (relocalizedSectionEquiv B S Z hS hZ g F A).symm
    ⟨⟨p.siteObject.hom, p.value⟩, rfl⟩

/-- A field-valued point of the extension of `F` along `g` as a field-valued point of `F`. -/
noncomputable def originalFieldPoint (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (p : FieldValuedPoint B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F)) :
    FieldValuedPoint B S hS F := by
  classical
  let z := relocalizedSectionEquiv B S Z hS hZ g F p.siteObject p.value
  refine { carrier := p.carrier, field := p.field, contained := p.contained
           toBase := B.inclusion.map z.1.1, value := ?_ }
  change F.obj (op (Over.mk z.1.1))
  exact z.1.2

/-- If a field-valued point of `F` dominates another one, it does so in the extension of `F`. -/
theorem dominates_relocalizedFieldPoint (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) {p q : FieldValuedPoint B S hS F}
    (h : p.Dominates B S hS F q) :
    (relocalizedFieldPoint B S Z hS hZ g F p).Dominates B Z hZ _
      (relocalizedFieldPoint B S Z hS hZ g F q) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(Over.map g).map a, ?_⟩
  apply Subtype.ext
  change (⟨_, F.map (Over.homMk a.left rfl :
      Over.mk (a.left ≫ q.siteObject.hom) ⟶ q.siteObject).op q.value⟩ :
    Σ t : (B.obj p.contained) ⟶ B.obj hS, F.obj (op (Over.mk t))) =
    ⟨p.siteObject.hom, p.value⟩
  rw [← ha]
  exact OverShriek.sigmaMk_eq F q.value _ a rfl

/-- If a field-valued point of the extension of `F` dominates another one, it does so in `F`. -/
theorem dominates_originalFieldPoint (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    {p q : FieldValuedPoint B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F)}
    (h : p.Dominates B Z hZ _ q) :
    (originalFieldPoint B S Z hS hZ g F p).Dominates B S hS F
      (originalFieldPoint B S Z hS hZ g F q) := by
  obtain ⟨a, ha⟩ := h
  have hi : a.left ≫ q.value.1.1 = p.value.1.1 := congrArg (fun z ↦ z.1.1) ha
  let b : (originalFieldPoint B S Z hS hZ g F p).siteObject ⟶
      (originalFieldPoint B S Z hS hZ g F q).siteObject := Over.homMk a.left hi
  refine ⟨b, ?_⟩
  have ht := OverShriek.sigmaMk_eq F q.value.1.2
    (Over.homMk a.left rfl : Over.mk (a.left ≫ q.value.1.1) ⟶ Over.mk q.value.1.1) b rfl
  exact OverShriek.eq_of_sigma_mk_eq F (ht.symm.trans (congrArg Subtype.val ha))

/-- The map from the points of `F` to those of its extension along `g`. -/
noncomputable def relocalizedPointsMap (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    points B S hS F → points B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F) :=
  Quot.map (relocalizedFieldPoint B S Z hS hZ g F) (by
    rintro p q ⟨r, hp, hq⟩
    exact ⟨relocalizedFieldPoint B S Z hS hZ g F r,
      dominates_relocalizedFieldPoint B S Z hS hZ g F hp,
      dominates_relocalizedFieldPoint B S Z hS hZ g F hq⟩)

/-- The map from the points of the extension of `F` along `g` to those of `F`. -/
noncomputable def originalPointsMap (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    points B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F) → points B S hS F :=
  Quot.map (originalFieldPoint B S Z hS hZ g F) (by
    rintro p q ⟨r, hp, hq⟩
    exact ⟨originalFieldPoint B S Z hS hZ g F r,
      dominates_originalFieldPoint B S Z hS hZ g F hp,
      dominates_originalFieldPoint B S Z hS hZ g F hq⟩)

/-- Every point of the extension of `F` comes from a point of `F`. -/
theorem relocalizedPointsMap_surjective (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    Function.Surjective (relocalizedPointsMap B S Z hS hZ g F) := by
  intro p
  induction p using Quot.inductionOn with | h p =>
  let q := originalFieldPoint B S Z hS hZ g F p
  refine ⟨q.class B S hS F, ?_⟩
  apply Quot.sound
  let r := relocalizedFieldPoint B S Z hS hZ g F q
  refine ⟨r, FieldValuedPoint.dominates_refl _ _ _ _ r, ?_⟩
  let a : r.siteObject ⟶ p.siteObject := Over.homMk (𝟙 _) (by
    apply ObjectProperty.hom_ext
    change (𝟙 _) ≫ p.toBase = _
    simp only [Category.id_comp]
    exact congrArg (fun t ↦ B.inclusion.map t)
      (relocalizedSectionEquiv B S Z hS hZ g F p.siteObject p.value).2.symm)
  exact ⟨a, Subtype.ext (OverShriek.sigmaMk_eq_self F _ _ rfl)⟩

/-- Different points of `F` give different points of its extension. -/
theorem relocalizedPointsMap_injective (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    Function.Injective (relocalizedPointsMap B S Z hS hZ g F) := by
  apply Function.LeftInverse.injective (g := originalPointsMap B S Z hS hZ g F)
  intro x
  induction x using Quot.inductionOn with | h p => rfl

/-- The map from the points of a presheaf to those of its extension is natural. -/
theorem relocalizedPointsMap_naturality (g : B.obj hS ⟶ B.obj hZ)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G) (x : points B S hS F) :
    relocalizedPointsMap B S Z hS hZ g G (pointsMap B S hS F a x) =
      pointsMap B Z hZ _ ((OverShriek.relocalizePresheafFunctor g).map a)
        (relocalizedPointsMap B S Z hS hZ g F x) := by
  induction x using Quot.inductionOn with | h p => rfl

/-- The bijection between the points of `F` and those of its extension along `g`. -/
noncomputable def relocalizedPointsEquiv (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    points B S hS F ≃ points B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F) :=
  Equiv.ofBijective _ ⟨relocalizedPointsMap_injective B S Z hS hZ g F,
    relocalizedPointsMap_surjective B S Z hS hZ g F⟩

/-- A morphism from a scheme `W` over `Z` to the extension of `F` comes from a scheme `U` over `S`,
isomorphic to `W` over `Z`, and a morphism `U ⟶ F`. -/
theorem exists_relocalized_yoneda_factorization (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (W : BigFppfOver B Z hZ)
    (a : yoneda.obj W ⟶ (OverShriek.relocalizePresheafFunctor g).obj F) :
    ∃ (U : BigFppfOver B S hS) (e : W ≅ (Over.map g).obj U) (b : yoneda.obj U ⟶ F),
      a = yoneda.map e.hom ≫ (relocalizedYonedaIso B (B.obj hS) (B.obj hZ) g U).inv ≫
        (OverShriek.relocalizePresheafFunctor g).map b := by
  let x := yonedaEquiv a
  let U : BigFppfOver B S hS := Over.mk x.1.1
  let e : W ≅ (Over.map g).obj U := Over.isoMk (Iso.refl _) x.2
  refine ⟨U, e, yonedaEquiv.symm x.1.2, ?_⟩
  apply yonedaEquiv.injective
  change x = _
  apply Subtype.ext
  change x.1 = ⟨_, F.map
    (Over.homMk (𝟙 W.left) rfl : Over.mk ((𝟙 W.left) ≫ x.1.1) ⟶ U).op x.1.2⟩
  exact (OverShriek.sigmaMk_eq_self F x.1.2 _ rfl).symm

/-- If a morphism of presheaves over `S` is representable with the property `P`, then so is its
extension along `g`. -/
theorem presheaf_relocalized (g : B.obj hS ⟶ B.obj hZ) (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (ha : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf a) :
    (P.inverseImage (BigFppfOver.toScheme B Z hZ)).presheaf
      ((OverShriek.relocalizePresheafFunctor g).map a) := by
  let R := OverShriek.relocalizePresheafFunctor g
  have _ : PreservesLimitsOfShape WalkingCospan R :=
    CategoryTheory.OverShriek.preservesLimitsOfShape_relocalizePresheafFunctor g
  apply MorphismProperty.relative.of_exists
  intro W b
  obtain ⟨U, e, b', rfl⟩ := exists_relocalized_yoneda_factorization B S Z hS hZ g G W b
  let V := ha.rep.pullback b'
  let v := ha.rep.snd b'
  let c := ha.rep.fst b'
  let iU := (relocalizedYonedaIso B (B.obj hS) (B.obj hZ) g U).symm
  let iV := (relocalizedYonedaIso B (B.obj hS) (B.obj hZ) g V).symm
  refine ⟨(Over.map g).obj V, iV.hom ≫ R.map c, (Over.map g).map v ≫ e.inv, ?_, ?_⟩
  · apply ((ha.rep.isPullback b').map R).of_iso' iV (Iso.refl _)
      (yoneda.mapIso e ≪≫ iU) (Iso.refl _)
    · simp [c]
    · dsimp [iV, iU]
      rw [yoneda.map_comp]
      simp only [Category.assoc, ← Functor.map_comp_assoc, e.inv_hom_id]
      rw [Category.comp_id, Iso.inv_comp_eq, ← Category.assoc,
        ← relocalizedYonedaIso_naturality B (B.obj hS) (B.obj hZ) g v, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · simp [R]
    · simp [iU, R, Category.assoc]
  · change P ((BigFppfOver.toScheme B Z hZ).map ((Over.map g).map v ≫ e.inv))
    rw [Functor.map_comp]
    exact MorphismProperty.RespectsIso.postcomp P
      ((BigFppfOver.toScheme B Z hZ).map e.inv) _ (ha.property_snd b')

/-- The topology on the points of `F` is induced from that on the points of its extension. -/
theorem induced_relocalizedPointsEquiv (g : B.obj hS ⟶ B.obj hZ)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    TopologicalSpace.induced (relocalizedPointsEquiv B S Z hS hZ g F)
        (pointTopology B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F)) =
      pointTopology B S hS F := by
  let _ := pointTopology B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F)
  have h (V) : IsOpen V ↔
      @IsOpen _ (pointTopology B S hS F) (relocalizedPointsEquiv B S Z hS hZ g F ⁻¹' V) := by
    rw [show ⇑(relocalizedPointsEquiv B S Z hS hZ g F) = pointsRelocalize B S Z hS hZ g F by
      funext x
      induction x using Quot.inductionOn with | h p => rfl]
    exact isOpen_pointsRelocalize_iff B S Z hS hZ g F V
  ext V
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact (h W).1 hW
  · intro hV
    have hi := Set.preimage_image_eq V (relocalizedPointsEquiv B S Z hS hZ g F).injective
    exact ⟨_, (h _).2 (hi.symm ▸ hV), hi⟩

/-- The topologies on the points of the algebraic spaces over `S` that come from their extensions
along `g` satisfy the three conditions that determine the topology (Tag 03BX). -/
noncomputable def relocalizedPointTopologyFamily (g : B.obj hS ⟶ B.obj hZ) :
    PointTopologyFamily B S hS where
  topology F _ := TopologicalSpace.induced (relocalizedPointsEquiv B S Z hS hZ g F)
    (pointTopology B Z hZ ((OverShriek.relocalizePresheafFunctor g).obj F))
  scheme U W := by
    rw [induced_relocalizedPointsEquiv]
    exact (pointTopologyFamily B S hS).scheme U W
  continuous hF hG f := by
    rw [induced_relocalizedPointsEquiv, induced_relocalizedPointsEquiv]
    exact (pointTopologyFamily B S hS).continuous hF hG f
  etale_isOpenMap hF U f hf := by
    rw [induced_relocalizedPointsEquiv, induced_relocalizedPointsEquiv]
    exact (pointTopologyFamily B S hS).etale_isOpenMap hF U f hf

end AlgebraicGeometry.Space

end
