/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Representability/GroupSchemeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor
public import SchemeTheory.Schemes.RepresentableOverBase

/-!
# A criterion for representability of group-valued functors

A Zariski sheaf of groups over a field is represented by a group scheme if it has a representable
open subfunctor whose translates by rational points meet every point over a field extension: the
translates cover the sheaf.

## Main definitions

* `AlgebraicGeometry.fieldExtensionPoint`: the spectrum of a field extension, viewed as a scheme
  over the ground field.
* `AlgebraicGeometry.translateSection`: the translation of a presheaf of groups by a section over
  the base.

## Main results

* `AlgebraicGeometry.exists_grp_iso_of_representable_openSubfunctor`: the representing group
  scheme.

## Implementation notes

The group scheme is a group object in schemes over `Spec k`, and the representing isomorphism is an
isomorphism of group-valued functors. The open subfunctor is a subfunctor of the underlying
type-valued functor.

## References

* [Stacks Project, Tag 0B9Q](https://stacks.math.columbia.edu/tag/0B9Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The spectrum of a field extension, as a scheme over the ground field. -/
noncomputable abbrev fieldExtensionPoint (k : Type u) [Field k] (K : Type u) [Field K]
    [Algebra k K] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Every point of a scheme over `k` is the image of the spectrum of a field extension of `k`. -/
theorem exists_fieldExtensionPoint_hom {k : Type u} [Field k] (T : Over (Spec (.of k)))
    (t : T.left) : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (a : fieldExtensionPoint k K ⟶ T),
      t ∈ Set.range a.left := by
  let : Algebra k (T.left.residueField t) :=
    RingHom.toAlgebra (Spec.homEquiv (T.left.fromSpecResidueField t ≫ T.hom)).hom
  refine ⟨T.left.residueField t, inferInstance, inferInstance,
    Over.homMk (T.left.fromSpecResidueField t) ?_, ?_⟩
  · apply Spec.homEquiv.injective
    simp [fieldExtensionPoint, RingHom.algebraMap_toAlgebra]
  · exact (Set.ext_iff.mp (T.left.range_fromSpecResidueField t) t).2 rfl

section Translation

variable {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})

/-- The translation `x ↦ r x` of a presheaf of groups by a section `r` over the base. -/
def translateSection (r : G.obj (op (Over.mk (𝟙 S)))) : G ⋙ forget GrpCat ⟶ G ⋙ forget GrpCat where
  app T := ↾fun x : G.obj T ↦ G.map (Over.homMk T.unop.hom : T.unop ⟶ Over.mk (𝟙 S)).op r * x
  naturality T T' a := by
    ext (x : G.obj T)
    have h : (Over.homMk T.unop.hom : T.unop ⟶ Over.mk (𝟙 S)).op ≫ a =
        (Over.homMk T'.unop.hom : T'.unop ⟶ Over.mk (𝟙 S)).op :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp))
    change G.map _ r * G.map a x = G.map a (G.map _ r * x)
    rw [map_mul, ← h, G.map_comp, ConcreteCategory.comp_apply]

/-- The value of a translation. -/
theorem translateSection_app (r : G.obj (op (Over.mk (𝟙 S)))) {T : Over S} (x : G.obj (op T)) :
    (translateSection G r).app (op T) x =
      G.map (Over.homMk T.hom : T ⟶ Over.mk (𝟙 S)).op r * x :=
  rfl

/-- Translation by `r⁻¹` after translation by `r` is the identity. -/
theorem translateSection_inv_app (r : G.obj (op (Over.mk (𝟙 S)))) {T : Over S}
    (x : G.obj (op T)) :
    (translateSection G r⁻¹).app (op T) ((translateSection G r).app (op T) x) = x := by
  rw [translateSection_app, translateSection_app, map_inv, inv_mul_cancel_left]

/-- A translation is an isomorphism. -/
instance isIso_translateSection (r : G.obj (op (Over.mk (𝟙 S)))) : IsIso (translateSection G r) :=
  ⟨translateSection G r⁻¹, by ext T x; exact translateSection_inv_app G r x, by
    ext T x
    simpa using translateSection_inv_app G r⁻¹ x⟩

end Translation

/-- A Zariski sheaf of groups with a representable open subfunctor meeting every
field-valued point after translation by a rational point is a group scheme. -/
@[stacks 0B9Q]
theorem exists_grp_iso_of_representable_openSubfunctor (k : Type u) [Field k]
    (G : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u})
    (hG : Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec (.of k)))
      (G ⋙ forget GrpCat))
    (F : Subfunctor (G ⋙ forget GrpCat))
    (hF : F.toFunctor.IsRepresentable)
    (hopen : (IsOpenImmersion.over (X := Spec (.of k))).presheaf F.ι)
    (hfield : ∀ (K : Type u) [Field K] [Algebra k K]
      (g : G.obj (op (fieldExtensionPoint k K))),
      ∃ g' : G.obj (op (Over.mk (𝟙 (Spec (.of k))))),
        (G.map (Over.homMk (fieldExtensionPoint k K).hom).op).hom g' * g ∈
          F.obj (op (fieldExtensionPoint k K))) :
    ∃ X : Grp (Over (Spec (.of k))), Nonempty (yonedaGrp.obj X ≅ G) := by
  obtain ⟨Y, ⟨hY⟩⟩ := hF.has_representation
  let e : yoneda.obj Y ≅ F.toFunctor := Functor.representableByEquiv hY
  have hφ (r : G.obj (op (Over.mk (𝟙 (Spec (.of k)))))) :
      (IsOpenImmersion.over (X := Spec (.of k))).presheaf
        (e.hom ≫ F.ι ≫ translateSection G r⁻¹) :=
    (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
      ((MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hopen)
  have hrep : (G ⋙ forget GrpCat).IsRepresentable := by
    refine Scheme.isRepresentable_of_isOpenImmersion_presheaf
      ((isSheaf_iff_isSheaf_of_type _ _).1 hG) _ hφ fun T x t ↦ ?_
    obtain ⟨K, _, _, a, ha⟩ := exists_fieldExtensionPoint_hom T t
    obtain ⟨r, hr⟩ := hfield K (G.map a.op x)
    refine ⟨r, _, a, e.inv.app _ ⟨_, hr⟩, ha, ?_⟩
    have h := ConcreteCategory.congr_hom (e.inv_hom_id_app (op (fieldExtensionPoint k K))) ⟨_, hr⟩
    exact (congrArg (fun z ↦ (translateSection G r⁻¹).app _ (F.ι.app _ z)) h).trans
      (translateSection_inv_app G r _)
  obtain ⟨X, ⟨hX⟩⟩ := hrep.has_representation
  let := GrpObj.ofRepresentableBy X G hX
  exact ⟨⟨X⟩, ⟨yonedaGrpObjIsoOfRepresentableBy X G hX⟩⟩

end AlgebraicGeometry
