/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Points/FieldValued.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Points of a scheme as field-valued points

A *field-valued point* of a scheme `X` is a morphism `Spec K ⟶ X` with `K` a field. Two of them are
equivalent if they have a common extension. The points of `X` are the equivalence classes, and
`Spec κ(x) ⟶ X` is the smallest representative of the class of `x`.

## Main definitions

* `AlgebraicGeometry.FieldValuedPoint`: a field together with a morphism from its spectrum.
* `AlgebraicGeometry.FieldValuedPoint.Dominates`: one field-valued point factors through another.
* `AlgebraicGeometry.FieldValuedPoint.HasCommonExtension`: the relation of admitting a common
  field-valued refinement.
* `AlgebraicGeometry.FieldValuedPoint.IsSmallest`: the universal property of a smallest
  representative.

## Main results

* `AlgebraicGeometry.FieldValuedPoint.hasCommonExtension_iff_point_eq`: the common-extension
  relation is equality of the underlying points.
* `AlgebraicGeometry.FieldValuedPoint.canonical_isSmallest`: `Spec κ(x) ⟶ X` is the smallest
  representative of the class of `x`.

## References

* [Stacks Project, Tag 01J9](https://stacks.math.columbia.edu/tag/01J9)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

add_to_stacks 01J9 "morphisms from the spectrum of a fixed field"
  AlgebraicGeometry.Scheme.SpecToEquivOfField
add_to_ega "I 2.4.6" AlgebraicGeometry.Scheme.SpecToEquivOfField
add_to_ega "I 3.4.5" "partial, special case" AlgebraicGeometry.Scheme.SpecToEquivOfField
add_to_ega "II 1.7.10" "Opening clause" AlgebraicGeometry.Scheme.SpecToEquivOfField

/-- A field-valued point of `X` is a morphism `Spec(K) ⟶ X` for a field `K`. -/
structure FieldValuedPoint (X : Scheme.{u}) where
  /-- The field of definition of the point. -/
  carrier : Type u
  /-- The field structure on the field of definition. -/
  [field : Field carrier]
  /-- The morphism from the spectrum of the field. -/
  map : Spec (.of carrier) ⟶ X

attribute [instance] FieldValuedPoint.field

namespace FieldValuedPoint

/-- The image in `X` of the unique point of the spectrum of the field. -/
noncomputable def point {X : Scheme.{u}} (p : FieldValuedPoint X) : X :=
  p.map (IsLocalRing.closedPoint p.carrier)

/-- The canonical field-valued point `Spec(κ(x)) ⟶ X` attached to `x`. -/
noncomputable def canonical (X : Scheme.{u}) (x : X) : FieldValuedPoint X where
  carrier := X.residueField x
  map := X.fromSpecResidueField x

/-- A field-valued point dominates another if its map to `X` factors through it. -/
def Dominates {X : Scheme.{u}} (p q : FieldValuedPoint X) : Prop :=
  ∃ f : Spec (.of p.carrier) ⟶ Spec (.of q.carrier), f ≫ q.map = p.map

/-- Two field-valued points have a common field-valued extension. -/
def HasCommonExtension {X : Scheme.{u}} (p q : FieldValuedPoint X) : Prop :=
  ∃ r : FieldValuedPoint X, r.Dominates p ∧ r.Dominates q

/-- A representative is smallest in its equivalence class when every representative of the
same point factors through it in a unique way. -/
def IsSmallest {X : Scheme.{u}} (q : FieldValuedPoint X) : Prop :=
  ∀ p : FieldValuedPoint X, p.point = q.point →
    ∃! f : Spec (.of p.carrier) ⟶ Spec (.of q.carrier), f ≫ q.map = p.map

/-- A field-valued point dominating another one has the same image point. -/
private theorem point_eq_of_dominates {X : Scheme.{u}} {p q : FieldValuedPoint X}
    (h : q.Dominates p) : q.point = p.point := by
  obtain ⟨f, hf⟩ := h
  rw [point, ← hf]
  exact congrArg p.map (Subsingleton.elim _ _)

/-- The canonical morphism `Spec(κ(x)) ⟶ X` is the smallest representative of the equivalence
class corresponding to `x`. -/
@[stacks 01J9 "the smallest representative", ega "I 2.4.6" "factorization via κ(x)"]
theorem canonical_isSmallest {X : Scheme.{u}} (x : X) :
    (canonical X x).IsSmallest := by
  intro p hp
  let e := X.SpecToEquivOfField p.carrier p.map
  have he : e.1 = x := hp.trans (Scheme.fromSpecResidueField_apply x _)
  let φ : X.residueField x ⟶ .of p.carrier :=
    (X.residueFieldCongr he).inv ≫ e.2
  have hfac : Spec.map φ ≫ (canonical X x).map = p.map := by
    change Spec.map φ ≫ X.fromSpecResidueField x = p.map
    calc
      Spec.map φ ≫ X.fromSpecResidueField x =
          Spec.map e.2 ≫ (Spec.map (X.residueFieldCongr he).inv ≫
            X.fromSpecResidueField x) := by
        dsimp [φ]
        rw [Spec.map_comp, Category.assoc]
      _ = Spec.map e.2 ≫ X.fromSpecResidueField e.1 := by
        subst x
        simp
      _ = p.map := (X.SpecToEquivOfField p.carrier).left_inv p.map
  have : Mono (canonical X x).map := inferInstanceAs (Mono (X.fromSpecResidueField x))
  exact ⟨Spec.map φ, hfac, fun g hg ↦ (cancel_mono _).1 (hg.trans hfac.symm)⟩

/-- Two field-valued points have a common field-valued extension if and only if they have the same
image point. -/
@[stacks 01J9 "the common-extension relation", ega "I 3.4.5" "location map"]
theorem hasCommonExtension_iff_point_eq {X : Scheme.{u}} (p q : FieldValuedPoint X) :
    p.HasCommonExtension q ↔ p.point = q.point := by
  constructor
  · rintro ⟨r, hrp, hrq⟩
    exact (point_eq_of_dominates hrp).symm.trans (point_eq_of_dominates hrq)
  · intro h
    have hx : (canonical X q.point).point = q.point := Scheme.fromSpecResidueField_apply q.point _
    obtain ⟨a, ha, -⟩ := canonical_isSmallest q.point p (h.trans hx.symm)
    obtain ⟨b, hb, -⟩ := canonical_isSmallest q.point q hx.symm
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
    let K := X.residueField q.point
    let : Algebra K p.carrier := φ.hom.toAlgebra
    let : Algebra K q.carrier := ψ.hom.toAlgebra
    have : Nontrivial (p.carrier ⊗[K] q.carrier) :=
      Module.FaithfullyFlat.lTensor_nontrivial K p.carrier q.carrier
    obtain ⟨M, _, _, _, _, _, _⟩ := exists_common_extension K p.carrier q.carrier
    have hM : ψ ≫ CommRingCat.ofHom (algebraMap q.carrier M) =
        φ ≫ CommRingCat.ofHom (algebraMap p.carrier M) :=
      CommRingCat.hom_ext ((IsScalarTower.algebraMap_eq K q.carrier M).symm.trans
        (IsScalarTower.algebraMap_eq K p.carrier M))
    refine ⟨⟨M, Spec.map (CommRingCat.ofHom (algebraMap p.carrier M)) ≫ p.map⟩, ⟨_, rfl⟩,
      Spec.map (CommRingCat.ofHom (algebraMap q.carrier M)), ?_⟩
    rw [← ha, ← hb, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hM]

end FieldValuedPoint

end AlgebraicGeometry
