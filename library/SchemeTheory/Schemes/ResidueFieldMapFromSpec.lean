/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ResidueFieldMapFromSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Morphisms that are isomorphisms on residue fields

## Main results

* `AlgebraicGeometry.isIso_residueFieldMap_of_stalkMap_surjective`: a morphism that is surjective on
  the stalks at a point is an isomorphism on the residue fields there.
* `AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField`: so is `Spec κ(x) ⟶ X`.
* `AlgebraicGeometry.isIso_residueFieldMap_of_mem_range_section`: so is a morphism with a section,
  at the points of the section.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes whose stalk map at `x` is surjective induces an isomorphism on
residue fields at `x`. -/
theorem isIso_residueFieldMap_of_stalkMap_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (hf : Function.Surjective (f.stalkMap x)) : IsIso (f.residueFieldMap x) := by
  have hs : Function.Surjective (f.residueFieldMap x).hom := by
    intro y
    obtain ⟨z, hz⟩ := X.residue_surjective x y
    obtain ⟨w, hw⟩ := hf z
    refine ⟨Y.residue (f x) w, ?_⟩
    have heq := congrArg (fun φ ↦ φ w)
      (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x))
    change (f.residueFieldMap x).hom (Y.residue (f x) w) = X.residue x (f.stalkMap x w) at heq
    rw [hw, hz] at heq
    exact heq
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨RingHom.injective _, hs⟩

/-- The canonical morphism from the spectrum of a residue field induces isomorphisms on
residue fields. -/
lemma isIso_residueFieldMap_fromSpecResidueField
    (X : Scheme.{u}) (x : X) (p : Spec (X.residueField x)) :
    IsIso ((X.fromSpecResidueField x).residueFieldMap p) := by
  let q : Spec (X.residueField x) := by
    rw [Spec_carrier]
    exact IsLocalRing.closedPoint (X.residueField x)
  have hp : p = q := Subsingleton.elim _ _
  subst p
  have : IsPreimmersion (X.fromSpecResidueField x) := by
    dsimp only [Scheme.fromSpecResidueField]
    rw [IsPreimmersion.comp_iff]
    infer_instance
  exact isIso_residueFieldMap_of_stalkMap_surjective _ _
    ((X.fromSpecResidueField x).stalkMap_surjective q)

/-- A morphism that has a section induces an isomorphism on residue fields at every point of the
image of the section. -/
theorem isIso_residueFieldMap_of_mem_range_section {X Y : Scheme.{u}}
    (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (y : Y) :
    IsIso (f.residueFieldMap (s y)) := by
  have key : ∀ g : Y ⟶ Y, g = 𝟙 Y → IsIso (g.residueFieldMap y) := by
    intro g hg
    subst hg
    rw [Scheme.residueFieldMap_id]
    exact IsIso.id _
  have hcomp : IsIso (f.residueFieldMap (s y) ≫ s.residueFieldMap y) :=
    Scheme.residueFieldMap_comp s f y ▸ key _ hs
  have hbij := ConcreteCategory.bijective_of_isIso
    (f.residueFieldMap (s y) ≫ s.residueFieldMap y)
  apply (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap (s y))).mpr
  refine ⟨fun a b hab ↦ hbij.injective ?_, fun b ↦ ?_⟩
  · simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using
      congrArg (s.residueFieldMap y).hom hab
  · obtain ⟨a, ha⟩ := hbij.surjective ((s.residueFieldMap y).hom b)
    exact ⟨a, (s.residueFieldMap y).hom.injective (by
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using ha)⟩

end AlgebraicGeometry
