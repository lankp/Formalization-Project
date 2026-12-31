/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionAlongAComposite
import SchemeTheory.Varieties.EulerCharIso.SchemeIsoDegree
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedPushforwardStructureSheaf

/-!
# Direct images of skyscraper sheaves

Over an algebraically closed field, the derived direct image of the skyscraper sheaf of a closed
point is the skyscraper sheaf of the image of the point.

## Main results

* `DCAG.CompleteIntersection.nonempty_derivedPushforward_skyscraperObj_iso`

## Tags

skyscraper sheaf, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

/-- The composition isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*` for morphisms of schemes. -/
private noncomputable def pushforwardCompIso {W Z Y : Scheme.{u}} (f : W ⟶ Z) (g : Z ⟶ Y) :
    derivedPushforwardModules f ⋙ derivedPushforwardModules g ≅ derivedPushforwardModules (f ≫ g) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso
    f.toLRSHom.toShHom g.toLRSHom.toShHom

/-- The direct image of the structure sheaf does not change under composition with an isomorphism
at the source. -/
theorem nonempty_derivedPushforwardStructureSheaf_comp_iso {W Z Y : Scheme.{u}} (φ : W ⟶ Z)
    [IsIso φ] (p : Z ⟶ Y) :
    Nonempty (derivedPushforwardStructureSheaf (φ ≫ p) ≅ derivedPushforwardStructureSheaf p) :=
  ⟨((pushforwardCompIso φ p).app _).symm ≪≫ (derivedPushforwardModules p).mapIso
    (derivedPushforwardStructureSheafIsoSingle φ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (AlgebraicGeometry.pushforwardUnitIso φ))⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f]

/-- The skyscraper sheaf of a closed point is the direct image of the structure sheaf along the
corresponding rational point. -/
theorem nonempty_skyscraperObj_iso {x : X} (hx : IsClosed ({x} : Set X)) :
    Nonempty (skyscraperObj X x ≅
      derivedPushforwardStructureSheaf (pointOfClosedPoint f x hx)) := by
  have h1 : IsIso (X.fromSpecResidueField x ≫ f) := by
    rw [← SpecMap_residueFieldIsoBase_inv f x hx]
    infer_instance
  have h2 : (X.fromSpecResidueField x ≫ f) ≫ pointOfClosedPoint f x hx =
      X.fromSpecResidueField x := by
    rw [← SpecMap_residueFieldIsoBase_inv f x hx, pointOfClosedPoint, ← Category.assoc,
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨e⟩ := nonempty_derivedPushforwardStructureSheaf_comp_iso
    (X.fromSpecResidueField x ≫ f) (pointOfClosedPoint f x hx)
  rw [h2] at e
  exact ⟨e⟩

/-- Let `g` be a morphism over an algebraically closed field.  The direct image of the skyscraper
sheaf of a closed point `x` is the skyscraper sheaf of `g x`. -/
theorem nonempty_derivedPushforward_skyscraperObj_iso (f' : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f'] (g : X ⟶ Y) (w : g ≫ f' = f)
    {x : X} (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({g x} : Set Y)) :
    Nonempty ((derivedPushforwardModules g).obj (skyscraperObj X x) ≅ skyscraperObj Y (g x)) := by
  obtain ⟨e⟩ := nonempty_skyscraperObj_iso f hx
  obtain ⟨e'⟩ := nonempty_skyscraperObj_iso f' hy
  have h : pointOfClosedPoint f x hx ≫ g = pointOfClosedPoint f' (g x) hy :=
    ext_of_apply_closedPoint_eq f' (by rw [Category.assoc, w, pointOfClosedPoint_comp])
      (pointOfClosedPoint_comp _ _ _)
      ((congrArg g (pointOfClosedPoint_apply f x hx _)).trans
        (pointOfClosedPoint_apply f' _ hy _).symm)
  rw [← h] at e'
  exact ⟨(derivedPushforwardModules g).mapIso e ≪≫
    (pushforwardCompIso (pointOfClosedPoint f x hx) g).app _ ≪≫ e'.symm⟩

end DCAG.CompleteIntersection
