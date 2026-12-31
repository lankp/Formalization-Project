/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange
import Preliminaries.Categories.Adjunction.LiftedConjugate

/-!
# The counit of the adjunction of derived pullback and direct image for a composite

## Main results

* `DCAG.Duality.adjunctionQCoh_counit_app_hom`: the counit on $D_{qc}$ is the one on the
  derived categories of all modules.
* `DCAG.Duality.pullbackQCoh_map_comp_counit`: the counit for a composite is the composite of
  the counits.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (1).
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)

/-- The counit $\mathbf{L}(h \circ g)^*\mathbf{R}(h \circ g)_*L \to L$ is the composite
$\mathbf{L}g^*\mathbf{L}h^*\mathbf{R}h_*\mathbf{R}g_*L \to \mathbf{L}g^*\mathbf{R}g_*L \to L$. -/
theorem derivedPullback_map_comp_counit (L : DerivedCategory X.Modules) :
    (derivedPullbackCompIso g h).hom.app
        ((derivedPushforward h).obj ((derivedPushforward g).obj L)) ≫
        (derivedPullback (g ≫ h)).map ((derivedPushforwardCompIso g h).hom.app L) ≫
          (derivedAdjunction (g ≫ h)).counit.app L =
      (derivedPullback g).map ((derivedAdjunction h).counit.app ((derivedPushforward g).obj L)) ≫
        (derivedAdjunction g).counit.app L := by
  have h1 := Adjunction.rightAdjointUniq_hom_app_counit
    (((derivedAdjunction h).comp (derivedAdjunction g)).ofNatIsoLeft
      (derivedPullbackCompIso g h)) (derivedAdjunction (g ≫ h)) L
  refine (congrArg _ h1).trans ?_
  simp

variable [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- The counit of the adjunction on $D_{qc}$ is the counit of the adjunction on the derived
categories of all modules. -/
theorem adjunctionQCoh_counit_app_hom (L : quasiCoherentDerivedCategory X) :
    ((adjunctionQCoh g).counit.app L).hom = (derivedAdjunction g).counit.app L.obj :=
  CategoryTheory.ObjectProperty.restrictFullyFaithful_lift_counit_app_hom (derivedAdjunction g)
    (fun X i ↦ isQuasicoherent_homology_derivedPullback' g X i)
    (fun Y i ↦ isQuasicoherent_homology_derivedPushforward_of_qcqs g Y i) L

/-- The counit on $D_{qc}$ for a composite is the composite of the counits. -/
theorem pullbackQCoh_map_comp_counit [CompactSpace Z] [QuasiSeparatedSpace Z]
    (L : quasiCoherentDerivedCategory X) :
    (derivedPullbackCompIso g h).hom.app
        ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)).obj ≫
        ((pullbackQCoh (g ≫ h)).map ((pushforwardQCohComp g h).hom.app L)).hom ≫
          ((adjunctionQCoh (g ≫ h)).counit.app L).hom =
      ((pullbackQCoh g).map ((adjunctionQCoh h).counit.app ((pushforwardQCoh g).obj L))).hom ≫
        ((adjunctionQCoh g).counit.app L).hom := by
  have h1 := derivedPullback_map_comp_counit g h L.obj
  rw [adjunctionQCoh_counit_app_hom, adjunctionQCoh_counit_app_hom]
  refine h1.trans (congrArg (fun k ↦ (derivedPullback g).map k ≫ _) ?_)
  exact (adjunctionQCoh_counit_app_hom h ((pushforwardQCoh g).obj L)).symm

end DCAG.Duality
