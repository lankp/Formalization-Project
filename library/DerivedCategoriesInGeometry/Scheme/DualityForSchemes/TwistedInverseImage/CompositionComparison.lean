/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/CompositionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeTrace
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import Preliminaries.Categories.Monoidal.ComparisonMapComp

/-!
# Equation 48.8.0.1 for a composite

For composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of quasi-compact and quasi-separated
schemes with `h = f ≫ g` and right adjoints `a`, `b`, `c` of `Rf_*`, `Rg_*`, `Rh_*` on `D_QCoh`,
the maps `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` of Equation 48.8.0.1 for `f`, `g` and `h` are compatible with
`Lh^* = Lf^* ∘ Lg^*` and `c = a ∘ b` ([Stacks, Tag 0B6R]).
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

variable {X Y Z : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composite of the derived adjunctions of `g` and `f` on `D_QCoh`, read through the
composition formulas for derived pullback and derived direct image, has the counit of the derived
adjunction of `f ≫ g`. -/
theorem map_quasiCoherentDerivedPushforwardCompIso_comp_counit
    (M : quasiCoherentDerivedCategory X) :
    (quasiCoherentDerivedPullback' (f ≫ g)).map
        ((quasiCoherentDerivedPushforwardCompIso f g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).hom.app M) ≫
      (quasiCoherentDerivedAdjunction (f ≫ g) (isQuasicoherent_homology_derivedPullback' _)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).counit.app M =
    (quasiCoherentDerivedPullbackCompIso f g).inv.app _ ≫
      ((quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).comp
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))).counit.app M := by
  apply ObjectProperty.hom_ext
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (((derivedAdjunction g).comp (derivedAdjunction f)).ofNatIsoLeft (derivedPullbackCompIso f g))
    (derivedAdjunction (f ≫ g)) M.obj
  simp only [Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_counit_app] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Adjunction.comp_counit_app,
    quasiCoherentDerivedPullback_map_hom, quasiCoherentDerivedAdjunction_counit_app_hom,
    quasiCoherentDerivedPullbackCompIso_inv_app_hom,
    quasiCoherentDerivedPushforwardCompIso_hom_app_hom]
  exact h

/-- The twisted inverse image of `f ≫ g` is that of `g` followed by that of `f`, compatibly with
the counits through the composition formula for derived direct image. -/
theorem map_twistedInverseImageCompIso_inv_comp_counit (L : quasiCoherentDerivedCategory Z) :
    (quasiCoherentDerivedPushforward (f ≫ g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).map
        ((twistedInverseImageCompIso f g (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).symm.hom.app L) ≫
      (twistedInverseImageAdjunction (f ≫ g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).counit.app L =
    (quasiCoherentDerivedPushforwardCompIso f g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (f ≫ g))).inv.app _ ≫
      ((twistedInverseImageAdjunction f
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).comp
        (twistedInverseImageAdjunction g
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))).counit.app L := by
  rw [twistedInverseImageCompIso, Iso.symm_hom, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.rightAdjointUniq_hom_app_counit, Adjunction.ofNatIsoLeft_counit]
  rfl

end DCAG.Duality

end
