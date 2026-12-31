/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/CompositionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeTrace
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChange
public import Preliminaries.Categories.Monoidal.ComparisonMapComp
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# Counits for a composite of morphisms

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of quasi-compact and quasi-separated schemes, the
isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`, `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*` and `a_{f ≫ g} ≅ a_g ⋙ a_f` on
`D_QCoh` are compatible with the counits of the adjunctions `L^* ⊣ R_*` and `R_* ⊣ a`.

## Main results

* `DCAG.Duality.map_quasiCoherentDerivedPushforwardCompIso_comp_counit`: the counits of `L^* ⊣ R_*`.
* `DCAG.Duality.map_twistedInverseImageCompIso_inv_comp_counit`: the counits of `R_* ⊣ a`.
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

variable {X Y Z : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The counit of `L(f ≫ g)^* ⊣ R(f ≫ g)_*` on `D_QCoh` is the one of the composite of the
adjunctions of `g` and `f`, under the isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and
`Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. -/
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

/-- The counit of `R(f ≫ g)_* ⊣ a_{f ≫ g}` is the one of the composite of the adjunctions of `f` and
`g`, under the isomorphisms `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*` and `a_{f ≫ g} ≅ a_g ⋙ a_f`. -/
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
    Adjunction.rightAdjointUniq_hom_app_counit]
  exact congrArg (NatTrans.app · L) (Adjunction.ofNatIsoLeft_counit _ _)

end DCAG.Duality

end
