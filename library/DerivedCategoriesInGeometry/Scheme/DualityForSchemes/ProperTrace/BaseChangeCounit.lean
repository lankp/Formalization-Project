/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition

/-!
# The transpose of the base change map

## Main results

* `DCAG.Duality.pullbackQCoh_map_baseChangeQCoh_comp_counit`: the transpose of the base change map
  of a cartesian square is the pullback of the counit.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (2).
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {W W' V V' : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    [CompactSpace W'] [QuasiSeparatedSpace W'] [CompactSpace V] [QuasiSeparatedSpace V]
    [CompactSpace V'] [QuasiSeparatedSpace V'] {p' : V' ⟶ V} {h' : V' ⟶ W'} {h : V ⟶ W}
    {p : W' ⟶ W}

/-- The transpose $\mathbf{L}(h')^*\mathbf{L}p^*\mathbf{R}h_*L \to \mathbf{L}(p')^*L$ of the base
change map is the isomorphism with $\mathbf{L}(p')^*\mathbf{L}h^*\mathbf{R}h_*L$ followed by
$\mathbf{L}(p')^*$ of the counit, by AxiomMath's
`DCAG.CategoryTheory.BaseChange.homEquiv_symm_map`. -/
theorem pullbackQCoh_map_baseChangeQCoh_comp_counit (sq : IsPullback p' h' h p)
    (L : quasiCoherentDerivedCategory V) :
    (pullbackQCoh h').map (baseChangeQCoh sq L) ≫ (adjunctionQCoh h').counit.app _ =
      (quasiCoherentDerivedPullbackCompIso h' p).hom.app _ ≫
        (quasiCoherentDerivedPullbackCongr sq.w).inv.app _ ≫
        (quasiCoherentDerivedPullbackCompIso p' h).inv.app _ ≫
        (pullbackQCoh p').map ((adjunctionQCoh h).counit.app L) := by
  have h1 := DCAG.CategoryTheory.BaseChange.homEquiv_symm_map (adjunctionQCoh h)
    (adjunctionQCoh h') (quasiCoherentDerivedPullbackCompIso h' p)
        (quasiCoherentDerivedPullbackCompIso p' h ≪≫ quasiCoherentDerivedPullbackCongr sq.w) L
  rw [Adjunction.homEquiv_counit] at h1
  have h2 := congrArg (fun T ↦ NatTrans.app T L)
    (quasiCoherentDerivedBaseChange_eq_twoSquare p' h' h p
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p) sq.w)
  refine (congrArg (fun k ↦ (pullbackQCoh h').map k ≫ _) h2).trans (h1.trans ?_)
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc]

end DCAG.Duality
