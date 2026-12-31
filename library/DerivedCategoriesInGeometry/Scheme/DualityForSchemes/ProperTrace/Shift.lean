/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs

/-!
# The trace of a morphism and shifts

## Main results

* `DCAG.Duality.exists_iso_properShriek_shift`: $(h^!K)[n] \cong h^!(K[n])$, compatible with the
  traces.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] (f : X ⟶ Y)

/-- Both $(f^!K)[n]$ with $\operatorname{Tr}_{f, K}[n]$ and $f^!(K[n])$ with
$\operatorname{Tr}_{f, K[n]}$ represent the functor $L \mapsto
\operatorname{Hom}(\mathbf{R}f_*L, K[n])$: there is an isomorphism $(f^!K)[n] \cong f^!(K[n])$ which
is compatible with these traces. -/
theorem exists_iso_properShriek_shift (K : quasiCoherentDerivedCategory Y) (n : ℤ) :
    ∃ e : ((properShriek f).obj K)⟦n⟧ ≅ (properShriek f).obj (K⟦n⟧),
      ((pushforwardQCoh f).commShiftIso n).hom.app _ ≫ ((qcqsTrace f).app K)⟦n⟧' =
        (pushforwardQCoh f).map e.hom ≫ (qcqsTrace f).app (K⟦n⟧) := by
  let adj := twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
  let : (properShriek f).CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  refine ⟨(((properShriek f).commShiftIso n).app K).symm, ?_⟩
  have h1 := NatTrans.shift_app_comm adj.counit n K
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc, Functor.commShiftIso_id_hom_app] at h1
  have h2 := h1.trans (Category.comp_id _)
  have h3 : (pushforwardQCoh f).map (((properShriek f).commShiftIso n).inv.app K) ≫
      (pushforwardQCoh f).map (((properShriek f).commShiftIso n).hom.app K) = 𝟙 _ :=
    ((pushforwardQCoh f).map_comp _ _).symm.trans
      ((congrArg _ (((properShriek f).commShiftIso n).inv_hom_id_app K)).trans
        (CategoryTheory.Functor.map_id _ _))
  exact ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) h3.symm).trans (Category.assoc _ _ _))).trans
    (congrArg ((pushforwardQCoh f).map (((properShriek f).commShiftIso n).inv.app K) ≫ ·) h2)

end DCAG.Duality
