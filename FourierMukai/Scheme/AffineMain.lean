/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Scheme.Affine
import FourierMukai.Scheme.PerfectRing
import FourierMukai.Scheme.Inputs
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# The ring object and the standard `t`-structure of `D(A-Mod)`

The ring object `A[0]` lies in `D(A-Mod)^{≤0}` for the standard `t`-structure
(`ringObject_mem_standard_le_zero`), and has no nonzero map to an object of `D(A-Mod)^{≤-1}`
(`ringObject_hom_zero_of_standard_le_neg_one`).
-/

@[expose] public section

namespace RelativeFM

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u uZ uU

noncomputable section

attribute [local instance] HasDerivedCategory.standard

end

end RelativeFM

namespace RelativeFM

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

end

end RelativeFM

namespace RelativeFM

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The regular module in cohomological degree zero belongs to the standard
aisle `D(A-Mod)^{≤0}`.  Proved from Mathlib's single-complex `t`-structure
instances. -/
theorem ringObject_mem_standard_le_zero (A : Type u) [CommRing A] :
    (AffineD.standardTStructure A).le 0 (ringObject A) := by
  change DerivedCategory.TStructure.t.le 0 (ringObject A)
  unfold ringObject
  rw [DerivedCategory.TStructure.t.le_iff_isLE]
  infer_instance

/-- Projective-source vanishing against the strictly negative standard aisle:
every map `A[0] ⟶ Y` is zero when `Y ∈ D(A-Mod)^{≤-1}`.  This is an elementary
module-complex proof, not an external approximation or compactness input. -/
theorem ringObject_hom_zero_of_standard_le_neg_one
    (A : Type u) [CommRing A] {Y : AffineD A}
    (hY : (AffineD.standardTStructure A).le (-1) Y)
    (f : ringObject A ⟶ Y) : f = 0 := by
  change DerivedCategory.TStructure.t.le (-1) Y at hY
  let _ : Y.IsLE (-1) :=
    (DerivedCategory.TStructure.t.le_iff_isLE Y (-1)).mp hY
  obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE Y (-1)
  let _ : K.IsStrictlyLE (-1) := hK
  have hf : f ≫ e.hom = 0 :=
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective
      (P := ModuleCat.of A A) (L := K) (i := 0) (f ≫ e.hom) (-1) (by omega)
  rw [← cancel_mono e.hom, hf, Limits.zero_comp]

end

end RelativeFM
