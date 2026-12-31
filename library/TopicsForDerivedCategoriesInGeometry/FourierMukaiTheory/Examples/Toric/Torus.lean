/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Covering
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization
import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# A torus as a toric variety

The split torus with character lattice `M` is a toric variety for the action on itself by
translation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

attribute [local instance] ModObj.regular

instance isSplitTorus_splitTorus : IsSplitTorus k (splitTorus k M) :=
  ⟨M, _, ‹_›, ‹_›, Iso.refl _, inferInstanceAs (IsMonHom (𝟙 _))⟩

/-- The split torus is a toric variety for the translation on itself. -/
theorem isToricVariety_id : IsToricVariety (𝟙 (splitTorus k M)) := by
  have := AddMonoidAlgebra.isDomain k M
  have := AddMonoidAlgebra.uniqueFactorizationMonoid k M
  have h1 : IsNormal (Spec (.of (AddMonoidAlgebra k M))) := by
    exact isNormal_spec_iff.2 (IsNormalRing.of_isIntegrallyClosed _)
  exact
    { toIsIntegral := inferInstanceAs (IsIntegral (Spec (.of (AddMonoidAlgebra k M))))
      toIsSeparated := inferInstanceAs (IsSeparated (Spec.map _))
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstanceAs (QuasiCompact (Spec.map _))
      toIsNormal := h1
      toIsOpenImmersion := inferInstanceAs (IsOpenImmersion (𝟙 _))
      mul_comp := by
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        rfl }

end DCAG.Toric
