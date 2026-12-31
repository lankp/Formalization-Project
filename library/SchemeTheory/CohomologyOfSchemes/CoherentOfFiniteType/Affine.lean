/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Restriction of modules along an isomorphism of schemes

## Main definitions

* `DCAG.AlgebraicGeometry.CoherentOfFiniteType.restrictEquivOfIso`: restriction of modules along an
  isomorphism of schemes, as an equivalence of categories.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace SheafOfModules
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentOfFiniteType

/-- Restriction of modules along an isomorphism of schemes is an equivalence. -/
noncomputable def restrictEquivOfIso {Y Z : Scheme.{u}} (e : Y ≅ Z) : Y.Modules ≌ Z.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.restrictFunctor e.inv)
    (Scheme.Modules.restrictFunctor e.hom)
    ((Scheme.Modules.restrictFunctorId (X := Y)).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id.symm ≪≫
      Scheme.Modules.restrictFunctorComp e.hom e.inv)
    ((Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫
      Scheme.Modules.restrictFunctorId (X := Z))

end DCAG.AlgebraicGeometry.CoherentOfFiniteType

end
