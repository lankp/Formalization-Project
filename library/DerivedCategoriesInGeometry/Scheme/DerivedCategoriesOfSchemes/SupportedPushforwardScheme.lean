/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/SupportedPushforwardScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedPushforward

/-!
# Closed support is preserved by derived direct image from an open subscheme

Let `X` be a scheme, `U ⊆ X` an open subscheme, `j : U ⟶ X` the inclusion and `T ⊆ X` a closed
subset.  If every cohomology sheaf of an object `E` of `D(𝒪_U)` is supported on the preimage of `T`
in `U`, then every cohomology sheaf of `Rj_*E` is supported on `T`.  See also [Stacks, Tag 08DF],
where `T ⊆ U`.

## Main results

* `DCAG.DerivedQCoh.cohomologySupportedOn_derivedPushforward_scheme`: the statement above.

## References

* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
-/

-- The locally small models of `D(R)` for sheaves of modules on a small site and of `D(𝒪_X)`, which
-- are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry
open DCAG.Topology (openSubspace)
open CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules

universe u

namespace DCAG.DerivedQCoh

/-- **Closed support is preserved by derived direct image from an open subscheme.** Let `U` be an
open subscheme of a scheme `X`, let `T ⊆ X` be closed, and let `E` be an object of `D(𝒪_U)` whose
cohomology sheaves all have vanishing stalks outside the preimage of `T` in `U`. Then every
cohomology sheaf of `Rj_*E` has vanishing stalks outside `T`. -/
theorem cohomologySupportedOn_derivedPushforward_scheme (X : Scheme.{u}) :
    ∀ (U : X.Opens) (T : Set X), IsClosed T →
      ∀ E : DerivedCategory (SheafOfModules.{u} U.toScheme.ringCatSheaf),
        CohomologySupportedOn (resRing U X.ringCatSheaf) (Subtype.val ⁻¹' T) E →
          CohomologySupportedOn X.ringCatSheaf T
            ((DCAG.Duality.derivedPushforward U.ι).obj E) := by
  intro U T hT E hE
  have hadd : (jPush U (structureSheafRing X.toRingedSpace)).Additive :=
    inferInstance
  have hRj : (DCAG.Duality.derivedPushforward U.ι).IsRightDerivedFunctor
      ((DCAG.Duality.homotopyPushforward U.ι).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)) := inferInstance
  exact cohomologySupportedOn_derivedPushforward_of_isClosed X.toRingedSpace U T hT
    (hjPush := hadd)
    (Rj := DCAG.Duality.derivedPushforward U.ι)
    (αj := (DCAG.Duality.homotopyPushforward U.ι).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)))
    (hRj := hRj) (E := E) (hE := hE)

end DCAG.DerivedQCoh

end
