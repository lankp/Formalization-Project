/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/DerivedTwistHypercohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.GlobalDerivedHomOnASpace
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.TwistHomology

/-!
# The derived twist by an invertible module

Let `X` be a scheme and `L` an invertible `𝒪_X`-module.  Then `K ⊗^𝐋 L[0]` is the class of the
complex `p ↦ K^p ⊗ L`, for every complex `K`.

## Main definitions

* `DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIsoStandard`: this isomorphism.

## Implementation notes

The derived category is the standard localization, as in the theory of hypercohomology.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06YU, 0BQR
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Ample
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.AmpleNonvanishing

attribute [local instance 10000] HasDerivedCategory.standard

/-- The isomorphism `K ⊗^𝐋 L[0] ≅ (p ↦ K^p ⊗ L)` in the derived category, for an invertible module
`L`. -/
def derivedTensorSingleInvertibleTermwiseIsoStandard (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] (K : DCAG.Duality.TensorComplex X) :
    (((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor.obj
          (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj
          ((HomologicalComplex.single (DCAG.DerivedTensor.RingedSite.Modules X.sheaf)
            (ComplexShape.up ℤ) 0).obj L))) ≅
      DerivedCategory.Q.obj (termwiseTwist X L K) :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparisonRight K _
      (kFlat_single_of_isInvertibleModule X L) ≪≫
    DerivedCategory.Q.mapIso (totalTensorSingleTermwiseIso X L K)

end DCAG.AmpleNonvanishing
