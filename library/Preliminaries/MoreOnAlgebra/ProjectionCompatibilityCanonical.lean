/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ProjectionCompatibilityCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.BaseChangeComparison

/-!
# Canonical models of derived extension of scalars along a base change

The canonical models of derived extension of scalars along `R → A` and along `R' → A ⊗_R R'`, for
modules in any universe.

## References

* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
* [Stacks Project, Tag 0BZP](https://stacks.math.columbia.edu/tag/0BZP)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp v uM

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

/-- The canonical model of unbounded derived extension of scalars along `R → A`, with the module
universe left free. -/
noncomputable def canonicalExtensionModel (R : Type uR) (A : Type uA) [CommRing R] [CommRing A]
    [Algebra R A] :
    TotalDerivedExtensionScalars.{uR, uM, uA, max uM uR uA + 1, max uM uR uA + 1}
      (algebraMap R A) :=
  totalDerivedExtensionScalars.{uR, uA, uM, _, _} (algebraMap R A)

/-- The canonical model of unbounded derived extension of scalars along `R' → A ⊗_R R'`, with the
module universe left free. -/
noncomputable def canonicalExtensionModelIncludeRight (R : Type uR) (A : Type uA)
    (R' : Type uRp) [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R'] :
    TotalDerivedExtensionScalars.{uRp, uM, max uA uRp, max uM uA uRp + 1, max uM uA uRp + 1}
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom :=
  totalDerivedExtensionScalars.{uRp, max uA uRp, uM, _, _} _

end Dualizing
