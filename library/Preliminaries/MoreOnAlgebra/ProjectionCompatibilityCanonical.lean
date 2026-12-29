/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ProjectionCompatibilityCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ComparisonSquare
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# The projection-formula compatibility at the canonical models, and a witness for it

`Dualizing.ProjectionFormulaCompatibility` is the one obligation on which
`StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.ProjectionCompatibility` makes Stacks 0BZP
and both cases of Stacks 0BZM depend. It is stated at an *arbitrary* pair of models `Ff`, `Fi` of
derived extension of scalars along `R → A` and along `R' → A ⊗_R R'`, together with the two
morphisms exhibiting their universal properties.

* The obligation at the *canonical* models — the ones
  `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars` chooses — is given a name,
  and the three statements of
  `StacksFrontier.RingTheory.Dualizing.BaseChangeComparison.ProjectionCompatibility` are restated at
  it, with the hypotheses of Stacks 0BZM and Stacks 0BZP plus the named obligation.
* The obligation holds at every object whose derived base change is zero, for every
  Tor-independent square and at every pair of models.

## Implementation notes

The witness is proved from `CategoryTheory.Limits.IsZero.eq_of_tgt`: both sides of the obligation
are morphisms *into* the derived base change of the object, so they agree as soon as that object
is zero.

`Dualizing.ProjectionFormulaCompatibilityCanonical` applies
`Dualizing.ProjectionFormulaCompatibility` with its two `IsLeftDerivedFunctor` arguments passed
explicitly, as the fields of the chosen models, rather than left to instance synthesis: the
comparison morphisms, as structure fields, are typed with
`CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral`, which is only
definitionally equal to the composite the obligation expects.

Finite Tor dimension is read at the module universe the three rings force, exactly as in
`Dualizing.isIso_derivedHomBaseChange_app_of_finiteTorDimension_of_projectionFormulaCompatibility`.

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

end
