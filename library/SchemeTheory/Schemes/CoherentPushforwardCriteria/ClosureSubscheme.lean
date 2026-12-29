/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/ClosureSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The reduced closure of a point as a scheme

A closed subscheme of a locally Noetherian scheme is again locally Noetherian, and the reduced
closed subscheme supported on the closure of a single point is integral, with that point as its
generic point.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isLocallyNoetherian_subscheme`: a closed subscheme of
  a locally Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure`: the
  reduced closed subscheme supported on the closure of a point is integral.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01OX](https://stacks.math.columbia.edu/tag/01OX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A closed subscheme of a locally Noetherian scheme is locally Noetherian. -/
theorem Scheme.IdealSheafData.isLocallyNoetherian_subscheme {X : Scheme.{u}}
    [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  let C := I.subschemeCover.openCover
  have : ∀ i, IsAffine (C.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (I.subschemeCover.X i)))
  rw [isLocallyNoetherian_iff_of_affine_openCover C]
  intro i
  have : IsNoetherianRing Γ(X, (i : X.affineOpens).1) :=
    IsLocallyNoetherian.component_noetherian ⟨_, (i : X.affineOpens).2⟩
  have : IsNoetherianRing (I.subschemeCover.X i) :=
    Ideal.Quotient.isNoetherianRing (I.ideal (i : X.affineOpens))
  exact isNoetherianRing_of_ringEquiv (I.subschemeCover.X i)
    (Scheme.ΓSpecIso (I.subschemeCover.X i)).commRingCatIsoToRingEquiv.symm

/-- The reduced closed subscheme supported on the closure of a point is integral. -/
@[sga "6 X 1.1.2" "integrality of Z(x)"]
theorem Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure
    {X : Scheme.{u}} (x : X) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({x} : Set X))).subscheme := by
  have hirr : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({x} : Set X))).subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme X _ (by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact isIrreducible_singleton.closure)
  have hred : IsReduced (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({x} : Set X))).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end AlgebraicGeometry
