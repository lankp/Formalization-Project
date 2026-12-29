/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ZeroCycleDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.Topology.LocallyFinite
import Preliminaries.Topology.Dimension.Codimension
import Preliminaries.Topology.Dimension.SpecializingSurjection
import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.CohenMacaulayBase
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap

/-!
# The degree of a zero cycle

Let `(S, δ)` be a base situation for Chow homology whose dimension function vanishes
identically — the case of interest being `S = Spec(k)` for a field `k`, where `δ = 0` is the
only possibility. Then `S` carries no integral closed subscheme of delta-dimension one, so no
zero cycle on `S` is rationally equivalent to zero and `A_0(S) = Z_0(S)`. If moreover `S` has a
single point, a zero cycle on `S` is just an integer, and `A_0(S) ≅ ℤ`.

For `p : X ⟶ S` proper, the *degree* of a zero cycle on `X` is its proper pushforward to `S`
read through that identification. At the level of cycles this is `DCAG.Chow.cycleDegree`: the
coefficient at the point of `S` of the pushforward cycle.

## Implementation notes

The base is a `DCAG.Chow.ChowSituation` whose dimension function vanishes, with a chosen point,
rather than literally `Spec(k)`; for a field `k` it is `DCAG.Chow.fieldChowSituation k`, whose
base scheme is `Spec(k)` definitionally.

## References

* [Stacks Project, Tag 0AZ0](https://stacks.math.columbia.edu/tag/0AZ0)
* [Stacks Project, Tag 0AZ1](https://stacks.math.columbia.edu/tag/0AZ1)
* [Stacks Project, Tag 02QM](https://stacks.math.columbia.edu/tag/02QM)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
* [Stacks Project, Tag 02RW](https://stacks.math.columbia.edu/tag/02RW)
* [Stacks Project, Tag 02S2](https://stacks.math.columbia.edu/tag/02S2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The base situation of a field -/

/-- The base scheme of the base situation of a field is the spectrum of that field. -/
@[simp]
theorem fieldChowSituation_S (k : Type u) [Field k] :
    (fieldChowSituation k).S = AlgebraicGeometry.Spec (.of k) :=
  rfl

/-- The base scheme of the base situation of a field has at most one point. -/
instance (k : Type u) [Field k] : Subsingleton (fieldChowSituation k).S :=
  inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))

/-- The base scheme of the base situation of a field has a point. -/
instance (k : Type u) [Field k] : Nonempty (fieldChowSituation k).S :=
  inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))

end DCAG.Chow

end
