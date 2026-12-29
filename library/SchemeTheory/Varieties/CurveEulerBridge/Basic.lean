/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveEulerBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import Preliminaries.Tags.StacksAttribute

/-!
# Degree as a difference of Euler characteristics, with no coherence hypothesis

Let `X` be a scheme proper over a field `k`. Then `X` is locally Noetherian, so by
[Stacks, Tag 01XZ] its structure sheaf and every finite locally free sheaf on it are coherent.
Consequently the degree `AlgebraicGeometry.curveDegree` of [Stacks, Tag 0AYR] of a finite locally
free sheaf of constant rank is the difference of Euler characteristics
`AlgebraicGeometry.eulerCharacteristic` ([Stacks, Tag 0BEJ]) with no coherence hypothesis, on the
nose and on each reduced one-dimensional component.

## Main results

* `DCAG.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field`: a
  scheme proper over a field is locally Noetherian.
* `DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit`: on a scheme proper over a field
  the structure sheaf is coherent.
* `DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank`: on a
  scheme proper over a field a finite locally free sheaf of constant rank is coherent.

## Implementation notes

`SheafOfModules.IsFiniteLocallyFree` is written with its universes explicit, as
`SheafOfModules.IsFiniteLocallyFree.{u, u, u}`: elaborated from the module alone its three
universe parameters default to `0`, and the application to `E : X.Modules` is then a universe
mismatch rather than a failed instance search.

`SheafOfModules.IsCoherent` here is the class of Stacks Tag 01BW, the one
`AlgebraicGeometry.eulerCharacteristic` takes and Tag 01XZ produces; it does not unify with
`DCAG.SheafOfModules.IsCoherent`.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

public section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.ComponentDegrees

namespace DCAG.AlgebraicGeometry.CurveEulerBridge

universe u

/-- A scheme proper over a field is locally Noetherian: a proper morphism is locally of finite
type, and the spectrum of a field is locally Noetherian. -/
theorem isLocallyNoetherian_of_isProper_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

/-- **The structure sheaf of a scheme proper over a field is coherent.** -/
theorem isCoherent_unit (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] :
    (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isProper_over_field k f
  CoherentKernel.structureSheaf_isCoherent X

/-- **A finite locally free sheaf of constant rank on a scheme proper over a field is
coherent.** -/
theorem isCoherent_of_isFiniteLocallyFreeOfRank (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (E : X.Modules) (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank] : E.IsCoherent :=
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isProper_over_field k f
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E rank
  CoherentKernel.isCoherent_of_isFiniteLocallyFree X E

end DCAG.AlgebraicGeometry.CurveEulerBridge
