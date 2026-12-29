/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/FpqcEffectiveUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.ZariskiTransitionExists
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Effective fpqc descent of quasi-coherent modules

Every quasi-coherent descent datum for an fpqc covering family of an arbitrary scheme is effective,
at an arbitrary index universe. Together with full faithfulness of the canonical descent functor,
`AlgebraicGeometry.nonempty_fullyFaithful_canonicalDescentFunctor'`, this makes that functor an
equivalence of categories.

## Main results

* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`: every quasi-coherent
  descent datum for an fpqc covering family is effective.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.QuasicoherentDescentData

/-- Every quasi-coherent descent datum for an fpqc covering family of an arbitrary scheme is
effective, at an arbitrary index universe. -/
@[stacks 023T "effectivity, arbitrary fpqc covering family",
  stacks 03O8 "effectivity of all quasi-coherent descent data for an fpqc covering",
  sga "1 VIII 1.1" "effectivity", sga "4½ Arcata 1.4" "fpqc qcoh case"]
theorem isEffective_fpqcPrecoverage {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S) (D : QuasicoherentDescentData 𝒰.f) :
    D.IsEffective :=
  isEffective_fpqcPrecoverage_of_zariskiDatum zariskiDescentDatumOverAffineCover 𝒰 h𝒰 D

end AlgebraicGeometry.QuasicoherentDescentData

end
