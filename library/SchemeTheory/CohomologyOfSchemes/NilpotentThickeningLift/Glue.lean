/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NilpotentThickeningLift/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Nilpotent
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.IntersectionGeneration

/-!
# Gluing powers of local lifts of a section

Let `X` be a quasi-separated scheme and `L` an invertible `𝒪_X`-module, trivialized on a finite
affine open cover `U_j` by generators `g_j`, with transition functions `c_{jk}`
(`g_k = c_{jk} g_j` on `U_j ∩ U_k`). Let `f_j ∈ Γ(U_j, 𝒪_X)` be functions such that the
`D(f_j)` are the traces `W ∩ U_j` of one open `W` contained in `U_{j₀}`, and such that each
`f_j - c_{j j₀}^n f_{j₀}` is nilpotent on `U_j ∩ U_{j₀}`. Then a power of the local sections
`f_j g_j^{⊗ n}` glues: there is a global section of a positive tensor power of `L` whose
nonvanishing locus is `W`.

This is the gluing step of the proof of [Stacks, Tag 09MS], for the local lifts of a section on a
closed subscheme with nilpotent ideal and the same underlying space.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.NilpotentThickeningLift

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

variable {X : Scheme.{u}}

/-- Restriction of functions along an inclusion of opens, as a ring homomorphism:
`AlgebraicGeometry.sectionsRestrict`. -/
local notation "rs" => AlgebraicGeometry.sectionsRestrict

end DCAG.NilpotentThickeningLift
