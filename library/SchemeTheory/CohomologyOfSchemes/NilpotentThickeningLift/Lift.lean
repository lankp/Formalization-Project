/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NilpotentThickeningLift/Lift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.NilpotentThickeningLift.Glue
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Lifting a power of a section across a surjective closed immersion

Let `i : Z ⟶ X` be a closed immersion which is surjective on points, with `X` quasi-separated,
and let `L` be an invertible `𝒪_X`-module. For a global section `t` of `(i^* L)^{⊗ n}`, `n ≥ 1`,
whose nonvanishing locus lies over an affine open of `X` on which `L` is trivial, there is a
global section `s` of a positive tensor power of `L` with `i⁻¹(X_s) = Z_t`.

The section is built in charts. On an affine open `U_j` trivializing `L` by `g_j`, the section
`t` is `τ_j (i^* g_j)^{⊗ n}`; lifting `τ_j` to `f_j ∈ Γ(U_j, 𝒪_X)` gives local lifts whose
differences `f_j - c_{jk}^n f_k` vanish on `Z`, hence are nilpotent because `i` is onto. The
gluing of `DCAG.NilpotentThickeningLift.exists_sections_nonvanishingOpen_eq` then produces `s`.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace RingedSpaceModuleAdjunction

universe u

namespace DCAG.NilpotentThickeningLift

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

local notation "rs" => AlgebraicGeometry.sectionsRestrict

end DCAG.NilpotentThickeningLift
