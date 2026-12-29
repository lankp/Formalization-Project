/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdealPowerSubmoduleArtinRees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.Schemes.Duality.SheafSubquotient

/-!
# Ideal-power multiples of a submodule, and Artin-Rees for them

For a quasi-coherent sheaf of ideals `𝓘` on a scheme `X` and a submodule `N` of an `𝒪_X`-module
`L`, the submodule `𝓘 ^ n N` of `L` is the image of `𝓘 ^ n` applied to `N`. Its sections over an
affine open are `𝓘(U) ^ n N(U)` when `N` is quasi-coherent. The Artin-Rees theorem for coherent
sheaves then takes the form of a containment of submodules of `L`: for one constant `c` and all
`n ≥ c`,

`𝓘 ^ n L ⊓ N ≤ 𝓘 ^ (n - c) N`.

An epimorphism of quasi-coherent modules carries `𝓘 ^ n` of its source onto `𝓘 ^ n` of its target,
and a map of subquotients of `L` is a monomorphism as soon as the subobject downstairs is cut out
of the one upstairs.

## Implementation notes

The scalars on `Γ(M, U)` are declared over `X.ringCatSheaf.obj.obj (op U)`, which instance search
does not recognise as `Γ(X, U)` across the `TopCat.Sheaf` definition. `secs` and `secMap` are those
same data ascribed at the `Γ(X, U)` spelling, which is the one the Artin-Rees statement and the
`Submodule` API are phrased in; each identity below is stated in the spelling of its own goal and
discharged by `exact`, since `rw` works at a transparency that does not see through
`AlgebraicGeometry.Scheme.Modules`.

## References

* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Sections with scalars read on the scheme -/

/-- The module structure of `Γ(M, U)` over `Γ(X, U)`. The scalars on `Γ(M, U)` are declared over
`X.ringCatSheaf.obj.obj (op U)`, which instance search does not recognise as `Γ(X, U)` across the
`TopCat.Sheaf` definition; this is that same module structure at the `Γ(X, U)` spelling. -/
local instance sectionsModuleΓSheaf (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) :
    Module Γ(X, U) Γ(M, U) := (M.val.obj (op U)).isModule

end AlgebraicGeometry

end
