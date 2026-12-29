/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Coherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Affine sections of the completion of a coherent module

Let `X` be a locally Noetherian scheme, `I` a quasi-coherent ideal sheaf and `F` a coherent
`𝒪_X`-module. The completion functor of Stacks 0880 sends `F` to the inverse system
`n ↦ F / I ^ (n+1) F`, and `DCAG.Algebraization.completionProjection` is the canonical map from
`F` onto its `n`-th term. This file computes that map on the sections over an affine open: it is
surjective with kernel `I(U) ^ (n+1) • F(U)`, so the sections of the `n`-th term of the completion
are the honest module quotient `F(U) / I(U) ^ (n+1) F(U)`, compatibly with the transition maps.
Assembling the projections into a cone exhibits the canonical map from `F` to the limit of its
completion.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, and the two
presentations carry separately declared instances, so an instance found for one is not found for
the other. The devices of `DCAG.Algebraization.CompletionFunctor.Basic` are used again here:
every categorical construction is given its category explicitly as `(C := X.Modules)`, the
instances for the scalar action on sections are the `local instance`s of
`Completion.IdealPowerQuasicoherent` and `Completion.Quasicoherent.IdealPowerMultiple`
reactivated rather than restated, and `congrArg` against a stated equality of morphisms replaces
a `rw` whose motive would mix the two presentations.

`completionProjection` is by construction a quotient projection followed by an `eqToHom`, and
`Epi` of that composite is not found by instance search for the same reason: the quotient
projection is typed at `SheafOfModules X.ringCatSheaf` and the `eqToHom` at `X.Modules`. Both
factors are therefore produced separately and `epi_comp` applied by hand.

The kernel computation runs through `cokernel_π_app_eq_zero_iff`, which is proved by evaluating
the cokernel short complex at `U`: evaluation at an open preserves finite limits and zero
morphisms, so the exact sequence `P → F → F / P` stays exact in modules, where exactness is a
statement about elements. The `eqToHom` factor of the projection is substituted away, which turns
it into an identity and so makes it visibly injective on sections. The sections of `I ^ (n+1) F`
over an affine open are `DCAG.Algebraization.idealPowerMultiple_toSubmodule_obj_affine`, and
surjectivity is `DCAG.Algebraization.surjective_app_of_epi_of_isAffineOpen` applied to the
epimorphism.

The module structure on sections comes in several spellings: over `X.ringCatSheaf.obj.obj U` or
over `Γ(X, U)`, and on `M.val.obj U` or on `Γ(M, U)`, with `M` presented either as an
`𝒪_X`-module or as a sheaf of modules. Mathlib declares the instance for one combination, and
instance search does not cross the definitions relating them; the two `local instance`s below
supply the two further combinations this file meets, each with Mathlib's own body, so nothing new
is assumed. `completionQuotientSectionsEquiv` additionally names its linear map at the `Γ(X, U)`
spelling before composing the two isomorphisms, since `LinearEquiv.trans` across two spellings of
one ring asks for a `RingHomCompTriple` that does not exist.

## References

* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-! ### Bridging instances across the two presentations of the category of modules

The scalar action on sections is bridged by the `local instance`s of
`Completion.IdealPowerQuasicoherent` and `Completion.Quasicoherent.IdealPowerMultiple`,
reactivated rather than restated. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι sectionsModuleΓPresheaf

/-- The module structure on `Γ(M, U)` for `M` presented as a sheaf of modules over
`X.ringCatSheaf` rather than as an `𝒪_X`-module.

Mathlib declares it with the `X.Modules` presentation as the binder, and instance search does not
cross the `AlgebraicGeometry.Scheme.Modules` definition; the body is the one Mathlib uses. -/
local instance sectionsModuleΓSheafPresheaf {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) :
    Module Γ(X, U) Γ(M, U) :=
  (M.val.obj (op U)).isModule

/-- The module structure on `M.val.obj (op U)` over `Γ(X, U)`, for `M` presented as a sheaf of
modules over `X.ringCatSheaf`. The companion of the previous instance at the spelling of the
sections which a morphism of sheaves of modules produces. -/
local instance sectionsModuleΓSheafVal {X : Scheme.{u}}
    (M : SheafOfModules.{u} X.ringCatSheaf) (U : X.Opens) :
    Module Γ(X, U) (M.val.obj (op U)) :=
  (M.val.obj (op U)).isModule

end DCAG.Algebraization

end
