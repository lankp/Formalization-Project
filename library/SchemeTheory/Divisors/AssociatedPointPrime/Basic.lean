/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AssociatedPointPrime/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Sober
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Associated points against associated primes

Let `X` be a locally Noetherian scheme, `F` a quasi-coherent `𝒪_X`-module, `U` an affine open of
`X` and `x ∈ U`. Writing `A = Γ(X, U)` and `M = Γ(F, U)`, the point `x` of `U` corresponds to a
prime `p ⊆ A`. This file proves that `x` is an associated point of `F` exactly when `p` is an
associated prime of the `A`-module `M`. Equivalently, under the identification of `U` with
`Spec A`, the associated points of `F` lying in `U` are exactly the associated primes of
`Γ(F, U)`: the *spectrum characterisation* of associated points.

## Imported machinery

The stalk-side machinery this file runs on is not declared here: the `Γ(X, U)`-module structure
on the stalk `F_x`, the germ at `x` as a `Γ(X, U)`-linear map `Γ(F, U) → F_x`, and the
presentation of the stalk as a localization of `Γ(F, U)` are
`DCAG.ModuleStalkSpecialization.sectionsStalkModule`,
`DCAG.ModuleStalkSpecialization.germₗ` and
`DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ` of
`SchemeTheory.Schemes.Points.ModuleStalkSpecialization`. The first three are
re-exported into this namespace, so the bare names stay available to the files that open it.

## Route

The direction "associated prime of the sections ⟹ associated point" is the argument already
carried out inside `DCAG.AlgebraicGeometry.AssociatedPointsMono.injective_app_of_isAffineOpen`,
factored out here: an element of `Γ(F, U)` whose annihilator is the prime of `x` has, by
`colon_germ_eq`, a germ at `x` whose annihilator is the maximal ideal of `𝒪_{X,x}`. Noetherianity
of `Γ(X, U)` is used only to strip the radical from Mathlib's definition of an associated prime.

The converse is not an element chase: the annihilator in `Γ(X, U)` of a section produced from an
element of the stalk is in general only *saturated* to the prime of `x`, not equal to it, so a
different element of `Γ(F, U)` has to be produced. The correct tool is the behaviour of associated
primes under localization, which Mathlib has as
`Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule`
(Stacks tag 0310) over a Noetherian ring. Applying it needs the stalk to be presented as a
localized module, which is `DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`; that file
checks the three conditions and needs no Noetherian hypothesis.

## Implementation notes

Neither `Module (X.presheaf.stalk x) (F.presheaf.stalk x)` nor the `Γ(X, U)`-module structure
obtained from it by restriction of scalars is found by instance search, because the latter cannot
unfold `AlgebraicGeometry.Scheme.Modules.presheaf`. They are supplied as the definitions
`DCAG.AlgebraicGeometry.AssociatedPointsMono.stalkModule` and
`DCAG.ModuleStalkSpecialization.sectionsStalkModule`, to be introduced with `let`. For the same
reason the two scalar actions on the stalk have to be related by the explicit lemma
`smul_stalk_eq` rather than by `rfl` inside an elaboration problem.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 0310](https://stacks.math.columbia.edu/tag/0310)
* [Stacks Project, Tag 05AK](https://stacks.math.columbia.edu/tag/05AK)
* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.AssociatedPointsMono
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.AssociatedPointPrime

variable {X : Scheme.{u}}

/-! ### The stalk as a module over the sections of the structure sheaf -/

-- The module structure on the stalk, the linear germ map and the localization statement were
-- duplicated here; the surviving copies are in
-- `SchemeTheory.Schemes.Points.ModuleStalkSpecialization` (namespace
-- `DCAG.ModuleStalkSpecialization`), which holds the better-factored proofs. Old -> new:
--   `sectionsStalkModule`     -> `DCAG.ModuleStalkSpecialization.sectionsStalkModule`
--   `germ_smul_eq`            -> `DCAG.ModuleStalkSpecialization.germ_smul`
--   `germₗ`                   -> `DCAG.ModuleStalkSpecialization.germₗ`
--   `isScalarTower_stalk`     -> `DCAG.ModuleStalkSpecialization.isScalarTower_sectionsStalk`
--   `isLocalizedModule_germₗ` -> `DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`
-- `germₗ_apply`, `germ_restrict`, `germ_restrict_ring` and `germ_smul_restrict` had no
-- counterpart in that file and no user outside the deleted `isLocalizedModule_germₗ` proof, so
-- they went with it.

export DCAG.ModuleStalkSpecialization (sectionsStalkModule germₗ isLocalizedModule_germₗ)

/-- The action of `Γ(X, U)` on a stalk is the action of `𝒪_{X,x}` through the germ map. -/
theorem smul_stalk_eq (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) (r : Γ(X, U))
    (z : F.presheaf.stalk x) :
    letI := stalkModule F x
    letI := sectionsStalkModule F hx
    r • z = (X.presheaf.germ U x hx) r • z := rfl

end DCAG.AlgebraicGeometry.AssociatedPointPrime

end
