/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategoryHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Preliminaries.CohomologyOfSheaves.InternalHom.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# Derived morphisms out of the internal Hom complex into a K-injective complex

Let `(X, O_X)` be a ringed space, let `L` be a complex of `O_X`-modules and let `I` be a
*K-injective* complex of `O_X`-modules. For an open `U ⊆ X`, the degree-zero cohomology of the
complex of sections over `U` of the internal Hom complex `SheafHom^•(L, I)` is the group of
morphisms `L|_U ⟶ I|_U` in the derived category of `O_U`-modules:
`H^0(Γ(U, SheafHom^•(L, I))) = Hom_{D(O_U)}(L|_U, I|_U)`.

This is [Stacks, Tag 0A8R]. By [Stacks, Tag 0A8L] the left-hand side is the group of morphisms
`L|_U ⟶ I|_U` in the *homotopy* category, and localization at the quasi-isomorphisms is
bijective on morphisms into a K-injective complex, which is the second half of the proof. The
restriction `j^* I` of a K-injective complex to an open subspace is again K-injective by
[Stacks, Tag 08BS], and a shift of a K-injective complex is K-injective, which is what makes
that second half applicable.

## Implementation notes

The internal Hom complex enters as an arbitrary realization
`H : DCAG.SheafOfModules.SheafHomComplex Rc L I`, so the left-hand side is literally the
degree-zero cohomology of its sections.

On the right-hand side `L|_U` and `I|_U` are modelled on the *open subspace* `U`, by
`ExtensionByZeroModules.jStar` over the restricted sheaf of rings
`ExtensionByZeroModules.resRing`, and not on the slice site `Opens X / U` which the section
data of the internal Hom complex uses. The two models are identified by Mathlib's equivalence
`Opens.sheafOfModulesEquivOver`, and transporting along it is one of the two steps of the
composite. The objects of the derived category representing the restrictions are then taken as
*parameters* `LU`, `MU` together with isomorphisms `eL`, `eM` from the localized restricted
complexes, so that the statement applies to any chosen representatives instead of fixing one.

## References

* [Stacks Project, Tag 0A8R](https://stacks.math.columbia.edu/tag/0A8R)
* [Stacks Project, Tag 0A8L](https://stacks.math.columbia.edu/tag/0A8L)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ExtensionByZeroModules

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

/-- Mathlib's equivalence between modules on the slice site over `U` and modules on the open
subspace `U` is additive: it is the identity on the underlying maps of sheaves. -/
instance sheafOfModulesEquivOver_functor_additive {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    (U.sheafOfModulesEquivOver O).functor.Additive :=
  ⟨fun {_ _} _ _ => rfl⟩

end DCAG.SheafOfModules
