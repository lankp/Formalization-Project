/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse

/-!
# The comparison of Stacks 0BZE on K-flat complexes

Let `f : R → A` be a homomorphism of commutative rings. Stacks 0BZE asserts, for `A` perfect as
an `R`-module, that derived coextension of scalars `RHom_R(A, -) : D(R) ⥤ D(A)` of Stacks 0A70 is
isomorphic to the derived tensor product `- ⊗ᴸ_R RHom_R(A, R)` of Stacks 06Y6. This file
constructs the comparison morphism between the two functors on the K-flat complexes, proves it
natural in chain maps between them, and reduces the assertion to the invertibility of that one
morphism.

The comparison is built without any K-injective resolution and without a chain-level tensor--Hom
map. For a K-flat complex `K`, tensoring with `K` preserves quasi-isomorphisms, so the derived
counit `RHom_R(A, R) ⟶ R` of Stacks 0A70 may be tensored with `K` by writing it as a chain-level
right fraction and tensoring numerator and denominator; the resulting map
`Tot(K ⊗_R res RHom_R(A, R)) ⟶ K` in `D(R)` is `DCAG.TrivialDuality.tensorCounit`. Composed with the
three
structural comparisons of the derived change-of-rings bundle it gives
`DCAG.TrivialDuality.restrictedComparison`, a map out of the restriction to `R` of `K ⊗ᴸ_R RHom_R(A,
R)`,
and its transpose under the adjunction of Stacks 0A70 is `DCAG.TrivialDuality.comparison`, a
morphism in
`D(A)`.

## Implementation notes

The descent from the K-flat complexes to all of `D(R)` is
`ModuleSystemRlimTensor.natIsoOfResolutions`: the K-flat complexes resolve every cochain complex
and `DerivedCategory.Q` is a localization with a calculus of fractions, so a family of
isomorphisms on a resolving class that is natural in chain maps between its members determines an
isomorphism of functors.

Invertibility of `DCAG.TrivialDuality.comparison`, the hypothesis of
`DCAG.TrivialDuality.card_of_isIso_comparison`, is not proved here. By
`DCAG.TrivialDuality.isIso_comparison_of_restrictScalars` and
`DCAG.TrivialDuality.restrictScalars_comparison_comp_counit` that invertibility is a statement in
`D(R)`
about `DCAG.TrivialDuality.restrictedComparison`, where
`Dualizing.derivedHomRestrictScalarsInternalHomIsoCanonical` identifies the restriction of
derived coextension with the derived internal Hom out of the algebra, and the perfectness
hypothesis is meant to enter through the derived tensor--Hom diagonal of Stacks 0ATK.

Note also that the perfectness hypothesis of the statement below lives at module universe `u`,
the ring's own, whereas the two functors it compares live at module universe `max v u`; a
universe transport of perfectness is therefore part of any proof that uses it.

## References

* [The Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [The Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [The Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [The Stacks Project, Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.TrivialDuality

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The object `R₀` of `D(R)`: the free module of rank one on the lifted carrier, in degree
zero. -/
def unitObject (R : Type u) [CommRing R] : DerivedCategory (ModuleCat.{max v u} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
    (ModuleCat.of R (ULift.{max v u} R))

end DCAG.TrivialDuality
end
