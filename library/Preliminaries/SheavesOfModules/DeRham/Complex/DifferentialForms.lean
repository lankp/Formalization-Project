/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Complex/DifferentialForms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.Tags.StacksAttribute

/-!
# Sheaves of relative differential forms and their functoriality

The sheaf of relative differential `n`-forms `Ω^n_{X/S}` of a morphism of schemes `p : X ⟶ S` is
the degree-`n` piece of the exterior algebra of the sheaf of relative differentials `Ω_{X/S}`.
A commutative square

```
X' → X
↓    ↓
S' → S
```

induces the canonical map `f^*Ω_{X/S} ⟶ Ω_{X'/S'}` of Stacks Tag 01UV, and the universal
property of the exterior algebra extends it to a homomorphism of sheaves of graded algebras
`⋀(f^*Ω_{X/S}) ⟶ ⋀(Ω_{X'/S'})`. Composing its degree-`n` component with the comparison
`f^*(⋀^n Ω_{X/S}) ≅ ⋀^n(f^*Ω_{X/S})` of Stacks Tag 01CI gives the canonical map on forms

`f^*Ω^n_{X/S} ⟶ Ω^n_{X'/S'}`.

It is an isomorphism as soon as the canonical map on relative differentials is — which happens
for a cartesian square (Tag 0FL5) and for a square whose horizontal edges are étale
(Tag 0FLV).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorAlgebra` and
  `AlgebraicGeometry.Scheme.Modules.exteriorGenerator`: the exterior algebra of a sheaf of
  modules on a scheme, with its degree-one generator.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isExteriorAlgebra_exteriorAlgebra`: the exterior algebra of
  a sheaf of modules on a scheme has the universal property.

## Implementation notes

The exterior algebra of a sheaf of modules on a scheme is `SheafOfModules.algebras` at the
topology of the scheme's open subsets and its structure sheaf; a sheaf of modules on a scheme is
a sheaf of modules over that sheaf of rings on the nose, so no transport is involved. For the
same reason `AlgebraicGeometry.Scheme.Modules.pullback f` is the pullback functor of the
underlying morphism of ringed spaces, which is the form Tag 01CI is stated in.

The comparison is a homomorphism of graded algebras rather than a family of maps because that is
what its uniqueness is about: it is the unique unital homomorphism extending the canonical map
on relative differentials, by the universal property of `⋀(f^*Ω_{X/S})`.

Invertibility separates cleanly from the construction. The construction needs no hypothesis on
the square beyond commutativity, and invertibility needs only that the canonical map on
relative differentials is invertible —
`SheafOfModules.GradedAlgebra.IsExteriorAlgebra.isIso_desc_app`, plus invertibility of the
comparison of Tag 01CI, which holds always.

## References

* [Stacks Project, Tag 0FL5](https://stacks.math.columbia.edu/tag/0FL5)
* [Stacks Project, Tag 0FLV](https://stacks.math.columbia.edu/tag/0FLV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace SheafOfModules.GradedAlgebra

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The exterior algebra of a sheaf of modules on a scheme, as a sheaf of graded algebras. -/
noncomputable def exteriorAlgebra {X : Scheme.{u}} (F : X.Modules) :
    SheafOfModules.GradedAlgebra.{u, u} (DCAG.RingedSpace.structureRingSheaf X.toRingedSpace) :=
  (SheafOfModules.algebras _ F).exterior

/-- The degree-`n` exterior power `⋀ⁿ F` of a sheaf of modules on a scheme. -/
@[ega "0 4.1.5" "special case"]
noncomputable abbrev exteriorPower {X : Scheme.{u}} (F : X.Modules) (n : ℤ) : X.Modules :=
  (exteriorAlgebra F).piece n

/-- The degree-one generator of the exterior algebra of a sheaf of modules on a scheme. -/
noncomputable def exteriorGenerator {X : Scheme.{u}} (F : X.Modules) :
    F ⟶ (exteriorAlgebra F).piece 1 :=
  (SheafOfModules.algebras _ F).exteriorGenerator

/-- The exterior algebra of a sheaf of modules on a scheme has the universal property of the
exterior algebra: its degree-one generator has square zero, and it is initial among sheaves of
graded algebras with a square-zero degree-one generator. -/
theorem isExteriorAlgebra_exteriorAlgebra {X : Scheme.{u}} (F : X.Modules) :
    (exteriorAlgebra F).IsExteriorAlgebra (exteriorGenerator F) :=
  (SheafOfModules.algebras _ F).exterior_isExteriorAlgebra

end AlgebraicGeometry.Scheme.Modules
