/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianDerivedBaseChangeIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangePasting
public import Preliminaries.DerivedCategories.DerivedCategory.ExactCompositionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison

/-!
# The identity law for the derived base change map

`DCAG.Cohomology.BaseChange.derived` descends a comparison `τ : F ⋙ G ⟶ G' ⋙ F'` of
underived composites to the bounded below right derived functors. For a commutative square

```
A --V--> A
|P        |P
v         v
B --U--> B
```

with `U` exact, whose horizontal legs are isomorphic to the identity, `cU : U ≅ 𝟭 ℬ` and
`cV : V ≅ 𝟭 𝒜`, and whose comparison `τ` is the one those isomorphisms force at each object of
`𝒜`, the derived comparison is the one `R(U) ≅ 𝟭` and `R(V) ≅ 𝟭` force.

## Main results

* `DCAG.Cohomology.BaseChange.mate_app`: the components of `DCAG.Cohomology.BaseChange.mate`.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### The underived identity law for a mate -/

section MateId

variable {A B : Type*} [Category* A] [Category* B]

/-- The components of `DCAG.Cohomology.BaseChange.mate`: the unit of the second adjunction,
then the given comparison, then the counit of the first. -/
theorem mate_app {C D : Type*} [Category* C] [Category* D] {G : B ⥤ D} {P : D ⥤ B}
    (adj : G ⊣ P) {G' : A ⥤ C} {P' : C ⥤ A} (adj' : G' ⊣ P') (F : A ⥤ B) (F' : C ⥤ D)
    (e : P' ⋙ F ≅ F' ⋙ P) (X : A) :
    (mate adj adj' F F' e).app X =
      G.map (F.map (adj'.unit.app X)) ≫ G.map (e.hom.app (G'.obj X)) ≫
        adj.counit.app (F'.obj (G'.obj X)) := by
  simp [mate, Functor.associator, Functor.rightUnitor]

end MateId

end DCAG.Cohomology.BaseChange

end
