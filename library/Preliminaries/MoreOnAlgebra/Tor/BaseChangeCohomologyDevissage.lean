/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeCohomologyDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.Devissage.CompactGeneratedHomologicalNatTrans
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionLocalizationComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars

@[expose] public noncomputable section

/-!
# The derived base change of a complex over an algebra, as a homological functor

Let `R → A` and `R → R'` be homomorphisms of commutative rings. The affine reduction of
[stacks 0DJ8] reads an object `K` of `D(A)` over `R` and base changes it along `R → R'`; the
functor so obtained,

`RingTheory.TorIndependence.derivedBaseChangeFunctor : D(A) ⥤ D(R')`,

is the one whose cohomology carries the `A ⊗[R] R'`-action of
`RingTheory.TorIndependence.baseChangeCohomology`. This file shows that this cohomology is a
homological functor and that it preserves direct sums.

Note that `derivedBaseChangeFunctor` is *not* extension of scalars along a ring map out of `A`
(such as `A → A ⊗[R] R'`): the two differ exactly by Tor independence. It is the functor of
[stacks 0DJD], whose cohomology statement is
`RingTheory.TorIndependence.baseChangeCohomologyIsoOfFlat`.

## Main results

* `RingTheory.TorIndependence.preservesColimitsOfShape_mapDerivedCategory_restrictScalars`:
  restriction of scalars, read on derived categories, preserves direct sums.

## Implementation notes

The homological statement leaves the model of the derived category free. The direct-sum
statement is pinned to the model `[HasDerivedCategory.{u} (ModuleCat.{u} ·)]`. That is forced and
not a choice: the index type must lie in the universe at which the Grothendieck-abelian structure
of `ModuleCat.{u}` produces coproducts, which is `u`, and at the same time in the universe at
which derived extension of scalars is known to preserve colimits, which is the morphism universe
of the derived category. It is also exactly the model at which the regular module is a compact
generator.

## References

* [The Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [The Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [The Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

open CategoryTheory CategoryTheory.Limits Functor
open CochainComplex.DerivedExtensionScalars

universe u w

namespace RingTheory.TorIndependence

/-! ### Restriction of scalars preserves direct sums on derived categories -/

section RestrictScalars

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **Restriction of scalars, read on derived categories, preserves direct sums.** -/
theorem preservesColimitsOfShape_mapDerivedCategory_restrictScalars (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory := by
  let F := ModuleCat.restrictScalars.{u} (algebraMap R A)
  let : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := ModuleCat.{u} A)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (ModuleCat.{u} A) J
  let : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := ModuleCat.{u} R)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (ModuleCat.{u} R) J
  have hcomp : PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := ModuleCat.{u} A) ⋙ F.mapDerivedCategory) :=
    (preservesColimitsOfShape_iff_of_natIso F.mapDerivedCategoryFactors).2 inferInstance
  exact preservesColimitsOfShape_discrete_of_essSurj_comp
    (DerivedCategory.Q (C := ModuleCat.{u} A)) F.mapDerivedCategory J

end RestrictScalars

end RingTheory.TorIndependence

end
