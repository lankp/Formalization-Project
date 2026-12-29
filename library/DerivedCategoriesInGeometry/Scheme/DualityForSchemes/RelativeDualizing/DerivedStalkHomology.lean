/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DerivedStalkHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction

/-!
# Stalks of the cohomology sheaves of a dualizing complex

Let `X` be a locally Noetherian scheme and `K` a dualizing complex on `X` with associated dimension
function `δ` ([Stacks, Tag 0AWF], `DCAG.Duality.associatedShiftFunction`). The derived stalk
`ω^•_{X,x}` of `K` at `x`, shifted by `-δ(x)`, is a normalized dualizing complex over `𝒪_{X,x}`,
and since taking stalks is exact the stalk at `x` of the cohomology sheaf `H^i(K)` is
`H^i(ω^•_{X,x}) = H^{i + δ(x)}(ω^•_{X,x}⟦-δ(x)⟧)`. The bounds of [Stacks, Tag 0A7U] for a
normalized dualizing complex over a local ring of dimension `d` then say that this stalk vanishes
for `i + δ(x) < -d`, and that for `i + δ(x) = -d` it is the canonical module of `𝒪_{X,x}`. This
file records these facts, together with two comparisons for stalks of sheaves of modules on a
scheme.

## Main results

* `DCAG.Duality.stalkHomologyIso` — the stalk of `H^i(K)` is the cohomology of the derived stalk
  of any complex representing `K`.

## Implementation notes

The stalk functor `DCAG.Duality.modulesStalkFunctor` is exact
(`DCAG.Duality.modulesStalkFunctor_preservesFiniteLimits` and its colimit companion), so it
preserves homology, and the comparison of `DCAG.Duality.stalkHomologyIso` is the one of
`CategoryTheory.ShortComplex.mapHomologyIso`, read through `DerivedCategory.homologyFunctorFactors`
on both sides. The two module structures on a stalk have the same underlying abelian group, the
colimit of the sections, and are characterised by the action of sections on germs
(`DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul` and
`DCAG.Duality.schemeStalkModuleFunctor_germ_smul`), so the identity is linear.

The derived categories of modules over rings are at `CategoryTheory.HasDerivedCategory.standard`,
which `Dualizing.IsNormalizedDualizingComplex` forces; `D(𝒪_X)` is an instance argument.

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u w

namespace DCAG.Duality

section StalkHomology

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- The stalk at `x` of the cohomology sheaf `H^i(K)` is the cohomology of the derived stalk of any
complex representing `K`: the stalk functor is exact. -/
def stalkHomologyIso (x : X) {K : DerivedCategory X.Modules} (E : CochainComplex X.Modules ℤ)
    (e : DerivedCategory.Q.obj E ≅ K) (i : ℤ) :
    (modulesStalkFunctor x).obj ((DerivedCategory.homologyFunctor X.Modules i).obj K) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) i).obj
        (derivedStalkOfComplex x E) :=
  (modulesStalkFunctor x).mapIso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso e.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules i).app E) ≪≫
    ((E.sc i).mapHomologyIso (modulesStalkFunctor x)).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (X.presheaf.stalk x)) i).app
      (((schemeStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)).symm

end StalkHomology

end DCAG.Duality

end
