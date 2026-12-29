/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafClauseFive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
import Preliminaries.Tags.StacksAttribute

/-!
# Clause (5) of Tag 0BS2 for the dualizing sheaf of a proper curve

Let `k` be a field and `f : X ⟶ Spec k` a proper morphism with `X` of topological Krull dimension
at most one — the hypotheses of Situation [Stacks, Tag 0B5D]. Clause (5) of [Stacks, Tag 0BS2]
says that the dualizing sheaf `ω_X = H^{-1}(f^×(𝒪_{Spec k}))` represents the functor
`ℱ ↦ Hom_k(H¹(X, ℱ), k)` on quasi-coherent modules:

  `Hom_{𝒪_X}(ℱ, ω_X) = Hom_k(H¹(X, ℱ), k)`,

naturally in `ℱ`. It is proved here from clause (4) — `DCAG.Duality.dualityAddEquivZero` — and
nothing else.

## The argument

`ω_X^•` lies in `D^{≥ -1}` (`DCAG.Duality.isGE_dualizingComplexOverField`), so its truncation
`τ^{≤ -1}(ω_X^•)` is `ω_X` placed in degree `-1` (`DCAG.Duality.truncLEIsoSingleDualizingSheaf`,
read with the shift on the left as `DCAG.Duality.singleShiftOneIsoTruncLE`). For a module `ℱ`
the object `ℱ[0]⟦1⟧` lies in `D^{≤ -1}`, so:

1. `Hom_{𝒪_X}(ℱ, ω_X) = Hom_{D(𝒪_X)}(ℱ[0]⟦1⟧, ω_X[0]⟦1⟧)`, because `DerivedCategory.singleFunctor`
   is fully faithful and the shift is an equivalence;
2. `Hom_{D(𝒪_X)}(ℱ[0]⟦1⟧, ω_X[0]⟦1⟧) = Hom_{D(𝒪_X)}(ℱ[0]⟦1⟧, ω_X^•)`, by the identification of
   `ω_X[0]⟦1⟧` with `τ^{≤ -1}(ω_X^•)` and `truncLEHomAddEquiv` — this is the step where the
   source is one degree lower than in `DCAG.Duality.eq_zero_of_comp_truncLEι_app_eq_zero`, so
   that composition with the truncation map is not merely injective but bijective;
3. `Hom_{D(𝒪_X)}(ℱ[0]⟦1⟧, ω_X^•) = Hom_k(H⁰(X, ℱ[0]⟦1⟧), k)` is clause (4) in degree zero at
   `ℱ[0]⟦1⟧`, and `H⁰(X, ℱ[0]⟦1⟧) = H¹(X, ℱ[0]) = H¹(X, ℱ)` by
   `DCAG.Duality.derivedCohomologyShiftIso` and
   `DCAG.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField`.

**No Cohen--Macaulay hypothesis enters.** Step 2 needs only that `ω_X^•` has no cohomology below
degree `-1`; the identification of `ω_X^•` *itself* with `ω_X[1]`, which is [Stacks, Tag 0BS3]
and asks in addition that `H⁰(ω_X^•)` vanish, is not used and is not available here.

**Clause (5) does not give `dim_k H¹(X, ω_X) = 1`.** At `ℱ = ω_X` it identifies the `k`-linear
dual of `H¹(X, ω_X)` with the ring `End(ω_X)`, and `End(ω_X) = k[t]/(t²)` with `H¹(X, ω_X)` its
dual is a model of clause (5) with its naturality in which that dimension is two; see the module
documentation of
`StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingRiemannRoch`. That dimension is
the separate hypothesis `hone` of the consumers.

## Implementation notes

The `k`-linearity of the comparison in step 3 is why
`DCAG.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField` is used rather than
`AlgebraicGeometry.derivedHomStructureSheafEquivCohomologyOverField`: the target of clause (5) is
a space of `k`-linear functionals, and only the former identification is an isomorphism in
`ModuleCat k`.

**The naturality is proved in term mode.** On a goal mentioning an object of
`AlgebraicGeometry.quasiCoherentDerivedCategory X` — here `ℱ[0]⟦1⟧` with its quasi-coherence —
a `rewrite` which unfolds a functor application leaves the goal ill-typed at the transparency
`rewrite` uses, because the topology carried by `(⊤ : X.Opens)` and the one carried by the site
of `X.ringCatSheaf` are definitionally but not reducibly equal. `congrArg` against explicitly
written motives is unaffected, and is what
`DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverFieldDuality` uses for the same
reason.

## References

* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0BS3](https://stacks.math.columbia.edu/tag/0BS3)
* [Stacks Project, Tag 0B5D](https://stacks.math.columbia.edu/tag/0B5D)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CategoryTheory.Triangulated

universe u

namespace DCAG.Duality

/-! ### The dualizing sheaf is quasi-coherent -/

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]

/-! ### The chain of identifications -/

/-- **A module placed in degree `-m` is `≤ -m`.** -/
theorem isLE_singleShift (F : X.Modules) (m : ℤ) :
    DerivedCategory.TStructure.t.IsLE
      (((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦m⟧) (-m) :=
  DerivedCategory.TStructure.t.isLE_shift
    ((DerivedCategory.singleFunctor X.Modules 0).obj F) 0 m (-m) (by ring)

/-- **A module placed in degree `-1` is `≤ -1`.** -/
theorem isLE_singleShiftOne (F : X.Modules) :
    DerivedCategory.TStructure.t.IsLE
      (((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦(1 : ℤ)⟧) (-1) :=
  isLE_singleShift F 1

end DCAG.Duality

end
