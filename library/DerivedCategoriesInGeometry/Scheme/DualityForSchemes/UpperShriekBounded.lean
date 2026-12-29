/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import SchemeTheory.LimitsOfSchemes.VanishingLocal
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal

/-!
# The relative dualizing complex has bounded coherent cohomology

Let `S` be a Noetherian scheme and let `f : X ⟶ Y` be a flat morphism of finite presentation
in `AlgebraicGeometry.FTS S`, the category of [Stacks, Tag 0F42]. The relative dualizing
complex of `f` is `ω^•_{X/Y} = f^!𝒪_Y`, where `f^!` is `DCAG.Duality.schemeShriek` and `𝒪_Y`
is `DCAG.Duality.DerivedPushforward.derivedStructureSheaf`. This file proves that it lies
in `D^b_Coh(𝒪_X)`, which is part (a) of [Stacks, Tag 0B6U] (Lemma 48.17.9).

## Implementation notes

*What is carried.* One hypothesis is carried, `h0BV2`. It is the affine-chart description of
`f^!`: over an affine `V ⊆ Y` and an affine `U ⊆ f⁻¹(V)`, the restriction of `f^!𝒪_Y` to `U` is
the associated sheaf of the *algebraic* upper shriek, along a polynomial presentation of the
chart ring map `f.appLE V U`, of the complex `Γ(Y, V)` placed in degree zero — the model of
`𝒪_Y` over the affine `V`. This is the content of [Stacks, Tag 0AA1] together with the affine
comparison of [Stacks, Tag 0BV2], neither of which is available in this repository. Writing the
chart ring map as `f.appLE V U` and the model as `Γ(Y, V)` itself is what ties the hypothesis to
`f` and to `𝒪_Y`.

The hypothesis says nothing about any complex being bounded or having coherent cohomology; it
only names an isomorphism. The boundedness and the coherence come from
[Stacks, Tag 0BZK] (2), `Dualizing.upperShriekFunctor_derivedCategoryBBounded_of_perfect`,
which says that the algebraic upper shriek along a perfect homomorphism of Noetherian rings
carries `D^b_Coh(R)` into `D^b_Coh(A)`, together with the globalisation proved here.

*Perfectness is not carried.* The source's hypothesis is that `f` is perfect, flatness together
with finite presentation sufficing by [Stacks, Tag 068A]. That implication is
`AlgebraicGeometry.perfect_of_flat_of_locallyOfFinitePresentation`, and the chart property of
[Stacks, Tag 0687], read by `AlgebraicGeometry.HasRingHomProperty.appLE`, then supplies, for each
pair of affine charts, exactly the `RingHom.Perfect` that Tag 0BZK (2) consumes.

*The two derived categories.* `DCAG.Duality.schemeShriek` lives on
`DCAG.Duality.quasiCoherentDerivedCategory`, read at the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` (derived universe `u`), while the derived
category of a chart ring is read at `CategoryTheory.HasDerivedCategory.standard` (derived
universe `u + 1`). The two never need to be compared: the universes keep them apart, and the
globalisation statements below are stated for an arbitrary `HasDerivedCategory.{w} X.Modules`
so that they apply at the model `f^!` uses.

*Relation to the dualizing-complex files.*
`DCAG.Duality.isCoherent_homology_of_tildeModels` is the argument of
`DCAG.Duality.isCoherent_homology_of_isDualizingComplex` with "dualizing" weakened to "finite
cohomology in every degree" and with the all-affine-opens quantifier weakened to a covering; the
complexes produced by Tag 0BZK (2) are bounded with finite cohomology but are not dualizing, so
the weaker hypothesis is the one available here.

## References

* [Stacks Project, Tag 0B6U](https://stacks.math.columbia.edu/tag/0B6U)
* [Stacks Project, Tag 0BZK](https://stacks.math.columbia.edu/tag/0BZK)
* [Stacks Project, Tag 068A](https://stacks.math.columbia.edu/tag/068A)
* [Stacks Project, Tag 0AA1](https://stacks.math.columbia.edu/tag/0AA1)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherentOfFiniteType

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u w

namespace DCAG.Duality

open DerivedPushforward

/-! ### The cohomology of a tilde model -/

section TildeModel

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- **The cohomology of a tilde model is a tilde model of the cohomology.** If `K|_U` is the
associated sheaf of the complex `ω` over `Γ(X, U)`, then `H^i(K)|_U` is the associated sheaf of
the `Γ(X, U)`-module `H^i(ω)`. -/
def homologyRestrictIsoTilde {K : DerivedCategory X.Modules} {U : X.Opens}
    (hU : IsAffineOpen U) {ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U))}
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι ≅
      (Scheme.Modules.pullback hU.isoSpec.hom).obj
        (tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)) :=
  ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app _

/-- **A tilde model with finite cohomology in degree `i` exhibits `H^i(K)|_U` as a finite
tilde**, which is condition (4) of [Stacks, Tag 01XZ] for `H^i(K)` at `U`. -/
theorem isFiniteTildeOn_homology_of_tildeModel {K : DerivedCategory X.Modules} {U : X.Opens}
    {hU : IsAffineOpen U} {ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U))} (i : ℤ)
    (hfin : Module.Finite Γ(X, U)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω))
    (he : Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)) :
    IsFiniteTildeOn ((DerivedCategory.homologyFunctor X.Modules i).obj K) U hU :=
  ⟨_, hfin, ⟨homologyRestrictIsoTilde hU he.some i⟩⟩

end TildeModel

/-! ### Tag 0B6U, part (a) -/

section Shriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- The model of `𝒪_Y` over an affine open `V ⊆ Y`: the ring `Γ(Y, V)` itself, placed in
degree zero. -/
abbrev structureModel (V : Y.left.Opens) :
    DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(Y.left, V)) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} Γ(Y.left, V)) 0).obj
    (ModuleCat.of Γ(Y.left, V) Γ(Y.left, V))

end Shriek

end DCAG.Duality

end
