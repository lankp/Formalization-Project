/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DimensionFunctionScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionFunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.UniversallyCatenary
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionAtLocalization
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSpecialization

/-!
# The dimension function of a dualizing complex on a locally Noetherian scheme

[Stacks, Tag 0AWF] has two conclusions for a locally Noetherian scheme `X` carrying a dualizing
complex `ω_X^•`: that `X` is universally catenary, and that the function `x ↦ δ(x)` determined by
the rule that `ω_{X,x}^•⟦-δ(x)⟧` is a *normalized* dualizing complex over `𝒪_{X,x}` is a
dimension function on `X`.  The first is
`DCAG.Duality.isUniversallyCatenary_of_isDualizingComplex`.  The second is proved here.

## Main definitions

* `DCAG.Duality.IsDualizingModelOn` — the witness of `DCAG.Duality.HasDualizingModelOn`,
  i.e. the predicate "`ω` is a dualizing complex over `Γ(X, U)` whose associated sheaf is
  `K|_U`" for an affine open `U`.
* `DCAG.Duality.IsDualizingDimensionFunction` — the same condition with the shift named as the
  value of the dimension function of the model ([Stacks, Tag 0A7W],
  `Dualizing.dualizingDimension`).

## Main results

[Stacks, Tag 0AWF] itself, with `δ(x)` read off the derived stalk of `K` as in the source, is
`DCAG.Duality.isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction` in
`Scheme/DualityForSchemes/RelativeDualizing/DerivedStalkModel.lean`, which builds on
this file.

On a *general* locally Noetherian scheme the function `δ` exists too, so the hypothesis of the
results below is dischargeable and both clauses of [Stacks, Tag 0AWF] hold outright; that is
`DCAG.Duality.exists_isDualizingShiftFunction` and
`DCAG.Duality.isUniversallyCatenary_and_exists_dimensionFunction_of_isDualizingComplex` in
`StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DimensionFunctionSchemeExistence.lean`,
which cannot live here because it uses the affine translation table of
`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/CohenMacaulayLocus.lean`.

## Implementation notes

**Why `δ` is a hypothesis.** The integer `δ(x)` of the source is characterised by a property of
`ω_{X,x}^•`, not given by a formula, so the statement "the function `x ↦ δ(x)` is a dimension
function" is the statement that *any* function with the characterising property is one; that is
the shape used here, and it is the shape
`AlgebraicGeometry.Space.exists_dimensionFunction_of_isDualizingComplex_chart` uses for [Stacks,
Tag 0E53], the analogue for algebraic spaces.  Nothing is chosen out of an existence statement.
The hypothesis is not vacuous, and is in fact dischargeable:
`DCAG.Duality.exists_isDualizingShiftFunction_of_isAffine` produces `δ` on an affine scheme,
and `DCAG.Duality.exists_isDualizingShiftFunction` produces it on any locally Noetherian
scheme.  The latter means matching the dualizing models over two affine opens at a common
point, which is done in
`StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DimensionFunctionSchemeExistence.lean`
by comparing the vanishing patterns of the two extensions to `𝒪_{X,y}` rather than by
identifying the two extensions.

**How the characterising property is spelled.**  The condition `IsNormalizedShiftAt` is the
source's, over the source's ring: `𝒪_{X,y}` is the local ring of `X` at `y`, and the condition
is that a shift of `ω^•_{X,y}` is a normalized dualizing complex over it.  What differs is how
`ω^•_{X,y}` is produced.  The source takes the derived stalk of `K`; here it is the extension
of a dualizing model `ω` over an affine open `U ∋ y` to `𝒪_{X,y}`, which is legitimate because
`𝒪_{X,y}` *is* the localization of `Γ(X, U)` at the prime of `y`
(`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`), so that extension is the localization
of `ω` at that prime.  The identification of the derived stalk of `K` with the localization of
a model is `DCAG.Duality.nonempty_derivedStalkOfComplex_iso_extendScalars`, in
`Scheme/DualityForSchemes/RelativeDualizing/DerivedStalkModel.lean`; it is what
connects the condition here with `DCAG.Duality.associatedShiftFunction`.

**The proof.**  Being a dimension function is local
(`TopologicalSpace.exists_dimensionFunction_of_cover`), an affine open is homeomorphic to the
spectrum of its sections (`AlgebraicGeometry.IsAffineOpen.primeIdealOf`), and over that spectrum
the dimension function of a dualizing complex is a dimension function, which is the affine case
[Stacks, Tag 0A7Z] in the bundled form `Dualizing.dualizingDimensionFunction`.  This is exactly
the source's "immediate from the affine case and the definitions".

**Derived categories.** `D(𝒪_X)` is an instance argument, as in
`DCAG.Duality.IsDualizingComplex`, so no model is pinned for it.  The derived categories of
`ModuleCat Γ(X, U)` and of `𝒪_U`-modules depend on the affine open `U`, which the statements
quantify, so they are at `CategoryTheory.HasDerivedCategory.standard`, installed as a local
instance below; this is forced for `ModuleCat Γ(X, U)` anyway, because
`Dualizing.IsNormalizedDualizingComplex` and hence `Dualizing.dualizingDimension` bake that
model into their own types, and it is the choice `DCAG.Duality.HasDualizingModelOn` seals
inside its own body.

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
* [Stacks Project, Tag 0A7Z](https://stacks.math.columbia.edu/tag/0A7Z)
* [Stacks Project, Tag 0A7W](https://stacks.math.columbia.edu/tag/0A7W)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 02I9](https://stacks.math.columbia.edu/tag/02I9)
* [Stacks Project, Tag 0E53](https://stacks.math.columbia.edu/tag/0E53)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

omit [IsLocallyNoetherian X] [HasDerivedCategory X.Modules] in
/-- An affine open of a scheme is homeomorphic to the spectrum of its sections, by
`AlgebraicGeometry.IsAffineOpen.primeIdealOf`; in particular that map is an open embedding. -/
theorem isOpenEmbedding_primeIdealOf {U : X.Opens} (hU : IsAffineOpen U) :
    Topology.IsOpenEmbedding (fun y : U => hU.primeIdealOf y) :=
  (Scheme.homeoOfIso hU.isoSpec).isOpenEmbedding

/-- `IsDualizingModelOn K hU ω` says that `ω` is a *dualizing model* of `K` over the affine open
`U`: a dualizing complex over `Γ(X, U)` ([Stacks, Tag 0A7B]) whose associated sheaf, transported
along `U ≅ Spec Γ(X, U)`, is `K|_U`.

This is the witness of `DCAG.Duality.HasDualizingModelOn`, which is the existential over
`ω`. -/
def IsDualizingModelOn (K : DerivedCategory X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) : Prop :=
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  Dualizing.IsDualizingComplex ω ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)

/-- **The condition characterising the function `δ` of [Stacks, Tag 0AWF].** At every point of
`X` some affine open neighbourhood `U` carries a dualizing model `ω` of `K` whose dimension
function ([Stacks, Tag 0A7W]) is `δ` on `U`: for `y ∈ U` the value `δ y` is the unique integer
`n` for which the localization of `ω` at the prime of `y` is a normalized dualizing complex over
`𝒪_{X,y}` after shifting by `-n`. -/
def IsDualizingDimensionFunction (K : DerivedCategory X.Modules) (δ : X → ℤ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), IsDualizingModelOn K hU ω ∧
      ∀ y : U, δ y = Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf y)

/-- **The dimension-function clause of [Stacks, Tag 0AWF], for the model reading of `δ`.** On a
locally Noetherian scheme `X` with a dualizing complex `K`, a function `δ : X → ℤ` determined at
every point by the dualizing models of `K` over affine opens is a dimension function on `X`.

Being a dimension function is local, and over an affine open `U` the function is the dimension
function of a dualizing complex over `Γ(X, U)` read along the homeomorphism
`U ≅ Spec Γ(X, U)`, which is the affine case [Stacks, Tag 0A7Z]. -/
theorem exists_dimensionFunction_of_isDualizingDimensionFunction
    (K : DerivedCategory X.Modules) (δ : X → ℤ) (hδ : IsDualizingDimensionFunction K δ) :
    ∃ d : DimensionFunction X, ∀ x : X, d x = δ x := by
  refine TopologicalSpace.exists_dimensionFunction_of_cover δ fun x => ?_
  obtain ⟨U, hU, hxU, ω, ⟨hω, -⟩, hδU⟩ := hδ x
  have hA : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨(U : Set X), U.isOpen, hxU,
    (Dualizing.dualizingDimensionFunction.{u, u} ω hω).comp (isOpenEmbedding_primeIdealOf hU),
    fun y => ?_⟩
  rw [TopologicalSpace.DimensionFunction.comp_apply,
    Dualizing.dualizingDimensionFunction_apply]
  exact (hδU y).symm

end DCAG.Duality

end
