/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import SchemeTheory.CohomologyOfSchemes.DerivedTilde.Quasicoherent
public import SchemeTheory.Descent.QuasicoherentAbelian

/-!
# Direct sums in `D_QCoh` of an affine scheme, and the twisted inverse image over an affine base

Let `f : X ⟶ Y` be a morphism of quasi-compact, quasi-separated schemes. [Stacks, Tag 0A9E]
asserts that `Rf_* : D_QCoh(𝒪_X) ⟶ D_QCoh(𝒪_Y)` has a right adjoint, and obtains it from Brown
representability ([Stacks, Tag 0A8G]) once four geometric facts are in place: `D_QCoh(𝒪_X)` is a
triangulated subcategory of `D(𝒪_X)` ([Stacks, Tag 06VT]), it has direct sums
([Stacks, Tag 08DT]), it is compactly generated ([Stacks, Tag 09IS]), and `Rf_*` commutes with
direct sums ([Stacks, Tag 08DZ]). The formal half of that argument is already available as
`DCAG.Duality.isLeftAdjoint_quasiCoherentDerivedPushforward`, which carries all four as
hypotheses.

This file discharges the second of them for an affine scheme. The complexes with quasi-coherent
cohomology are closed under direct sums because quasi-coherent modules on `Spec R` are
(`DCAG.Descent.isQuasicoherent_sigmaObj`) and because cohomology commutes with direct sums in a
Grothendieck abelian category (`DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts`); a full
subcategory closed under colimits of a given shape has them. The index universe is the scheme
universe `u`, which is also the morphism universe of the derived category in force, so what comes
out is exactly the `HasCoproducts.{u}` that Brown representability asks for.

Together with `AlgebraicGeometry.derivedQuasicoherent_isTriangulated` — the affine case of
[Stacks, Tag 06VT] — this leaves the adjointness statement over an affine base with three
hypotheses, recorded in `DCAG.Duality.isLeftAdjoint_quasiCoherentDerivedPushforward_of_affine`:
that `Rf_*` preserves quasi-coherence of cohomology, that the restricted functor is exact and
commutes with direct sums, and that `D_QCoh(𝒪_X)` is compactly generated.

The first of those three is then discharged as well. For a morphism of affine schemes — which is
an affine morphism — part (1) of [Stacks, Tag 08D5] is available at an arbitrary chosen model of
the derived categories as
`AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom`,
hence at the locally small model in force here. So the restricted functor can be formed
unconditionally (`DCAG.Duality.affineQuasiCoherentDerivedPushforward`) and
`DCAG.Duality.isLeftAdjoint_affineQuasiCoherentDerivedPushforward` carries only two of the
source's inputs: [Stacks, Tag 08DZ], that `Rf_*` commutes with direct sums, and
[Stacks, Tag 09IS], compact generation of `D_QCoh`.

Those same two inputs, and no others, are what
`DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward` carries for an
arbitrary quasi-compact quasi-separated morphism with quasi-compact target, where the tag is
registered. Of the two, 09IS is not formalized in this repository at all. 08DZ *is* formalized at
the locally small model in force here, in the namespace `DCAG.Duality.DerivedPushforward`, as
`LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward`
of the module
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSumsLocallySmall`;
it takes the quasi-coherence proof `hpush` as an argument and so covers the affine restricted
functor below as well. That file imports this one, so the hypothesis is still a binder here, but
it is no longer open. 09IS is the only substantial one left.

## Main results

* `DCAG.Duality.isQuasicoherent_isClosedUnderCoproducts` — quasi-coherent `𝒪_{Spec R}`-modules
  are closed under `u`-indexed direct sums, as an `ObjectProperty` closure statement.
* `DCAG.Duality.derivedQuasicoherent_isClosedUnderCoproducts` and
  `DCAG.Duality.hasCoproducts_quasiCoherentDerivedCategory_of_isAffine` — `D_QCoh(𝒪_{Spec R})`
  is closed under `u`-indexed direct sums and therefore has them. This is the affine case of
  [Stacks, Tag 08DT].

## Implementation notes

Everything is stated over `Spec R` rather than over a general scheme because that is the range of
the two inputs: `DCAG.Descent.isQuasicoherent_sigmaObj` is proved from the equivalence
`AlgebraicGeometry.tildeEquiv` between `R`-modules and quasi-coherent `𝒪_{Spec R}`-modules, which
exists only over an affine base, and `AlgebraicGeometry.isQuasicoherent_isWeakSerre` likewise.
No `@[stacks]` attribute is attached for that reason: a tag here would report the general Tags
08DT and 0A9E as formalized when only their affine cases are proved.

The derived category in force is the locally small one, `HasDerivedCategory.{u} X.Modules` from
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, and not
`HasDerivedCategory.standard`. This is not a matter of taste: with the standard model the
morphisms of `D(𝒪_X)` live in `Type (u + 1)` while its direct sums are only `Type u`-indexed, so
the `HasCoproducts` hypothesis of Tag 0A8G is false rather than unavailable and the conclusion
would be vacuous.

The quasi-coherence property is the `ObjectProperty` on `SheafOfModules (Spec R).ringCatSheaf`
applied to objects of the definitionally equal `(Spec R).Modules`, matching the spelling of
`AlgebraicGeometry.derivedQuasicoherent_isTriangulated`; the two views carry separately
declared `Preadditive` instances and instance search does not cross between them, so each
statement below stays in one view.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite

universe u

namespace DCAG.Duality

variable (R : CommRingCat.{u})

/-! ### Direct sums of quasi-coherent modules on an affine scheme -/

/-- **Quasi-coherent modules on an affine scheme are closed under direct sums** indexed by any
type of the scheme universe: `~` is a left adjoint and an equivalence onto the quasi-coherent
modules, so a direct sum of quasi-coherent modules is the image of a direct sum of `R`-modules. -/
instance isQuasicoherent_isClosedUnderCoproducts (J : Type u) :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).IsClosedUnderColimitsOfShape
      (Discrete J) := by
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have (j : Discrete J) : (F.obj j).IsQuasicoherent := hF j
  exact DCAG.Descent.isQuasicoherent_colimit F

/-- The direct sum of a family of quasi-coherent `𝒪_{Spec R}`-modules is quasi-coherent, in the
form that `DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts` consumes. -/
theorem isQuasicoherent_sigmaObj {J : Type u} (M : J → (Spec R).Modules)
    (hM : ∀ j, SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf (M j)) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf (∐ M) :=
  have (j : J) : (M j).IsQuasicoherent := hM j
  DCAG.Descent.isQuasicoherent_sigmaObj M

/-! ### Direct sums in `D_QCoh` of an affine scheme -/

/-- **`D_QCoh(𝒪_{Spec R})` is closed under direct sums** indexed by any type of the scheme
universe: cohomology commutes with direct sums in a Grothendieck abelian category, and the
quasi-coherent modules are closed under them. This is the affine case of [Stacks, Tag 08DT]. -/
theorem derivedQuasicoherent_isClosedUnderCoproducts (J : Type u) :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).IsClosedUnderColimitsOfShape
      (Discrete J) :=
  derivedCategoryB_isClosedUnderCoproducts _ _ (AlgebraicGeometry.isQuasicoherent_isWeakSerre R)
    (isQuasicoherent_sigmaObj R)

/-- **`D_QCoh(𝒪_{Spec R})` has direct sums** indexed by any type of the scheme universe — which
is also the morphism universe of the derived category in force, so this is the hypothesis Brown
representability ([Stacks, Tag 0A8G]) asks for. Affine case of [Stacks, Tag 08DT]. -/
instance hasColimitsOfShape_discrete_quasiCoherentDerivedCategory (J : Type u) :
    HasColimitsOfShape (Discrete J) (quasiCoherentDerivedCategory (Spec R)) :=
  have := derivedQuasicoherent_isClosedUnderCoproducts R J
  inferInstance

end DCAG.Duality

end
