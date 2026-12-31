/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist

/-!
# The projection formula for the higher direct images along an invertible module

Let `f : X ⟶ Y` be a morphism of schemes, `ℱ` an `𝒪_X`-module and `𝒢` an **invertible**
`𝒪_Y`-module. This file proves the higher-degree clause of [Stacks, Tag 01E8],

`R^n f_*(ℱ ⊗_{𝒪_X} f^*𝒢) ≅ (R^n f_*ℱ) ⊗_{𝒪_Y} 𝒢` for every `n`,

naturally in `ℱ`, with no hypothesis on `f` or on `ℱ` and no hypothesis on `n`, together with
its iterated form for a finite family of invertible modules and an integer exponent vector.

## Main definitions

* `DCAG.ProjectionFormula.tensorRightInvertible`: tensoring on the right by an invertible
  module, as an endofunctor of `X.Modules`.

## The route

Write `T_X` for `- ⊗_{𝒪_X} f^*𝒢` and `T_Y` for `- ⊗_{𝒪_Y} 𝒢`. Invertibility of `𝒢` means
exactly that `T_Y` is an equivalence ([Stacks, Tag 01CS]), and `f^*𝒢` is invertible by
[Stacks, Tag 0B8L], so `T_X` is an equivalence too. An equivalence is exact and carries
injective objects to injective objects, which are right acyclic for every additive functor; and
in degree zero `T_X ⋙ f_* ≅ f_* ⋙ T_Y` is the projection formula of
`DCAG.ProjectionFormula.isIso_projectionFormulaMap`, unconditional for an invertible module.

Those are precisely the hypotheses of
`DCAG.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso`, which upgrades the
degree-zero isomorphism to `DT_X ⋙ Rf_* ≅ Rf_* ⋙ DT_Y` on bounded below derived categories.
Since `R^n f_* = (·[0]) ⋙ Rf_* ⋙ H^n`, the degreewise statement follows from that by the two
comparisons an exact functor satisfies on `D⁺`:
`DCAG.DerivedFunctor.exactMapDerivedCategoryPlusSingle`, `DT_X(ℱ[0]) ≅ (T_Xℱ)[0]`, and
`DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso`, `H^n(DT_Y K) ≅ T_Y(H^n K)`.

No injective resolution is chosen and no spectral sequence is used; in particular
[Stacks, Tag 01E7] is not needed, because an equivalence preserves injectives for free. That
saving is special to the invertible case: the same two clauses for a general **finite locally
free** `𝒢` — the hypothesis [Stacks, Tag 01E8] actually makes — are proved in
`CohomologyOfSchemes/ProjectionFormula/HigherDirectImageFiniteLocallyFree.lean`, where
tensoring is no longer an equivalence and Tag 01E7 is used.

## Implementation notes

*The two spellings of a sheaf of modules on a scheme.* `AlgebraicGeometry.Scheme.Modules X` and
`SheafOfModules (DCAG.RingedSpace.structureRingSheaf X.toRingedSpace)` are definitionally
equal, but instance synthesis does not cross between them. `tensorRightInvertible` is therefore
introduced with its type ascribed at the *scheme* spelling, which is the spelling the right
derived functors of `AlgebraicGeometry.Scheme.Modules.pushforward` are formed in, and the five
instances it needs are proved once for it.

*The two classes realising [Stacks, Tag 01CS].* The projection formula of
`library/SchemeTheory/CohomologyOfSchemes/ProjectionFormulaInvertible/Basic.lean` is stated for
`DCAG.SheafOfModules.IsInvertible`, while `AlgebraicGeometry.twistedSheaf` and the tensor
powers it folds take `AlgebraicGeometry.SheafOfModules.IsInvertible`. The two agree by
`DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`; `isInvertible_tensorPowerOfFamily`
is where the iterated statement crosses between them.

*The degree is an arbitrary integer.* `CategoryTheory.Functor.rightDerivedPlus` is indexed by
`ℤ`, and nothing in the argument restricts the degree, so the statement is made for `n : ℤ`; the
`ℕ`-indexed form used by the canonicity condition of
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.IsHigherDirectImageTensorMap` is the case
`n = (q : ℤ)`.

*What is not claimed.* The isomorphism is not identified with the canonical map characterised by
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.IsHigherDirectImageTensorMap`: no canonical map in
positive degree is constructed anywhere in this development — see the implementation notes of
`StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TensorComparison.lean` — so there is nothing
to compare with. In degree zero the comparison is
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_higherDirectImageTensorMapZero`.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.RingedSpace
open scoped CategoryTheory.Prod

universe u

namespace DCAG.ProjectionFormula

attribute [local instance] HasDerivedCategory.standard

-- As in `library/Preliminaries/DerivedCategories/DerivedCategory/BaseChangeBoundedBelow.lean`:
-- instance
-- search reaches for `HomotopyCategory.Plus.hasPointwiseRightDerivedFunctorAt_of_injective`,
-- which applies at an arbitrary object, before the instance deducing the same conclusion from
-- `EnoughInjectives`, and then tries to prove termwise injectivity of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Tensoring on the right by an invertible module on a scheme -/

/-- **Tensoring an `𝒪_Z`-module on the right by `H`**, as an endofunctor of `Z.Modules`. This is
`DCAG.ProjectionFormula.tensorRightOf` for the tensor-product bifunctor of a ringed space,
with its type ascribed at the scheme spelling of the category of modules. -/
def tensorRightInvertible (Z : Scheme.{u}) (H : Z.Modules) : Z.Modules ⥤ Z.Modules :=
  tensorRightOf ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩))) H

section Invertible

variable (Z : Scheme.{u}) (H : Z.Modules)
  [h : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 H]

/-- **Tensoring on the right by an invertible module is an equivalence**, [Stacks, Tag 01CS].
This is `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor` for
`(Tensor.sheafTensor _).flip.obj H`, with the invertibility hypothesis respelled at `Z.sheaf.obj`
rather than at `Z.presheaf`, transported to the uncurried bifunctor along
`CategoryTheory.Functor.tensorRightOfUncurryIso`. -/
instance isEquivalence_tensorRightInvertible : (tensorRightInvertible Z H).IsEquivalence :=
  haveI : DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.sheaf.obj
      (structureRingSheaf Z.toRingedSpace).property H := h
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Functor.tensorRightOfUncurryIso
      (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩) H).symm
    (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
      Z.toRingedSpace.sheaf.obj (structureRingSheaf Z.toRingedSpace).property H)

/-- Tensoring on the right by an invertible module preserves finite limits, being an
equivalence. -/
instance preservesFiniteLimits_tensorRightInvertible :
    PreservesFiniteLimits (tensorRightInvertible Z H) :=
  inferInstance

/-- Tensoring on the right by an invertible module preserves finite colimits, being an
equivalence. -/
instance preservesFiniteColimits_tensorRightInvertible :
    PreservesFiniteColimits (tensorRightInvertible Z H) :=
  inferInstance

/-- Tensoring on the right by an invertible module is additive, preserving binary products and
the zero object. -/
instance additive_tensorRightInvertible : (tensorRightInvertible Z H).Additive :=
  (tensorRightInvertible Z H).additive_of_preserves_binary_products

/-- Tensoring on the right by an invertible module carries injective modules to injective
modules, being an equivalence. -/
instance preservesInjectiveObjects_tensorRightInvertible :
    (tensorRightInvertible Z H).PreservesInjectiveObjects :=
  inferInstance

end Invertible

/-! ### The projection formula in degree zero, as a natural isomorphism -/

section Zero

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules)
  [hG : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G]

/-- Invertibility of an `𝒪_Y`-module read at `Y.sheaf.obj` and
`(DCAG.RingedSpace.structureRingSheaf Y).property`, the spelling the projection formula of
[Stacks, Tag 0FZE] is stated in. The two differ by no more than `exact`. -/
theorem isInvertible_structureRingSheaf :
    DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (structureRingSheaf Y.toRingedSpace).property G :=
  hG

attribute [local instance] isInvertible_structureRingSheaf

/-- **[Stacks, Tag 0B8L]**: the pullback of an invertible module is invertible, at the
`AlgebraicGeometry.Scheme.Modules.pullback` spelling, which instance search does not unfold to
reach `DCAG.InvertiblePullback.isInvertible_pullback_ringCatSheaf`. -/
instance isInvertible_schemeModulesPullback :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj G) :=
  DCAG.InvertiblePullback.isInvertible_pullback_ringCatSheaf f G

/-- **The projection formula morphism of [Stacks, Tag 0FZE] as a natural transformation**
`f_*(-) ⊗_{𝒪_Y} 𝒢 ⟶ f_*((-) ⊗_{𝒪_X} f^*𝒢)`, with no hypothesis on `𝒢`. -/
def pushforwardTensorRightNatTrans :
    Scheme.Modules.pushforward f ⋙ tensorRightInvertible Y G ⟶
      tensorRightInvertible X ((Scheme.Modules.pullback f).obj G) ⋙
        Scheme.Modules.pushforward f where
  app A := projectionFormulaMap' f.toLRSHom.toShHom A G
  naturality A B g := by
    have h := projectionFormulaMap'_natural f.toLRSHom.toShHom g (𝟙 G)
    have hid : (pullbackFunctor f.toLRSHom.toShHom).map (𝟙 G) = 𝟙 _ :=
      (pullbackFunctor f.toLRSHom.toShHom).map_id G
    rw [hid] at h
    exact h

end Zero

/-! ### The iterated projection formula, for a finite family of invertible modules -/

section Fold

-- **[Stacks, Tag 0B8L]**, at the `AlgebraicGeometry.SheafOfModules.IsInvertible` spelling:
-- `AlgebraicGeometry.SheafOfModules.isInvertible_pullback`. It is a theorem rather than an
-- instance where it is proved, so it is made a local instance here; that discharges
-- invertibility of each `f^*𝓛_j`, which is why this section asks only for invertibility of the
-- `𝓛_j` themselves.
attribute [local instance] AlgebraicGeometry.SheafOfModules.isInvertible_pullback

variable {X Y : Scheme.{u}} {r : ℕ} (f : X ⟶ Y) (L : Fin r → Y.Modules)
  [∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L j)]

/-- **[Stacks, Tag 01CU]**: every integer tensor power of an invertible module is invertible, at
the `DCAG.SheafOfModules.IsInvertible` spelling the projection formula above asks for, from the
`AlgebraicGeometry.SheafOfModules.IsInvertible` spelling `AlgebraicGeometry.twistedSheaf` asks
for. -/
instance isInvertible_tensorPowerOfFamily (j : Fin r) (d : ℤ) :
    DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (DCAG.SheafOfModules.Invertible.tensorPower Y.presheaf Y.ringCatSheaf.2 (L j) d) :=
  haveI : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L j) :=
    (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatSheaf.2
      (L j)).mpr inferInstance
  DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower Y.presheaf Y.ringCatSheaf.2 (L j) d

end Fold

end DCAG.ProjectionFormula

end
