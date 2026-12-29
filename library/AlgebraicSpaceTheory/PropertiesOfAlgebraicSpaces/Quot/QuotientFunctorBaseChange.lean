/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/QuotientFunctorBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Changing the base algebraic space of the functor of quotients (Stacks 08IT)

In Situation 082M let `B' ⟶ B` be a morphism of algebraic spaces over `S`.  Set
`X' = X ×_B B'` and let `F'` be the pullback of `F` to `X'`.  This is again the standing data
of Stacks 082M, so it has its own set of quotients `Q_{F'/X'/B'}(T)` for every scheme `T`
over `B'`, and Stacks 08IT records that for such a `T`

`Q_{F'/X'/B'}(T) = Q_{F/X/B}(T)`,

the right-hand side reading `T` as a scheme over `B` through `T ⟶ B' ⟶ B`, with the same
remark for the finite-presentation subfunctor `Q^{fp}`.

The two sides of that equation are sets of subobjects of two *different* modules — `F'_T` on
`X'_T = X' ×_{B'} T` and `F_T` on `X_T = X ×_B T` — because `X'_T` and `X_T` are two models of
one fibre product rather than one object.  What is proved here is therefore that the canonical
identification of those two models carries one set onto the other, bijectively and with the
quotients matched.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_iso_iff`,
  `AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff` and
  `AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback_iso_iff`: quasi-coherence,
  flatness over a test object and finite presentation are invariant under the inverse image
  along an isomorphism of algebraic spaces.
* `AlgebraicGeometry.Space.QuotientSituation.quotients_canonicalBaseChange` and
  `AlgebraicGeometry.Space.QuotientSituation.finitePresentationQuotients_canonicalBaseChange`:
  **Stacks 08IT** for the canonical base-changed situation
  `AlgebraicGeometry.Space.QuotientSituation.canonicalBaseChangedSituation`, with no hypotheses.

## Implementation notes

The inverse image along the identification `X'_T ≅ X_T` is an equivalence of the two categories
of modules by the pseudofunctoriality `AlgebraicGeometry.Space.ModulePushforwardCoherence` of the
direct images of Stacks 03LU, and this equivalence carries subobjects to subobjects and quotients
to quotients.  The first group of declarations takes such a datum `hc`, the quasi-coherence `hF`
of `F'` and the two transport predicates as arguments; the `canonical` declarations specialize
them to `AlgebraicGeometry.Space.modulePushforwardCoherence`, Stacks 03GA,
`AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff` and
`AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback_iso_iff`.

The statements are pointwise in the test scheme `T`, as in the source.

## References

* [Stacks Project, Tag 08IT](https://stacks.math.columbia.edu/tag/08IT)
* [Stacks Project, Tag 082M](https://stacks.math.columbia.edu/tag/082M)
* [Stacks Project, Tag 08JW](https://stacks.math.columbia.edu/tag/08JW)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

-- The `𝒪_{X_T}`-modules here have their sections in the universe `u` of the schemes, which the
-- ambient-universe abelian structure `DCAG.Cohomology.SiteModules.moduleSheavesAbelian` cannot
-- describe; left in place it is selected ahead of `SheafOfModules.instAbelian` and leaves the
-- module universe of every subobject and cokernel below unsolved.
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

/-! ### Transporting subobjects and their quotients across an equivalence -/

namespace AlgebraicGeometry.Space

universe u

/-! ### Transport along an isomorphism of algebraic spaces -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site over `S`
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance hasPullbacks_presheaf_QuotientFunctorBaseChange :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Shortcut for pullbacks of presheaves on the big fppf site over `S`. -/
local instance (priority := high) hasPullback_presheaf_QuotientFunctorBaseChange
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Quasi-coherence along an isomorphism -/

/-- **Flatness over a test object is invariant under the inverse image along an isomorphism of
algebraic spaces.**  An isomorphism `e : X' ≅ X` is surjective on points
(`AlgebraicGeometry.Space.isSurjective_of_isIso`) and flat, being étale
(`AlgebraicGeometry.Space.isEtale_of_isIso`, `AlgebraicGeometry.Space.isFlat_of_isEtale`), so
Stacks 05VY compares a quasi-coherent module `M` on `X`, flat over `Z` relative to `g`, with
its inverse image on `X'`, flat over `Z` relative to `e.hom ≫ g`. -/
theorem isFlatOver_modulePullback_iso_iff {X X' Z : AlgebraicSpaces B S hS} (e : X' ≅ X)
    (g : X ⟶ Z) (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) :
    IsFlatOver B S hS X'.2 (e.hom ≫ g).hom ((modulePullback B S hS e.hom).obj M) ↔
      IsFlatOver B S hS X.2 g.hom M := by
  have := hM
  exact (isFlatOver_modulePullback_iff_of_isSurjective_of_isFlat B S hS e.hom g M
    (isSurjective_of_isIso B S hS e.hom.hom)
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom.hom))).symm

/-- **Finite presentation on the small étale site is invariant under the inverse image along an
isomorphism of algebraic spaces.**  The inverse image of a module of finite presentation along
an arbitrary morphism is of finite presentation,
`AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback`; applying that to the
inverse of the isomorphism and undoing the round trip with the unit of the induced equivalence
gives the other direction. -/
theorem isFinitePresentationOnSite_modulePullback_iso_iff {X X' : AlgebraicSpaces B S hS}
    (e : X' ≅ X) (M : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePullback B S hS e.hom).obj M).IsFinitePresentationOnSite ↔
      M.IsFinitePresentationOnSite := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFinitePresentationOnSite_modulePullback B S hS e.hom M h⟩
  refine SheafOfModules.IsFinitePresentationOnSite.of_iso
    (((modulePushforwardCoherence B S hS).modulePullbackEquivalence e).unitIso.app M).symm ?_
  exact isFinitePresentationOnSite_modulePullback B S hS e.inv _ h

end AlgebraicGeometry.Space

end
