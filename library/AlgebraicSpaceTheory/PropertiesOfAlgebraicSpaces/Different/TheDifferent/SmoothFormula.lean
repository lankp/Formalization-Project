/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/SmoothFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.Divisors.Reflexive.HullExtensionUniqueness
public import SchemeTheory.Divisors.Meromorphic.TorsionFree
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import SchemeTheory.MorphismsOfSchemes.Differentials.Triangle
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import SchemeTheory.Varieties.Smooth.Regular
public import Preliminaries.CommutativeAlgebra.Kaehler.Basic
public import Preliminaries.MoreOnAlgebra.TorComparison.Determinant
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import SchemeTheory.AlgebraicCurves.JacobianCriterion
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import SchemeTheory.DiscriminantsAndDifferents.TheDifferent.QuasiFiniteGorenstein
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Discriminant.DualizingModuleCompleteIntersection
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.DiscriminantsAndDifferents.SyntomicFibres
public import SchemeTheory.Divisors.FittingIdeals.RelativeDifferentialsStalk
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.MorphismsOfSchemes.FieldExtensionDescent.FiniteDegree

/-!
# Charts of a smooth morphism of constant relative dimension

## Main results

* `DCAG.Discriminant.exists_isAffineOpen_basis_kaehlerDifferential`: every point of the source has
  an affine open neighbourhood, inside any prescribed open and over an affine open of the base, on
  which the relative differentials are free of rank `n`.
* `DCAG.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials`: the sheaf of relative
  differentials of a morphism smooth of relative dimension `n` is finite locally free of rank `n`.

## References

* [Stacks Project, Tag 0BWJ](https://stacks.math.columbia.edu/tag/0BWJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Matrix

universe u

namespace DCAG.Discriminant

/-! ### Charts on which the relative differentials are free -/

/-- **A chart on which the relative differentials of a smooth morphism of relative dimension `n`
are free of rank `n`.**  Every point of the source has an affine open neighbourhood inside any
prescribed open lying over an affine open `W` of the base, on which `Ω[Γ(X, U)⁄Γ(S, W)]` is free
of rank `n`.

A standard smooth presentation of relative dimension `n` around the point gives a basis of
`Ω` of cardinality `n` on some chart over some affine open of the base ([Stacks, Tag 00T7]);
the differentials are quasi-coherent, so their sections localize to a basic open of that chart
inside the prescribed open, and the basis localizes with them.  The affine open of the base can
then be taken to be the prescribed one, because the sections of `Ω_{X/S}` over an affine open
`U` are `Ω[Γ(X, U)⁄Γ(S, W)]` for every affine open `W` with `U ⊆ p⁻¹W`. -/
@[ega "IV 16.5.8" "special case", sga "3 XI 1.9" "partial"]
theorem exists_isAffineOpen_basis_kaehlerDifferential {X S : Scheme.{u}} (p : X ⟶ S) {n : ℕ}
    [SmoothOfRelativeDimension n p] (x : X) {W : S.Opens} (hW : IsAffineOpen W)
    {T : X.Opens} (hxT : x ∈ T) (hTW : T ≤ p ⁻¹ᵁ W) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧ ∃ (hUT : U ≤ T),
      letI := DCAG.Smooth.algebraAppLE p (hUT.trans hTW)
      Nonempty (Module.Basis (Fin n) Γ(X, U) Ω[Γ(X, U)⁄Γ(S, W)]) := by
  classical
  obtain ⟨W₀, hW₀, U₀, hU₀, hxU₀, e₀, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := p) x
  let := DCAG.Smooth.algebraAppLE p e₀
  have hstd' : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, W₀) Γ(X, U₀) := hstd
  obtain ⟨ι, σ, _, _, P, hP⟩ := hstd'.out
  have hcard : Nat.card ((Set.range P.map)ᶜ : Set ι) = n :=
    (DCAG.RelativeDifferentialStalkMap.natCard_compl_range_map P).trans hP
  set F := Scheme.Hom.relativeDifferentials p with hF
  -- the sections of `Ω_{X/S}` on the standard smooth chart are free of rank `n`
  let b₀ : Module.Basis (Fin n) Γ(X, U₀) Γ(F, U₀) :=
    (P.basisKaehler.reindex (Finite.equivFinOfCardEq hcard)).map
      (sectionsRelativeDifferentialsEquiv p hU₀ hW₀ e₀).symm
  -- shrink the chart to a basic open inside `T`
  obtain ⟨g, hgT, hxg⟩ := hU₀.exists_basicOpen_le (V := T) ⟨x, hxT⟩ hxU₀
  refine ⟨X.basicOpen g, hU₀.basicOpen g, hxg, hgT, ?_⟩
  have : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU₀.isLocalization_basicOpen g
  let : Module Γ(X, U₀) Γ(F, X.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g))
  have : IsScalarTower Γ(X, U₀) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let ρ : Γ(F, U₀) →ₗ[Γ(X, U₀)] Γ(F, X.basicOpen g) :=
    { toFun a := F.presheaf.map (homOfLE (X.basicOpen_le g)).op a
      map_add' a b := by exact map_add _ a b
      map_smul' r a := by exact Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r a }
  have : IsLocalizedModule (Submonoid.powers g) ρ :=
    isLocalizedModule_restrict_basicOpen F hU₀ g ρ fun _ => rfl
  exact ⟨(b₀.ofIsLocalizedModule Γ(X, X.basicOpen g) (Submonoid.powers g) ρ).map
    (sectionsRelativeDifferentialsEquiv p (hU₀.basicOpen g) hW (hgT.trans hTW))⟩

/-! ### The relative differentials of a morphism smooth of relative dimension `n` -/

/-- **The sheaf of relative differentials of a morphism smooth of relative dimension `n` is
finite locally free of rank `n`.**  Finite local freeness of rank `n` is affine-local on
sections for a quasi-coherent module, and the charts of
`DCAG.Discriminant.exists_isAffineOpen_basis_kaehlerDifferential` give a basis of `n` sections
around every point. -/
@[ega "IV 16.5.8" "special case",
  sga "1 II 4.3" "(ii), special case",
  sga "1 III 5.2" "special case",
  sga "3 XI 1.9" "partial",
  sga "6 VIII 2.4" "partial"]
theorem isFiniteLocallyFreeOfRank_relativeDifferentials {S X : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Hom.relativeDifferentials p) n := by
  have : (Scheme.Hom.relativeDifferentials p).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials p
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ n).mp
    (DCAG.Modules.isFiniteLocallyFreeOfRank_of_module_affineOpens _ n fun x => ?_)
  obtain ⟨W, hxW, -⟩ := exists_affine_subset (p.base x) ⊤ trivial
  obtain ⟨U, hU, hxU, hUW, hb⟩ :=
    exists_isAffineOpen_basis_kaehlerDifferential (n := n) p x W.2 (T := p ⁻¹ᵁ W.1) hxW le_rfl
  refine ⟨⟨U, hU⟩, hxU, ?_⟩
  let := DCAG.Smooth.algebraAppLE p (hUW.trans (le_refl (p ⁻¹ᵁ W.1)))
  exact Module.IsFiniteLocallyFreeOfRank.of_basis'
    (hb.some.map (sectionsRelativeDifferentialsEquiv p hU W.2 hUW).symm)

end DCAG.Discriminant

end
