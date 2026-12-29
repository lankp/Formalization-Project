/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BottomRankStratum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.PropertiesOfSchemes.SpecFieldModules
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.Sheaves.SectionsWithSupport.QuasiCompactOpenIdealSheaf
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion

/-!
# The locus where the bottom cohomology of a derived pullback is locally free of a given rank

Let `X` be a scheme, `E` an object of the derived category of sheaves of modules on `X`, `a` an
integer and `r` a natural number. A morphism of schemes `f : Y ⟶ X` is *universally of bottom
rank `r`* when, for every further morphism `g : Y' ⟶ Y`, the `𝒪_{Y'}`-module `H^a(L(g ∘ f)^* E)`
is finite locally free of rank `r`. This condition is visibly stable under precomposition, and
taking `g` the identity it implies that `H^a(Lf^* E)` itself is finite locally free of rank `r`.

A locally closed immersion `j : Z ⟶ X` is a *bottom rank `r` stratum* for `E` in degree `a` when
`H^a(Lj^* E)` is finite locally free of rank `r` and a morphism `f : Y ⟶ X` factors through `j`
exactly when it is universally of bottom rank `r`. These are the two descriptions by which
[stacks 0BDL] characterises its locally closed subscheme.

Two facts about this notion are proved. First, the characterisation determines the stratum: any
two bottom rank `r` strata for the same data are related by a unique isomorphism over `X`. The
hypothesis gives this at once, because a stratum factors through itself through the identity and
so is itself universally of bottom rank `r`; the two resulting morphisms over `X` are mutually
inverse because a locally closed immersion is a monomorphism. Second, a morphism universally of
bottom rank `r` has derived-fibre Betti number `β_a` equal to `r` at every point of its image:
pulling back along the canonical morphism from the spectrum of a residue field gives a module
over a field which is finite locally free of rank `r`, hence of dimension `r`, and base change
for `β_a` ([stacks 0BDI]) transports that dimension down to `X`.

For `E` a finite type quasi-coherent `𝒪_X`-module `F` placed in degree `a`, the bottom cohomology
of a derived pullback is the ordinary pullback of `F`, so the rank `r` Fitting stratum of `F`
([stacks 05P8]) is a bottom rank `r` stratum. For such an `E` the further assertions of
[stacks 0BDL] are also proved directly: the base-change formula
`H^a(L(g ∘ j)^* E) ≅ g^* H^a(Lj^* E)`, which here is a composite of the two canonical
identifications with an ordinary pullback of `F`; the finite presentation of the stratum when `F`
is finitely presented; the criterion that a morphism factors through the stratum exactly when
`H^a(Lf^* E)` is finite locally free of rank `r`, which for a module needs no bound on `β_a`; and
the closedness of the stratum when `F` needs at most `r` generators near every point, which for a
module is the bound `β_a ≤ r`. The general case, where `E` is perfect of Tor amplitude in
`[a, b]`, is `AlgebraicGeometry.BottomRankStratum.exists_isBottomRankStratum`.

## Implementation notes

The rank is a natural number, where the source says `r ≥ 0`.

The universal condition quantifies over all morphisms `g : Y' ⟶ Y` out of the source rather than
asking finite local freeness of `H^a(Lf^* E)` alone. That is what the source asks, and it is what
makes the condition behave: finite local freeness of `H^a(Lf^* E)` is not by itself inherited by
further pullbacks, since the bottom cohomology of a derived pullback is not the pullback of the
bottom cohomology.

Stability under precomposition is associativity of composition, and nothing else: the condition
for `g ∘ f` quantifies over morphisms `k` and asks about `(k ∘ g) ∘ f`.

`β_a` is `AlgebraicGeometry.DerivedFibreBetti.derivedFiberBetti`, the dimension over the residue
field `κ(x)` of the degree-`a` cohomology of the derived fibre at `x`, read through global
sections on `Spec κ(x)`. Reading it off a finite locally free module of rank `r` on the spectrum
of a field is `finrank_moduleSpecΓ_eq_of_isFiniteLocallyFreeOfRank`: over a field every sheaf of
modules on the spectrum is the sheaf associated to its global sections
(`AlgebraicGeometry.SpecField.isIso_fromTildeΓ`), finite local freeness of rank `r` passes
through that identification to the module of global sections
(`tilde_isFiniteLocallyFreeOfRank_iff`), and over a field a finite locally free module of rank
`r` has dimension `r` (`Module.IsFiniteLocallyFreeOfRank.finrank_eq`). The pseudo-coherence
argument of `β_a` is the only hypothesis the base-change statement needs, so no perfectness
enters that result.

The derived category used throughout is the one given by `HasDerivedCategory.standard`, installed
as a local instance. That is the model in which `β_a` and the derived pullback of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange` are
stated, and the model of
the neighbouring results on perfect complexes; a statement proved at one model of
`HasDerivedCategory` says nothing about another.

The derived pullback is the one of
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback`, indexed by morphisms of
ringed spaces, so a morphism of schemes enters it as `f.toLRSHom.toShHom`; its everywhere-defined
existence is an instance. The composition isomorphism is the unconditional one of
`DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical`, transported along
`comp_toLRSHom_toShHom`, which is compatibility of that passage with composition.

## References

* [The Stacks Project, Lemma 36.31.4 (0BDL)](https://stacks.math.columbia.edu/tag/0BDL)
* [The Stacks Project, Lemma 36.31.1 (0BDI)](https://stacks.math.columbia.edu/tag/0BDI)
* [The Stacks Project, Lemma 15.77.7 (0BCD)](https://stacks.math.columbia.edu/tag/0BCD)
* [The Stacks Project, Lemma 15.125.6 (0EWY)](https://stacks.math.columbia.edu/tag/0EWY)
* [The Stacks Project, Lemma 29.47.4 (05P8)](https://stacks.math.columbia.edu/tag/05P8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.BottomRankStratum

variable {X : Scheme.{u}}

/-! ### The bottom cohomology of a derived pullback -/

/-- Passing from a morphism of schemes to the underlying morphism of ringed spaces is compatible
with composition. -/
public theorem comp_toLRSHom_toShHom {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    (g ≫ f).toLRSHom.toShHom = g.toLRSHom.toShHom ≫ f.toLRSHom.toShHom := by
  simp only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom]

/-! ### Morphisms universally of bottom rank `r` -/

variable {E : DerivedCategory X.Modules} {a : ℤ} {r : ℕ}

/-! ### The derived-fibre Betti number along such a morphism -/

/-- **Over a field a finite locally free sheaf of modules of rank `s` on the spectrum has global
sections of dimension `s`.** Over a field the sheaf is the one associated to its module of global
sections, so finite local freeness of rank `s` is that of the module, which over a field is
dimension `s`. -/
public theorem finrank_moduleSpecΓ_eq_of_isFiniteLocallyFreeOfRank {R : CommRingCat.{u}}
    (hR : IsField R) (M : (Spec R).Modules) (s : ℕ)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M s) :
    Module.finrank ↑R ↑(moduleSpecΓFunctor.obj M) = s := by
  let _ : Field ↑R := hR.toField
  have : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) := SpecField.isIso_fromTildeΓ hR M
  let e : M ≅ AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M) :=
    (asIso (Scheme.Modules.fromTildeΓ (R := R) M)).symm
  exact Module.IsFiniteLocallyFreeOfRank.finrank_eq
    ((tilde_isFiniteLocallyFreeOfRank_iff ↑R ↑(moduleSpecΓFunctor.obj M) s).mp
      (Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso e
        ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff M s).mpr h)))

end AlgebraicGeometry.BottomRankStratum

end
