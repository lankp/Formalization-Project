/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoheratorQuasiInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoheratorFlatPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived coherator as quasi-inverse of the comparison on an algebraic space

Let `X` be a quasi-compact, quasi-separated algebraic space over a scheme `S` contained in a big
fppf site `B`.  The inclusion `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` of the quasi-coherent modules is exact
and has a right adjoint, the coherator `C_X` (Stacks 077V, part (2)); write `RQ_X` for a total
right derived functor of `C_X`.  Stacks 08F1 provides the comparison functor

`i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`

and [Stacks, Tag 09TG] asserts that, under a compatibility hypothesis on the derived direct
images from affine étale charts of the quasi-compact opens of `X`, this functor **is an
equivalence with quasi-inverse given by `RQ_X`**.  This file proves the *second* clause: once
`i_X` is known to be an equivalence, its quasi-inverse is `RQ_X` restricted to the complexes with
quasi-coherent cohomology — for an arbitrary algebraic space and an arbitrary right-derived model
of an arbitrary coherator.

The argument is the formal one, and is the one the scheme analogue
`DCAG.DerivedQCoh.derivedCoherator_isoInv` ([Stacks, Tag 09T6]) uses.  The coherator adjunction
`ι ⊣ C_X` derives to an adjunction between the functor of derived categories induced by the exact
`ι` and the derived functor `RQ_X` ([Stacks, Tag 09T5], available at arbitrary chosen models as
`DCAG.DerivedModel.adjunctionOfExact`).  Composing `i_X` with the inclusion
`J : D_QCoh(𝒪_X) ⥤ D(𝒪_X)` recovers that induced functor, by
`AlgebraicGeometry.Space.quasicoherentDerivedComparisonCompιIso`, so restricting the derived
adjunction along the fully faithful `J` exhibits `J ⋙ RQ_X` as a right adjoint of `i_X`.  A right
adjoint is unique up to a unique natural isomorphism, and the inverse of an equivalence is one of
its right adjoints.

## Main definitions

* `AlgebraicGeometry.Space.derivedCoheratorAdjunction` — [Stacks, Tag 09T5] for `ι ⊣ C_X`: the
  functor of derived categories induced by the exact inclusion is left adjoint to `RQ_X`.

## Main results

* `AlgebraicGeometry.Space.exists_rightDerivedCoherator` — a coherator of an algebraic space has
  a total right derived functor with its derivation unit; this is the anti-vacuity check for the
  `RQ_X` binders.

## What is proved and what is not

[Stacks, Tag 09TG] asserts, under `AffineEtaleDerivedPushforwardCompatible`, that `i_X` *is an
equivalence* and that its quasi-inverse *is* `RQ_X`.  Only the second clause is established here,
and it is established from the equivalence rather than from the affine-étale hypothesis: the
first clause is the source's induction over the elementary distinguished squares of `X` (Stacks
09IT) together with Stacks 08GG, 09T5, 08H0, 03M9, 07RB and 08GZ, and it is not carried out in
this file.  Accordingly the tag on `AlgebraicGeometry.Space.derivedCoherator_isoInv` carries the
qualifier `"quasi-inverse clause, given the equivalence"`, and
`AlgebraicGeometry.Space.AffineEtaleDerivedPushforwardCompatible` is recorded but **not**
consumed: it is the input of the clause that is missing, written out so that the missing clause
has a statement.

The engine of the quasi-inverse clause,
`AlgebraicGeometry.Space.comparisonDerivedCoheratorAdjunction`, is unconditional: no hypothesis
on `X` beyond those under which the comparison functor of Stacks 08F1 is defined, and no
hypothesis on the model of `RQ_X` beyond its being a total right derived functor of a coherator.
In particular neither quasi-compactness nor quasi-separatedness of `X` is used — in the source
they are there for the first clause — so they are not binders here, and the statements are about
every algebraic space.

## What is assumed

Two instance binders travel with every statement here, as they do with the comparison functor
of Stacks 08F1 itself: quasi-coherence of `𝒪_X`-modules is closed under kernels and under
cokernels.  These are two clauses of Stacks 03M1, which Stacks 08F1 assumes rather than states,
and together with the unconditional closure under finite direct sums
(`SheafOfModules.isQuasicoherentOnSite_isClosedUnderFiniteProducts`) they are what make
`QCoh(𝒪_X)` abelian and the inclusion exact, hence what makes `D(QCoh(𝒪_X))` — the source of the
comparison — exist at all.  At the module universe `u` of the schemes, where this file works,
both are unconditional theorems of the library
(`AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves_schemeUniverse` and
`AlgebraicGeometry.Space.isClosedUnderCokernels_quasicoherentSheaves`, registered for a bundled
algebraic space as instances in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/CoheratorFlatPushforward.lean`);
they are carried as
binders, exactly as in
`PropertiesOfAlgebraicSpaces/Spaces/QuasicoherentDerivedComparison.lean`, so that no statement
here is about a different comparison functor than the tagged one of Stacks 08F1.  Closure under
extensions is not needed: it is
what makes quasi-coherence a weak Serre class, and the comparison functor does not ask for
that.

The coherator is a hypothesis rather than a chosen functor, as in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/CoheratorFlatPushforward.lean`:
Stacks 077V, part (2) is
the *existence* of a right adjoint of `ι`, a functor chosen out of it depends on that choice, and
the source's "the right adjoint" is determined only up to a canonical isomorphism.  So a
coherator `C_X` with its adjunction is taken as data, and the statements are then about every
coherator rather than about one chosen one, which is stronger.  For the same reason `RQ_X` is a
hypothesis: an arbitrary functor equipped with its derivation unit relative to
`CategoryTheory.DerivedCategory.Q`.  That the hypotheses are satisfiable is
`AlgebraicGeometry.Space.exists_coheratorAdjunction_smallEtale` for the coherator and, for its
derived functor, the K-injective resolutions of
`AlgebraicGeometry.Space.exists_quasiIso_isKInjective_modules`.

## Implementation notes

The module universe is the universe `u` of the schemes and not a free one, for the reason it is
so in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/CoheratorFlatPushforward.lean`: the
derived
adjunction `DCAG.DerivedModel.adjunctionOfExact` needs `Mod(𝒪_X)` to be Grothendieck abelian,
which `AlgebraicGeometry.Space.isGrothendieckAbelian_modules` gives at `m = u`, and the direct
image `AlgebraicGeometry.Space.modulePushforward` appearing in the hypothesis exists only there.
The derived categories are the standard models, as they are in
`PropertiesOfAlgebraicSpaces/Spaces/QuasicoherentDerivedComparison.lean` and
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/QuasicoherentDerivedCategory.lean`,
since that is where the
comparison functor of Stacks 08F1 and the category `D_QCoh(𝒪_X)` of Stacks 071X are stated; the
chosen localization of the cochain complexes is therefore `CategoryTheory.DerivedCategory.Q`,
which is what `CategoryTheory.Functor.mapDerivedCategory` — and hence the comparison functor — is
built from.  The bridge from that choice to the arbitrary-model machinery is
`DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory`, a general statement about an
exact functor between abelian categories, reused here from the scheme side rather than restated.

`AlgebraicSpace/DerivedCategoriesOfSpaces/Spaces/PseudoCoherentCohomologyUnconditional.lean` is
imported for
`AlgebraicGeometry.Space.modules_abelian` alone: at the module universe of the schemes the
generic abelian structure on sheaves of modules is stated at a join of universes that is never
`u`, so instance search for `Abelian (Mod(𝒪_X))` ends in an unsolvable universe constraint
unless that named instance is in scope.

In `AlgebraicGeometry.Space.AffineEtaleDerivedPushforwardCompatible` a quasi-compact open
`W ⊆ X` is an algebraic space together with an open immersion into `X` and quasi-compactness of
its own space, and both derived functors are asserted to *exist*, each together with its
derivation unit, rather than being named: the source says "the right derived functor", which is
determined only up to canonical isomorphism.  The commutative square is stated after composing
with the fully faithful inclusions `J : D_QCoh ⥤ D`, i.e. as `Φ ⋙ i_W ⋙ J_W ≅ i_V ⋙ J_V ⋙ Rj_*`
with `Rj_*` on the ambient derived categories, so that no factorisation of `Rj_*` through
`D_QCoh(𝒪_W)` has to be chosen as part of the hypothesis.  That `j_*` carries quasi-coherent
modules to quasi-coherent modules — Stacks 03M9, which the source's `j` satisfies, being étale
with affine source and quasi-compact target — is quantified over as well, since it is what makes
`j_* : QCoh(𝒪_V) ⥤ QCoh(𝒪_W)` exist.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 08F1](https://stacks.math.columbia.edu/tag/08F1)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

/-! ### The quasi-inverse clause -/

section QuasiInverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels]
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels]
    (CF : Modules.{u, u} B S hS F hF ⥤ QuasicoherentSheaves.{u, u} B S hS F hF)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).ι ⊣ CF) [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS F hF) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS F hF))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS F hF) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ))]

open DCAG.Injectives.KInjectiveResolution in
/-- **The `RQ_X` hypothesis is satisfiable on every algebraic space.**  A coherator `C_X` of an
algebraic space has a total right derived functor relative to
`CategoryTheory.DerivedCategory.Q`, together with its derivation unit.

The `𝒪_X`-modules are Grothendieck abelian at the universe of the schemes, so every cochain
complex of them has a K-injective resolution (Stacks 079P) and
`DCAG.Injectives.KInjectiveResolution.hasRightDerivedFunctor_mapHomologicalComplex_comp_Q`
applies.  This is the anti-vacuity check for the `RQ`/`RQUnit` binders below. -/
theorem exists_rightDerivedCoherator :
    ∃ (RQ : DerivedCategory (Modules.{u, u} B S hS F hF) ⥤
        DerivedCategory (QuasicoherentSheaves.{u, u} B S hS F hF))
      (η : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF) ⟶
        DerivedCategory.Q (C := Modules.{u, u} B S hS F hF) ⋙ RQ),
      RQ.IsRightDerivedFunctor η
        (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)) :=
  let := isGrothendieckAbelian_modules B S hS F hF
  have := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q
    (A := QuasicoherentSheaves.{u, u} B S hS F hF) CF
  ⟨(CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)).totalRightDerived
      (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)),
    (CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)).totalRightDerivedUnit
      (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)),
    inferInstance⟩

/-- **[Stacks, Tag 09T5] for the coherator adjunction of an algebraic space.**  The functor of
chosen derived categories induced by the exact inclusion `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is left
adjoint to any total right derived functor of a coherator `C_X`.

The modules on the small étale ringed site of an algebraic space are Grothendieck abelian at the
universe of the schemes, which is the one hypothesis of
`DCAG.DerivedModel.adjunctionOfExact` beyond exactness of the left adjoint. -/
def derivedCoheratorAdjunction :
    DCAG.DerivedModel.derivedFunctorOfExact
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι
        (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
        (DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)) ⊣ RQ :=
  letI := isGrothendieckAbelian_modules B S hS F hF
  DCAG.DerivedModel.adjunctionOfExact
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι
    (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
    (DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)) adjF RQ RQUnit

end QuasiInverse

end AlgebraicGeometry.Space

end
