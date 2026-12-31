/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.TorDimensionLocus

/-!
# Base change of `f^!` where `f` has finite Tor-dimension

For a cartesian square `Y' = Y ×_X X'` of Noetherian algebraic spaces with `v : X' ⟶ X` flat and
`f : Y ⟶ X` with a compactification `f = p ∘ j`, the base change morphism `Lu^*f^! ⟶ f'^!Lv^*`
(`shriekBaseChange`) restricts to an isomorphism on every open subspace of `Y'` on which `f'` has
finite Tor-dimension ([Nee23, Proposition 11.13 (i)]).  For `f'` of finite Tor-dimension it is an
isomorphism: [GL26, Lemma 2.23], first part, case (1).

The morphism is an isomorphism followed by the restriction to `Y'` of the base change map of the
square of `p` and `v`.  As `Y'` is open in the base change of the compactification,
[Nee23, Theorem 6.10] applies.

## Main results

* `DCAG.Duality.isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension`
* `DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`

## References

* [GL26, Lemma 2.23]
* [Nee23, Theorem 6.10, Proposition 11.13]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'}

variable (sq : IsPullback u f' f v) (c : Compactification f)

/-- **[Nee23, Proposition 11.13 (i)]** for Noetherian algebraic spaces: in a cartesian square with
`v` flat, let `ι : W₀ ⟶ Y'` be an open subspace on which `f'` has finite Tor-dimension.  Then `Lι^*`
sends the base change morphism `Lu^*f^!E ⟶ f'^!Lv^*E` to an isomorphism, for every `E ∈ D_qc(X)`.

Source statement: The map `θ(⋄) : u^*g^! ⟶ f^!v^*` is an isomorphism if […] `f` is of finite
Tor-dimension.  More generally: if `u' : U ⟶ W` is a map whose image lies in the subset of `W` on
which `f` is of finite Tor-dimension, then `u'^*θ(⋄) : u'^*u^*g^! ⟶ u'^*f^!v^*` is an isomorphism.

The source takes any map `u' : U ⟶ W` with image in the set on which `f` is of finite
Tor-dimension; here it is the inclusion of an open subspace `W₀`.  The printed form follows by
pulling back further along `U ⟶ W₀`, since that set is open by [Nee23, Corollary 5.15]. -/
@[paper Nee23 "11.13" "(i), Noetherian algebraic spaces"]
theorem isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension {W₀ : AlgebraicSpaces B S hS}
    (hXN : IsNoetherian B S hS X.1) (hX'N :
      IsNoetherian B S hS X'.1)
    (hvf : IsFlat B S hS v.hom) (ι : W₀ ⟶ Y') (hι : IsOpenImmersion B S hS ι.hom)
    (hιf : HasFiniteTorDimension (ι ≫ f')) (E : (AlgebraicSpace.Dqc X).FullSubcategory) :
    IsIso ((pullQc ι).map ((shriekBaseChange sq c hXN hX'N hvf).app E)) := by
  have hγ := (baseChange_of_isOpenImmersion (IsPullback.of_hasPullback c.p v)
    (c.isQcqsHom_p hXN.1 hXN.2.1) c.isProper_p hXN hX'N hvf
    (ι ≫ compactificationBaseChangeJ sq c)
    (isOpenImmersion_comp B S hS _ _ hι (compactificationBaseChange sq c).isOpenImmersion_j)
    (by rwa [Category.assoc, pullback.lift_snd])).1 E
  have hγ' := (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso ι
    (compactificationBaseChangeJ sq c)) _).2 hγ
  exact isIso_map_shriekBaseChange_app sq c hXN hX'N hvf (c.isQcqsHom_p hXN.1 hXN.2.1)
    (pullQc ι) E hγ'

/-- **Lemma 2.23, first part, case (1)** (`lem:neeman188`; [Nee23, Proposition 11.13 (i)]): in a
cartesian square of Noetherian algebraic spaces with `v` flat and the base change `f'` of `f` of
finite tor-dimension, and for a compactification `c` of `f` defining `f^!`, the base change morphism
`Lu^*f^! ⟶ f'^!Lv^*` (`shriekBaseChange`) is an isomorphism on all of `D_qc(X)`.

Source statement: Consider a 2-fibered square in `(Sp/S)_{Noeth,sep,fp}` […] where `u`, `v` are
flat.  Then the base change morphism `Lu^*g^! ⟶ f^!Lv^*` is an isomorphism if […] `f` is of finite
tor-dimension.

The source takes the four morphisms in `(Sp/S)_{Noeth,sep,fp}` and `u` flat.  Of these hypotheses
only that `X` and `X'` are Noetherian is needed.

For quasi-compact quasi-separated spaces finite tor-dimension means that the complexes `Lf^*M`, for
`M` quasi-coherent, have cohomology in one bounded range of degrees
(`DCAG.RelativelyPerfect.HasGlobalFiniteTorDimension`, [GL26, Remark 4.2 (4)]), by
`DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension`. -/
@[paper GL26 "lem:neeman188" "(first part, (1))"]
theorem isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
    (hXN : IsNoetherian B S hS X.1) (hX'N :
      IsNoetherian B S hS X'.1)
    (hvf : IsFlat B S hS v.hom) (hftd : HasFiniteTorDimension f')
    (E : (AlgebraicSpace.Dqc X).FullSubcategory) :
    IsIso ((shriekBaseChange sq c hXN hX'N hvf).app E) :=
  (NatIso.isIso_map_iff (pullQcIdIso Y') _).1
    (isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension sq c hXN hX'N hvf (𝟙 Y')
      (isOpenImmersion_of_isIso B S hS _) (by rwa [Category.id_comp]) E)

end DCAG.Duality
