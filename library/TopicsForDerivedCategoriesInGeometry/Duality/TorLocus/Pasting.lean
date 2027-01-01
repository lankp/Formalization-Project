/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.FlatBoundedBaseChange

/-!
# Base change after a flat morphism from a source of finite Tor-dimension

Consider cartesian squares of Noetherian algebraic spaces
```
U --u'--> W --u--> X
|e        |f       |g
v         v        v
V --v'--> Y --v--> Z
```
with `g` proper, `v` and `v'` flat and `e` of finite Tor-dimension.  Then `Lu'^*` takes the base
change map `Φ : Lu^*g^× ⟶ f^×Lv^*` of the right square to an isomorphism, on all of `D_qc(Z)`.

The base change maps of the left square and of the rectangle are isomorphisms
(`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`), and the map of the rectangle is `Lu'^*Φ`
followed by the map of the left square (`upperTimesBaseChange_paste_app`, [Stacks, Tag 0E5F]).

## Main results

* `isIso_pullQc_map_upperTimesBaseChange_app`: let the base change of `f` along a flat morphism be
  perfect; then the base change map of `g^×`, for `g` proper, becomes an isomorphism on that base
  change ([Nee23, Lemma 6.2]).

## Implementation notes

That `e` has finite Tor-dimension is expressed by `Space.IsPerfect`; the two agree for morphisms of
finite type of locally Noetherian spaces ([Stacks, Tag 0687]).

## References

* [Nee23, Lemmas 5.20 and 6.2]
* [Stacks, Tags 0687 and 0E5F]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U W X V Y Z : AlgebraicSpaces B S hS} {u' : U ⟶ W} {e : U ⟶ V} {v' : V ⟶ Y} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **Lemma 6.2**, for Noetherian algebraic spaces: in cartesian squares `U = W ×_Y V` and
`W = X ×_Z Y` with `g : X ⟶ Z` proper, `v : Y ⟶ Z` and `v' : V ⟶ Y` flat and `e : U ⟶ V` perfect,
`Lu'^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` of the right square is an isomorphism for every
`E ∈ D_qc(Z)`.

Source statement: Suppose we are given a diagram of 2-cartesian squares of quasi-compact,
quasi-separated stacks […]. Assume `Y` and `Z` have quasi-affine diagonals and satisfy Thomason's
condition, the category `D_qc(X)` is compactly generated, the morphisms `f` and `g` are
quasi-proper, the morphism `g` is concentrated and pseudo-coherent, `v'` and `v` are flat and `e` is
of finite Tor-dimension. If `Φ : u^*g^× ⟶ f^×v^*` is the base-change map of the square […] then
`u'^*Φ : u'^*u^*g^× ⟶ u'^*f^×v^*` is an isomorphism.

The hypotheses on diagonals, Thomason's condition and compact generation hold for Noetherian
algebraic spaces.  A proper morphism of Noetherian spaces is quasi-proper, concentrated and
pseudo-coherent, and for the proper morphism `e` perfect means of finite Tor-dimension
([Stacks, Tag 0687]). -/
@[paper Nee23 "6.2" "for Noetherian algebraic spaces"]
theorem isIso_pullQc_map_upperTimesBaseChange_app (sq : IsPullback u f g v)
    (sq' : IsPullback u' e f v') (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS X.1) (hZN :
      IsNoetherian B S hS Z.1)
    (hYN : IsNoetherian B S hS Y.1) (hVN :
      IsNoetherian B S hS V.1)
    (hvf : IsFlat B S hS v.hom) (hv'f : IsFlat B S hS v'.hom)
    (he : Space.IsPerfect B S hS e.hom) (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc u').map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN hfp
  have hf : IsQcqsHom f := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  have hvv'f : IsFlat B S hS (v' ≫ v).hom :=
    isFlat_comp B S hS V.2 Y.2 Z.2 v'.hom v.hom hv'f hvf
  -- the rectangle and the left square, whose base changes `e` are perfect
  have ho := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect (sq'.paste_horiz sq) hg hgp
    hXN hZN hVN hvv'f he E
  have hl := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq' hf hfp hWN hYN hVN hv'f
    he ((pullQc v).obj E)
  rw [upperTimesBaseChange_paste_app sq sq' hg hYN.1 hYN.2.1 hVN.1 hVN.2.1 hvf hv'f hvv'f E]
    at ho
  have h₁ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso u' u).app _).inv)) ho
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (IsIso.comp_isIso' hl
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso v' v).app E).hom)) h₁

end DCAG.Duality

#print axioms DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app
