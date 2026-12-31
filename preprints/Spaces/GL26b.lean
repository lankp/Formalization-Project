/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings

/-!
# The numbered results of [GL26b] proved in the second tier

Each numbered result of [GL26b] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometrySpaces` (AxiomMath's algebraic spaces), stated against the
vocabulary of
`library/AlgebraicSpaceTheory/AlgebraicSpaces/Defs.lean` and proved by `sorry`: the challenge of
Lake's comparator
`comparator/Spaces/GL26b.json`, whose solution is `test/Comparator/Spaces/GL26b.lean`.
A theorem is named after the label of its result.  The results not stated are listed, with the
reason, in `preprints/GL26b.todo`.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

namespace GL26b

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.1** (`lem:smooth_if_all_representatives`): a flat morphism `f : Y ⟶ X` of algebraic
spaces, locally of finite presentation, whose base change along every representative
`Spec k ⟶ X` is smooth, is smooth.  The fields are those whose spectra lie in the site.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If the base change of $f$ along every $\operatorname{Spec}(k)\to X$ is smooth
where $k$ is a field, then $f$ is smooth. -/
theorem lem_smooth_if_all_representatives {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f)
    (h : ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom)) :
    IsSmoothHom f := by
  sorry

/-- **Lemma 5.2** (`lem:smooth_if_some_representatives`): for a flat morphism `f : Y ⟶ X` of
algebraic spaces, locally of finite presentation, if every point of `|X|` has a representative
along which the base change of `f` is smooth, then the base change of `f` along every
representative is smooth.  The fields are those whose spectra lie in the site.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If for every $p\in |X|$ there exists a representative
$\operatorname{Spec}(k) \to X$ of $p$ such that the base change of $f$ along
$\operatorname{Spec}(k)\to X$ is smooth, then the base change of $f$ along every
$\operatorname{Spec}(k)\to X$ is smooth where $k$ is a field. -/
theorem lem_smooth_if_some_representatives {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      IsSmoothHom (pullback.snd f x.hom))
    (x' : Representative X) : IsSmoothHom (pullback.snd f x'.hom) := by
  sorry

/-- **Lemma 5.3** (`lem:smooth_characterize`): for a flat morphism `f : Y ⟶ X` of algebraic
spaces, locally of finite presentation, the following are equivalent: `f` is smooth; its base
change along every representative `Spec k ⟶ X` is smooth; every point of `|X|` has a
representative along which its base change is smooth.  The fields are those whose spectra lie in
the site.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  Then the following are equivalent: (1) $f$ is smooth (2) the base change of
$f$ along every $\operatorname{Spec}(k)\to X$ is smooth where $k$ is a field (3) for every
$p\in |X|$ there exists a representative $\operatorname{Spec}(k) \to X$ of $p$ such that the base
change of $f$ along $\operatorname{Spec}(k)\to X$ is smooth. -/
theorem lem_smooth_characterize {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f) :
    List.TFAE [IsSmoothHom f,
      ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom),
      ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
        IsSmoothHom (pullback.snd f x.hom)] := by
  sorry

/-- **Lemma 5.4** (`lem:regular_iff_for_all_field_extensions`): a morphism `f : X ⟶ Spec k` of
algebraic spaces, locally of finite presentation, is smooth if and only if `X ×_k Spec k'` is
regular for every field extension `k'/k`, a morphism `Spec k' ⟶ Spec k` over the base.  The
fields are those whose spectra lie in the site.

Source statement: Let $k$ be a field.  A finitely presented morphism
$f\colon X \to \operatorname{Spec}(k)$ of algebraic spaces is smooth if, and only if,
$X\times_k \operatorname{Spec}(k^\prime)$ is regular for all field extensions $k^\prime/k$. -/
theorem lem_regular_iff_for_all_field_extensions {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS}
    (f : X ⟶ DCAG.AlgebraicSpace.fieldSpace hS hk σ)
    (hfp : IsLocallyOfFinitePresentationHom f) :
    IsSmoothHom f ↔
      ∀ (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k'))) (σ' : Spec (.of k') ⟶ S)
        (t : DCAG.AlgebraicSpace.fieldSpace hS hk' σ' ⟶
          DCAG.AlgebraicSpace.fieldSpace hS hk σ), IsRegularSpace (pullback f t) := by
  sorry

/-- **Remark 5.5** (`rmk:regular_locus_generalization`): the locus of points of a decent algebraic
space `X` at which `X` is regular is stable under generalization.  A Noetherian algebraic space is
decent (Stacks 03JX).

Source statement: Let $X$ be a Noetherian algebraic space.  Recall that the locus of
$x\in |X|$ for which the étale local ring $\mathcal{O}_{X,\overline{x}}$ is regular is stable
under generalization. -/
theorem rmk_regular_locus_generalization {X : AlgebraicSpaces B S hS}
    (hX : IsDecentSpace B S hS X.1) {x x' : Pts X} (h : x ⤳ x')
    (hx' : IsRegularAt B S hS X.1 x') : IsRegularAt B S hS X.1 x := by
  sorry

end

end GL26b
