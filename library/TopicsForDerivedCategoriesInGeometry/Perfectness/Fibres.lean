/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.ResidueCube
public import TopicsForDerivedCategoriesInGeometry.Perfectness.CharacterizationTfae
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.FlatDescent

/-!
# Perfectness on the fibres of a morphism

Let `f : Y ⟶ X` be a finitely presented morphism of algebraic spaces with `Y` Noetherian.  An object
of `Dᵇ_coh(Y)` whose derived restriction to every fibre of `f` is perfect is itself perfect.

## Main results

* `DCAG.Perfectness.perf_of_forall_perf_pull_fibre`: perfectness on fibres
  (`lem:perf_by_fibers_of_morphism`).

## References

* [GL26b, Lemma 5.9]
* [GL26, Lemma 2.8 and Proposition 3.12]
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 0EMV](https://stacks.math.columbia.edu/tag/0EMV)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

namespace DCAG.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Lemma 5.9** (`lem:perf_by_fibers_of_morphism`).  Let `f : Y ⟶ X` be a finitely presented
morphism of algebraic spaces with `Y` Noetherian and `E ∈ Dᵇ_coh(Y)`.  If every point `p` of `X` has
a representative `t : Spec k ⟶ X` such that the derived pullback of `E` to `Y ×_X Spec k` is
perfect, then `E` is perfect.

Source statement: Let $f\colon Y \to X$ be a finitely presented morphism of Noetherian algebraic
spaces.  For each $p\in |X|$, denote by $t_p\colon \operatorname{Spec}(\kappa(p)) \to X$ the
canonical morphism from the residue field of $p$, and by
$t^\prime_p\colon Y\times_X \operatorname{Spec}(\kappa(p)) \to Y$ the morphism obtained by base
change along $t_p$.  If $E\in D^b_{\operatorname{coh}}(Y)$ satisfies
$\mathbf{L}(t^\prime_p)^\ast E\in \operatorname{Perf}(Y\times_X \operatorname{Spec}(\kappa(p)))$ for
all $p\in |X|$, then $E\in \operatorname{Perf}(Y)$.

The statement allows any representative of `p`; the canonical morphism `t_p` is one
(`DCAG.Openness.residueRepresentative`).  It does not assume that `X` is Noetherian.  So it
implies the printed one. -/
@[paper GL26b "lem:perf_by_fibers_of_morphism"]
theorem perf_of_forall_perf_pull_fibre
    (hY : IsNoetherianSpace Y) (f : Y ⟶ X) (hf : IsFinitePresentation B S hS f.hom)
    {E : D B S hS Y} (hE : DbCoh Y E)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      Perf (pullback f x.hom) ((pull (pullback.fst f x.hom)).obj E)) : Perf Y E := by
  refine ((perf_tfae hY.1 hY.2.1 hE.1 hE.2).out 1 5).2 fun q ↦ ?_
  obtain ⟨x, hx, hperf⟩ := h (ptsMap f q)
  -- the fibre is Noetherian
  have hF : IsNoetherianSpace (pullback f x.hom) :=
    isNoetherian_of_isFinitePresentation B S hS B.contains_terminal (pullback.snd f x.hom).hom
      (pullback f x.hom).2
      x.space.2 ((isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
        (IsPullback.of_hasPullback f x.hom) hf) (BaseChange.isNoetherianSpace_space x)
  -- a point `q'` of the fibre over `q`
  obtain ⟨q', hq', -⟩ := exists_point_of_isPullback B S hS (IsPullback.of_hasPullback f x.hom) q
    (AlgebraicSpace.tautological hS x.contained x.toBase).point
    (hx.symm.trans (congrArg Representative.point (AlgebraicSpace.ofHom_hom x)).symm)
  -- the canonical morphism `b` at `q'`; the composite represents `q`
  let b := Openness.residueRepresentative hF.2.1 q'
  have hb : b.Represents q' := Openness.residueRepresentative_represents hF.2.1 q'
  let c : b.space ⟶ Y := b.hom ≫ pullback.fst f x.hom
  have hbq : ptsMap b.hom (AlgebraicSpace.tautological hS b.contained b.toBase).point = q' :=
    (congrArg Representative.point (AlgebraicSpace.ofHom_hom b)).trans hb
  have hc : (AlgebraicSpace.ofHom c).Represents q :=
    AlgebraicSpace.ofHom_represents_of_mem_range c
      ⟨(AlgebraicSpace.tautological hS b.contained b.toBase).point,
      (congrFun (pointsMap_comp B S hS _ _ _) _).trans ((congrArg _ hbq).trans hq')⟩
  refine ⟨AlgebraicSpace.ofHom c, hc, ?_⟩
  rw [AlgebraicSpace.hom_ofHom]
  exact dbqc_of_iso ((BaseChange.pullComp B S hS b.hom (pullback.fst f x.hom)).app E).symm
    (dbqc_of_perf (BaseChange.isNoetherianSpace_space b).1 (perf_pull b.hom hperf))

end DCAG.Perfectness
