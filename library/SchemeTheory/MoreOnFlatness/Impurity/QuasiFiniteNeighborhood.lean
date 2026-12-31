/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Impurity/QuasiFiniteNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityAscent
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityDescent
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Open.Generizing
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus

/-!
# Quasi-finite impurities

Let `D` be an impurity of a module over the point `s`, with test family `T ⟶ S` and `t` in
`T` over `s`.  If `T ⟶ S` is quasi-finite at `t`, then there is an impurity over an elementary étale
neighbourhood of `s`.

## Main results

* `AlgebraicGeometry.exists_isImpurity_elementaryEtaleNeighborhood_of_quasiFiniteAt`

## References

* [Stacks Project, Tag 05J0](https://stacks.math.columbia.edu/tag/05J0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Let `Q` be an open neighbourhood of `t` in `T`.  If some elementary étale neighbourhood `U` of
`s` and some open of `Q ×_S U` finite over `U` with only one point `v` over the distinguished point
of `U` exist, with `v` over `t`, then there is an impurity over `U`. -/
private theorem exists_isImpurity_of_finiteNeighborhoodAt (P : PrePureSituation.{u})
    (D : ImpurityDiagram P) (hD : IsImpurity P D) (Q : D.T.Opens) (htQ : D.t ∈ Q)
    (N : DCAG.Flatness.FiniteNeighborhoodAt (Q.ι ≫ D.g) (⟨D.t, htQ⟩ : Q.toScheme)) :
    ∃ (D' : ImpurityDiagram P) (hD' : Etale D'.g), IsImpurity P D' ∧
      EtaleNeighborhood.IsElementary
        ({ scheme := D'.T
           point := D'.t
           toBase := D'.g
           etale_toBase := hD'
           map_point := D'.mapsToChosenPoint } : EtaleNeighborhood P.S P.s) := by
  let u := pullback.snd (Q.ι ≫ D.g) N.neighborhood.toBase
  obtain ⟨hfin, ⟨v, hv, hvuniq⟩, hvspec⟩ := N.spec
  let p : N.openSubscheme.toScheme ⟶ D.T :=
    N.openSubscheme.ι ≫ pullback.fst (Q.ι ≫ D.g) N.neighborhood.toBase ≫ Q.ι
  have hp : p v = D.t := congrArg Q.ι (hvspec v hv).1
  have hpu : (N.openSubscheme.ι ≫ u) ≫ N.neighborhood.toBase = p ≫ D.g := by
    simp only [p, u, Category.assoc, ← pullback.condition]
  have : IsFinite (N.openSubscheme.ι ≫ u) := hfin
  obtain ⟨v', hv', y, hy, hE⟩ := exists_isImpurity_restrict hD p hp
  refine ⟨(D.restrict p hv' hp hy).map (N.openSubscheme.ι ≫ u) N.neighborhood.toBase hpu,
    inferInstance, isImpurity_map hE _ _ hpu fun y hy ↦ hvuniq y (hy.trans hv), ?_⟩
  refine (EtaleNeighborhood.isElementary_iff _).mpr ?_
  change IsIso (N.neighborhood.toBase.residueFieldMap ((N.openSubscheme.ι ≫ u) v))
  rw [hv]
  exact (EtaleNeighborhood.isElementary_iff N.neighborhood).mp N.elementary

/-- If there is an impurity whose test family is quasi-finite at the point over `s`, then there is
an impurity over an elementary étale neighbourhood of `s`. -/
@[stacks 05J0]
theorem exists_isImpurity_elementaryEtaleNeighborhood_of_quasiFiniteAt
    (P : PrePureSituation.{u})
    (h : ∃ D : ImpurityDiagram P, IsImpurity P D ∧ quasiFiniteAt D.g D.t) :
    ∃ (D : ImpurityDiagram P) (hD : Etale D.g), IsImpurity P D ∧
      EtaleNeighborhood.IsElementary
        ({ scheme := D.T
           point := D.t
           toBase := D.g
           etale_toBase := hD
           map_point := D.mapsToChosenPoint } : EtaleNeighborhood P.S P.s) := by
  obtain ⟨D, hD, hqf⟩ := h
  have htQ : D.t ∈ quasiFiniteLocus D.g := (mem_quasiFiniteLocus_iff D.g D.t).2 hqf
  have hiso : IsIsolatedPoint (((quasiFiniteLocus D.g).ι ≫ D.g).asFiber
      (⟨D.t, htQ⟩ : (quasiFiniteLocus D.g).toScheme)) :=
    ((quasiFiniteAt_tfae ((quasiFiniteLocus D.g).ι ≫ D.g)
        (⟨D.t, htQ⟩ : (quasiFiniteLocus D.g).toScheme)).out 1 2).mp
      ((forall_quasiFiniteAt_iff ((quasiFiniteLocus D.g).ι ≫ D.g)).2
        ⟨inferInstance, inferInstance⟩ _)
  exact exists_isImpurity_of_finiteNeighborhoodAt P D hD (quasiFiniteLocus D.g) htQ
    (DCAG.Flatness.finiteNeighborhoodAt ((quasiFiniteLocus D.g).ι ≫ D.g) _ hiso)

end AlgebraicGeometry
