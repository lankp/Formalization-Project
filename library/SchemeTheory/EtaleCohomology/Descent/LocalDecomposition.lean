/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; statements of the steps, names,
names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.Basic
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# Decompositions of a scheme over an étale neighbourhood of a point

## Main definitions

* `DCAG.EtaleCohomology.HasEtaleLocalDecompositionAt`: over an étale neighbourhood of a point of
  `S`, a scheme `X` over `S` is a disjoint union of schemes over the members of a covering of `X`.

## Main results

* `DCAG.EtaleCohomology.hasPropertyB_of_hasEtaleLocalDecompositionAt`: such decompositions imply
  property (B).
* `DCAG.EtaleCohomology.HasEtaleLocalDecompositionAt.of_isPullback`: they descend along étale
  morphisms.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- Base change of étale morphisms preserves joint surjectivity. -/
instance etale_isJointlySurjectivePreserving :
    Scheme.IsJointlySurjectivePreserving @Etale :=
  Scheme.isJointlySurjectivePreserving @Etale

/-- Let `f : X ⟶ S` be a morphism, `U` an étale covering of `X` and `s ∈ S`. There is an étale
neighbourhood `N` of `s` such that `X ×_S N` is a disjoint union of schemes with morphisms to
members of `U` over `X`. -/
def HasEtaleLocalDecompositionAt {X S : Scheme.{u}} (f : X ⟶ S)
    (U : X.Cover.{u} Scheme.etalePrecoverage) (s : S) : Prop :=
  ∃ (N : EtaleNeighborhood S s) (L : Type u) (T : L → Scheme.{u}) (idx : L → U.I₀)
    (ε : (∐ T) ≅ pullback f N.toBase) (α : ∀ l, T l ⟶ U.X (idx l)),
    ∀ l, α l ≫ U.f (idx l) = Sigma.ι T l ≫ ε.hom ≫ pullback.fst f N.toBase

/-- A morphism `f : X ⟶ Y` has property (B) if `HasEtaleLocalDecompositionAt` holds for `X ×_Y V ⟶
V` at all points, for every étale `V ⟶ Y`. -/
theorem hasPropertyB_of_hasEtaleLocalDecompositionAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ {V : Scheme.{u}} (g : V ⟶ Y) [Etale g]
      (U : (pullback f g).Cover.{u} Scheme.etalePrecoverage) (v : V),
      HasEtaleLocalDecompositionAt (pullback.snd f g) U v) :
    HasPropertyB f := by
  refine hasPropertyB_of_etaleNeighborhood_decomposition f fun {V} g _ U v ↦ ?_
  obtain ⟨N, L, T, idx, ε, α, hα⟩ := h g U v
  let e := pullbackLeftPullbackSndIso f g N.toBase
  obtain ⟨A, e', b, hb⟩ := exists_subordinate_decomposition_of_refinement idx T U.X _ _
    (ε.trans e) α U.f (e.inv ≫ pullback.fst _ _) fun l ↦ by simpa [e] using hα l
  exact ⟨N, e.inv ≫ pullback.fst _ _, by simp [e], by simp [e], A, e', b, hb⟩

/-- Let `X' = X ×_S S'` for an étale morphism `n : S' ⟶ S` with `n s' = s`. If
`HasEtaleLocalDecompositionAt` holds for `X' ⟶ S'` at `s'`, then it holds for `X ⟶ S` at `s`. -/
theorem HasEtaleLocalDecompositionAt.of_isPullback {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {f' : X' ⟶ S'} {a : X' ⟶ X} {n : S' ⟶ S} (H : IsPullback a f' f n) [Etale n]
    (U : X.Cover.{u} Scheme.etalePrecoverage) {s : S} {s' : S'} (hs : n s' = s)
    (h : HasEtaleLocalDecompositionAt f' (U.pullback₁ a) s') :
    HasEtaleLocalDecompositionAt f U s := by
  obtain ⟨N, L, T, idx, ε, α, hα⟩ := h
  have hp := (IsPullback.of_hasPullback f' N.toBase).paste_horiz H
  refine ⟨⟨N.scheme, N.point, N.toBase ≫ n, ?_⟩, L, T, idx, ε.trans hp.isoPullback,
    fun l ↦ α l ≫ pullback.snd a (U.f (idx l)), fun l ↦ ?_⟩
  · rw [Scheme.Hom.comp_apply, N.map_point, hs]
  · have hα' : α l ≫ pullback.fst a (U.f (idx l)) =
        Sigma.ι T l ≫ ε.hom ≫ pullback.fst f' N.toBase := hα l
    refine (Category.assoc _ _ _).trans ((congrArg (α l ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hα').trans ?_)))
    change _ = Sigma.ι T l ≫ (ε.hom ≫ hp.isoPullback.hom) ≫ pullback.fst f (N.toBase ≫ n)
    rw [Category.assoc, Category.assoc, Category.assoc ε.hom, hp.isoPullback_hom_fst]

end DCAG.EtaleCohomology
