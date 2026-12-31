/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/PointsLocallySurjective.lean
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineQuotient/FppfSheafPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings

/-!
# Fppf morphisms are locally surjective on points

## Main results

* `AlgebraicGeometry.isLocallySurjective_points_map_of_fppf`: a surjective flat morphism `U ⟶ M`
  locally of finite presentation of schemes over `S` is a locally surjective morphism of functors of
  points on the big fppf site over `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `f : U ⟶ M` be a surjective flat morphism locally of finite presentation of schemes over
`S`. Every `T`-valued point of `M`, for `T` in the big fppf site over `S`, comes locally from a
point of `U`. -/
theorem isLocallySurjective_points_map_of_fppf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U M : Over S} (f : U ⟶ M)
    [Flat f.left] [LocallyOfFinitePresentation f.left] [Surjective f.left] :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      ((Over.post B.inclusion).op.whiskerLeft (yoneda.map f)) where
  imageSieve_mem {X} s := by
    let p : pullback f.left s.left ⟶ B.inclusion.obj X.left := pullback.snd f.left s.left
    obtain ⟨V, hV, ⟨r⟩⟩ := exists_isCovering_refining_fppfCovering B X.left
      (PreZeroHypercover.singleton.{u} p) (by simp)
    rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff]
    refine B.topology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck ⟨V, rfl, hV⟩)
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    rw [Sieve.overEquiv_iff, Presheaf.imageSieve_apply]
    obtain ⟨q, hq⟩ : ∃ q : B.inclusion.obj (V.X i) ⟶ pullback f.left s.left,
        q ≫ pullback.snd f.left s.left = B.inclusion.map (V.f i) := ⟨r.h₀ i, r.w₀ i⟩
    have hr : (q ≫ pullback.fst f.left s.left) ≫ f.left = B.inclusion.map (V.f i) ≫ s.left := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hq]
    refine ⟨Over.homMk (q ≫ pullback.fst f.left s.left) ?_, Over.OverMorphism.ext hr⟩
    rw [← Over.w f, ← Category.assoc]
    refine (congrArg (· ≫ M.hom) hr).trans ?_
    rw [Category.assoc, Over.w s]
    exact (B.inclusion.map_comp _ _).symm

end AlgebraicGeometry
