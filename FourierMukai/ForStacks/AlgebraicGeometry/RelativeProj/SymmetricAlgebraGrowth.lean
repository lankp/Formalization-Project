/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.ProjectiveBundle.Projective
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.CohomologyGrowth
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundleProper
public import StacksFrontier.AlgebraicGeometry.SymmetricSituation.DegreeOneGeneration
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension

/-!
# Growth of the cohomology of the pieces of a graded module over a symmetric algebra

For a coherent module $V$ on a proper scheme $X$ over a field $k$, one integer $N$ satisfies
$\dim_k H^p(X, \mathcal{M}_m) = O(m^N)$ for every $p$ and every graded
$\operatorname{Sym}(V)$-module $\mathcal{M}$ of finite type with quasi-coherent pieces.  This is
the estimate in the proof of [Lan26l, Theorem 5.5] (`thm:global_growth`).

## Main results

* `AlgebraicGeometry.exists_isBigO_finrank_cohomologyOverField_piece_symmetricAlgebra`: the
  estimate.

## References

* [Lan26l], the proof of Theorem 5.5 (`thm:global_growth`)
* [Stacks, Tag 0B3U]

## Tags

symmetric algebra, projective bundle, polynomial growth
-/

public section

open CategoryTheory Filter Asymptotics
open Stacks.RelativeProj Stacks.RelativeProj.Situation

universe u

namespace AlgebraicGeometry

/-- Let $X$ be a proper scheme over a field $k$ and $V$ a quasi-coherent module of finite type on
$X$, that is, a coherent one.  There is an integer $N$ such that $\dim_k H^p(X, \mathcal{M}_m) =
O(m^N)$ for every $p$ and every graded $\operatorname{Sym}(V)$-module $\mathcal{M}$ of finite type
with quasi-coherent pieces: `isBigO_finrank_cohomologyOverField_piece` for $\operatorname{Sym}(V)$,
which is generated in degree one, and any $N \ge \dim \operatorname{Proj}_X(\operatorname{Sym}(V))$.
The projection of this relative Proj is projective, hence proper
(`Stacks.RelativeProj.isProjective_projectiveBundleToBase`). -/
theorem exists_isBigO_finrank_cohomologyOverField_piece_symmetricAlgebra (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (V : X.Modules) [V.IsQuasicoherent]
    [V.IsFiniteType] :
    ∃ N : ℕ, ∀ (M : SheafOfModules.GradedModule.{u, u, u} (Scheme.Modules.symmetricAlgebra X V))
      [∀ n : ℤ, (M.piece n).IsQuasicoherent] [M.IsFiniteType] (p : ℕ),
      (fun m : ℕ ↦ (Module.finrank k (cohomologyOverField k f (M.piece m) p) : ℝ)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ N := by
  let s := symmetricSituationOfQuasicoherent X V
  let g : s.base ⟶ Spec (.of k) := f
  have : IsProper g := ‹IsProper f›
  have : IsProper (relativeProjToBase s) := (isProjective_projectiveBundleToBase V).isProper
  obtain ⟨N, hN⟩ := exists_natCast_le_of_ne_top
    (topologicalKrullDim_ne_top_of_isProper k (relativeProjToBase s ≫ g))
  refine ⟨N, fun M hM hM' p ↦ ?_⟩
  let M' : SheafOfModules.GradedModule.{u, u, u} s.algebra := M
  have : ∀ n : ℤ, (M'.piece n).IsQuasicoherent := hM
  have : M'.IsFiniteType := hM'
  exact isBigO_finrank_cohomologyOverField_piece k g
    (isDegreeZeroFiniteType_symmetricSituationOfQuasicoherent X V)
    (isFiniteTypeOverDegreeZero_symmetricSituationOfQuasicoherent X V)
    (fun W ↦ isLocallyDegreeOneGenerated_symmetricSituation X V _ W.1) N hN M' p

end AlgebraicGeometry
