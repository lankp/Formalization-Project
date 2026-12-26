/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Cohomology.LerayDegeneration
public import FourierMukai.ForStacks.AlgebraicGeometry.CohomologyGrowth
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.DegreePushforward
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.ModuleSheafCoherent
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.ModuleSheafTwist
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.RelativelyAmple
public import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Projective

/-!
# Growth of the cohomology of the pieces of a graded module

Let $X$ be a proper scheme over a field $k$ and $\mathcal{A}$ a quasi-coherent graded algebra on
$X$, generated in degree one, with $\mathcal{A}_0$ finite over $\mathcal{O}_X$ and $\mathcal{A}$ of
finite type over $\mathcal{A}_0$, and let $P$ be its relative Proj.  If $\dim P \le N$, then
$\dim_k H^p(X, \mathcal{M}_m) = O(m^N)$ for every $p$ and every graded $\mathcal{A}$-module
$\mathcal{M}$ of finite type with quasi-coherent pieces.  This is a step of the proof of
[Lan26l, Theorem 5.5] (`thm:global_growth`), where $\mathcal{A}$ is a symmetric algebra.

## Main results

* `AlgebraicGeometry.isBigO_finrank_cohomologyOverField_piece`: the estimate.

## Implementation notes

The derived categories are the standard model.

## References

* [Lan26l], Lemma 5.4 (`lem:proper_field_estimates_cohomology`) and the proof of Theorem 5.5
  (`thm:global_growth`)
* [Stacks, Tags 01F2, 02O1, 0AG7]

## Tags

graded module, relative Proj, polynomial growth
-/

public section

open CategoryTheory Opposite TopologicalSpace Filter Asymptotics
open Stacks.RelativeProj Stacks.RelativeProj.Situation
open Stacks.AlgebraicGeometry.AmpleTwistAcyclicity

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {s : Situation.{u}} (f : s.base ⟶ Spec (.of k)) [IsProper f]

/-- Let $X$ be a proper scheme over a field $k$ and $\mathcal{A}$ a quasi-coherent graded algebra on
$X$, generated in degree one, with $\mathcal{A}_0$ finite over $\mathcal{O}_X$ and $\mathcal{A}$ of
finite type over $\mathcal{A}_0$, and let $\pi \colon P \to X$ be its relative Proj, which is proper
over $X$ (`Stacks.RelativeProj.Situation.isProper_relativeProjToBase_of_isDegreeZeroFiniteType`,
[Stacks, Tag 0800]).  If $\dim P \le N$, then $\dim_k H^p(X, \mathcal{M}_m) = O(m^N)$ for every $p$
and every graded $\mathcal{A}$-module $\mathcal{M}$ of finite type with quasi-coherent pieces.  For
$m \gg 0$,

* $\mathcal{M}_m \cong \pi_*(\mathcal{M}(m))^{\sim}$
  (`Stacks.RelativeProj.Situation.exists_forall_isIso_degreePushforwardHom`);
* $(\mathcal{M}(m))^{\sim} \cong \widetilde{\mathcal{M}} \otimes \mathcal{O}(1)^{\otimes m}$ has no
  higher direct images along $\pi$, as $\mathcal{O}(1)$ is ample relative to $\pi$
  (`Stacks.AlgebraicGeometry.AmpleTwistAcyclicity`, [Stacks, Tag 02O1]);
* so the Leray spectral sequence of $\pi$ ([Stacks, Tag 01F2]) degenerates and
  $H^p(X, \mathcal{M}_m) \cong H^p(P, \widetilde{\mathcal{M}} \otimes \mathcal{O}(1)^{\otimes m})$
  (`AlgebraicGeometry.nonempty_iso_cohomologyOverField_pushforward_of_isZero`), whose
  dimension is $O(m^N)$ by [Lan26l, Lemma 5.4]
  (`AlgebraicGeometry.isBigO_finrank_cohomologyOverField_tensorPow`). -/
theorem isBigO_finrank_cohomologyOverField_piece
    (h₀ : s.IsDegreeZeroFiniteType) (h₁ : s.IsFiniteTypeOverDegreeZero)
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1)
    (N : ℕ)
    (hN : topologicalKrullDim (relativeProj s) ≤ (N : WithBot ℕ∞))
    (M : SheafOfModules.GradedModule.{u, u, u} s.algebra)
    [∀ n : ℤ, (M.piece n).IsQuasicoherent] [M.IsFiniteType] (p : ℕ) :
    (fun m : ℕ ↦ (Module.finrank k (cohomologyOverField k f (M.piece m) p) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ N := by
  have := isProper_relativeProjToBase_of_isDegreeZeroFiniteType s h₀ h₁
  have := s.isInvertibleModule_twistSheaf hgen 1
  have : IsLocallyNoetherian s.base := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace s.base := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian s.base := {}
  let g := relativeProjToBase s ≫ f
  have := isCoherent_moduleSheaf M h₀ h₁ hgen
  let F := moduleSheaf (leftModule M)
  obtain ⟨m₀, hm₀⟩ := exists_forall_isIso_degreePushforwardHom h₀ h₁ hgen M
  obtain ⟨n₀, hn₀⟩ := exists_isZero_rightDerivedPlus_pushforward_tensorPowModule
    (relativeProjToBase s) F (twistSheaf s 1) (isRelativelyAmple_twistSheaf_one h₁ hgen)
  refine (isBigO_finrank_cohomologyOverField_tensorPow k g (twistSheaf s 1) F N
    (le_trans ?_ hN) p).congr' ?_ .rfl
  · exact topologicalKrullDim_subspace_le _ _
  · filter_upwards [eventually_ge_atTop (max m₀.toNat n₀)] with m hm
    obtain ⟨e⟩ := nonempty_moduleSheaf_shift_iso (leftModule M) hgen m
    have h1 := hm₀ m (by lia)
    have hz (q : ℕ) (hq : 0 < q) := (hn₀ m q (by lia) hq).of_iso
      (((Scheme.Modules.pushforward (relativeProjToBase s)).rightDerivedPlus (q : ℤ)).mapIso e)
    refine congrArg Nat.cast ?_
    refine (finrank_cohomologyOverField_eq_of_iso k g e p).symm.trans ?_
    obtain ⟨e'⟩ := nonempty_iso_cohomologyOverField_pushforward_of_isZero k
      (relativeProjToBase s) f _ hz p
    refine e'.toLinearEquiv.finrank_eq.trans ?_
    exact (finrank_cohomologyOverField_eq_of_iso k f
      (@asIso _ _ _ _ (degreePushforwardHom (leftModule M) m) h1) p).symm

end AlgebraicGeometry
