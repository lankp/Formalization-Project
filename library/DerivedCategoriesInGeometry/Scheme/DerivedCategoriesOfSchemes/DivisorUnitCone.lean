/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DivisorCounitTriangle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.DivisorOfDegreeOne

/-!
# The cone of the unit for a divisor

Let $i \colon V \to P$ be the inclusion of an effective Cartier divisor with normal bundle
$\mathcal{N} = i^*\mathcal{O}_P(V)$, and let $E$ be a sheaf on $V$.

## Main results

* `DCAG.Duality.exists_distinguished_properShriek_pushforward`: the cohomology sheaves of
  $i^!i_*E$ are $E$ in degree $0$ and $E \otimes \mathcal{N}$ in degree $1$, as a triangle
  $E \to i^!i_*E \to (E \otimes \mathcal{N})[-1]$.
* `DCAG.Duality.nonempty_cone_unit_properShriek_iso`: the cone of the unit $E \to i^!i_*E$ is
  $(E \otimes \mathcal{N})[-1]$ if $E$ is coherent.

## References

* [Orl05] D. Orlov, *Triangulated categories of singularities and equivalences between
  Landau–Ginzburg models*, Proposition 2.2.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated

universe u

namespace DCAG.Duality

open DCAG.Duality.DerivedPushforward DCAG.Divisors CayleyTrick

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
local notation "adjS" f:max => twistedInverseImageAdjunction f
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

variable {P V : Scheme.{u}} [IsNoetherian P] [IsNoetherian V] (i : V ⟶ P) [IsClosedImmersion i]
  [IsEffectiveCartierDivisor i.ker] (E : V.Modules) [E.IsQuasicoherent]

/-- **The cohomology sheaves of $i^!i_*E$**, for an effective Cartier divisor $i$ with normal bundle
$\mathcal{N}$: they are $E$ in degree $0$ and $E \otimes \mathcal{N}$ in degree $1$, by
$\operatorname{Tor}_k(\mathcal{O}_V, \mathcal{O}_V) = \Lambda^k\mathcal{N}^\vee$. -/
theorem exists_distinguished_properShriek_pushforward :
    ∃ (s : singleQuasiCoherentDegreeZero E ⟶
        (properShriek i).obj ((Rp i).obj (singleQuasiCoherentDegreeZero E)))
      (v : _ ⟶ (singleQuasiCoherentDegreeZero E ⊗ (Lp i).obj (lineSingle (divisorSheaf i.ker)
        (isInvertible_divisorSheaf _)))⟦(-1 : ℤ)⟧) (w : _ ⟶ _),
      Triangle.mk s v w ∈ distTriang (quasiCoherentDerivedCategory V) := by
  obtain ⟨N, ⟨e⟩, a, b, hj⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor i
  obtain ⟨i₀⟩ := nonempty_properShriek_tensorUnit i
  obtain ⟨I, hI, ⟨n⟩⟩ : ∃ (I : P.Modules)
      (hI : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property I),
      Nonempty (N ≅ lineSingle I hI) := by
    obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor (divisorSheaf i.ker) (isInvertible_divisorSheaf _)
    exact ⟨_, _, nonempty_iso_of_tensor_iso (β_ _ _ ≪≫ e) (β_ _ _ ≪≫ d)⟩
  let K := singleQuasiCoherentDegreeZero E
  obtain ⟨Y, _, ⟨y⟩⟩ := exists_iso_single_tensor_pullback i E hI
  let y' : (Lp i).obj N ⊗ K ≅ singleQuasiCoherentDegreeZero Y :=
    whiskerRightIso ((Lp i).mapIso n) K ≪≫ β_ _ _ ≪≫ y
  have := perfect_of_isEffectiveCartierDivisor i
  have := isIso_comparisonMap_of_perfect i ((Rp i).obj K)
  obtain ⟨Q, q, d, hQ⟩ := distinguished_cocone_triangle ((adjQ i).counit.app K)
  obtain ⟨l⟩ := nonempty_push_cone_counit (adjQ i) hj hQ
  obtain ⟨c⟩ := nonempty_iso_single_shift_of_pushforward_iso i (K := Q) (M := Y) (n := 2)
    (l ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso ((Rp i).mapIso y') ≪≫
      (((Rp i).commShiftIso (2 : ℤ)).app _).symm)
  exact exists_distinguished_right_push (adjQ i) (adjS i) i₀ hQ
    (c ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso y'.symm) e

/-- **The cone of the unit** ([Orl05, Proposition 2.2]).  For a coherent sheaf $E$ on an effective
Cartier divisor $i$ with normal bundle $\mathcal{N}$, the cone of $E \to i^!i_*E$ is
$(E \otimes \mathcal{N})[-1]$. -/
theorem nonempty_cone_unit_properShriek_iso [E.IsCoherent] {B : quasiCoherentDerivedCategory V}
    {b : (properShriek i).obj ((Rp i).obj (singleQuasiCoherentDegreeZero E)) ⟶ B}
    {d : B ⟶ (singleQuasiCoherentDegreeZero E)⟦(1 : ℤ)⟧}
    (hB : Triangle.mk ((adjS i).unit.app (singleQuasiCoherentDegreeZero E)) b d ∈ distTriang _) :
    Nonempty (B ≅ (singleQuasiCoherentDegreeZero E ⊗ (Lp i).obj (lineSingle (divisorSheaf i.ker)
      (isInvertible_divisorSheaf _)))⟦(-1 : ℤ)⟧) := by
  obtain ⟨s, v, w, hT⟩ := exists_distinguished_properShriek_pushforward i E
  obtain ⟨Y, _, ⟨y⟩⟩ := exists_iso_single_tensor_pullback i E (isInvertible_divisorSheaf i.ker)
  refine nonempty_cone_unit_iso (adjS i) hT (fun k ↦ ?_)
    (fun k ⟨t, ht⟩ ↦ isIso_of_split_pushforward_single i k t ht) hB
  rw [← cancel_mono (y.hom⟦(-1 : ℤ)⟧'), zero_comp]
  exact eq_zero_of_single_shift_neg _

end DCAG.Duality
