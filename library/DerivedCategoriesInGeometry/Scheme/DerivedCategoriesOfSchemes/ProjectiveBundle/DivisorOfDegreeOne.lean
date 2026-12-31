/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ClosedImmersionModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DivisorCounitTriangle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DivisorUnitTriangle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.ProjectiveLineBundle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentBaseChange
public import SchemeTheory.Divisors.MorphismDivisorClass
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
import Preliminaries.Categories.Monoidal.AdjunctionUnit

/-!
# Divisors of degree one in a projective line bundle

Let $\varpi \colon P \to S$ be a projective line bundle and $\iota \colon H \to P$ an effective
Cartier divisor of class $\varpi^*\nu \otimes \mathcal{O}(1)$, with projection $\pi$ to $S$.

## Main results

* `DCAG.Duality.exists_distinguished_unit_of_isEffectiveCartierDivisor`: the triangle
  $\mathcal{O}(-V) \to \mathcal{O} \to i_*\mathcal{O}_V$ of an effective Cartier divisor.
* `DCAG.Duality.isIso_unit_app_of_degree_one`: $K \cong \mathbf{R}\pi_*\mathbf{L}\pi^*K$.
* `DCAG.Duality.isZero_of_isZero_pushforward_of_degree_one`: a complex $K$ on $H$ with
  $\mathbf{R}\pi_*K = 0 = \mathbf{R}\pi_*(K \otimes \mathcal{O}(1))$ is zero.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated

universe u

namespace DCAG.Duality

open DerivedPushforward DCAG.Divisors

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- **The triangle of an effective Cartier divisor**, with the unit $\mathcal{O} \to
i_*\mathbf{L}i^*\mathcal{O}$ as its second morphism. -/
theorem exists_distinguished_unit_of_isEffectiveCartierDivisor {V P : Scheme.{u}} [CompactSpace P]
    (i : V ⟶ P) [IsClosedImmersion i] [IsEffectiveCartierDivisor i.ker] :
    ∃ (N : quasiCoherentDerivedCategory P) (_ : Nonempty (N ⊗ lineSingle (divisorSheaf i.ker)
      (isInvertible_divisorSheaf _) ≅ 𝟙_ _)) (a : N ⟶ 𝟙_ _)
      (b : (Rp i).obj ((Lp i).obj (𝟙_ _)) ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk a ((adjQ i).unit.app (𝟙_ _)) b ∈ distTriang (quasiCoherentDerivedCategory P) := by
  obtain ⟨I, hI, ⟨e⟩, B, F, ⟨eB⟩, ⟨eF⟩, f, g, w, h⟩ :=
    exists_shortExact_ker_of_isEffectiveCartierDivisor i ‹_›
  have := AlgebraicGeometry.isQuasicoherent_of_isInvertible I
  have hB : (𝟙_ P.Modules).IsQuasicoherent :=
    have := isInvertible_tensorUnit P
    AlgebraicGeometry.isQuasicoherent_of_isInvertible _
  have hV : (𝟙_ V.Modules).IsQuasicoherent :=
    have := isInvertible_tensorUnit V
    AlgebraicGeometry.isQuasicoherent_of_isInvertible _
  have : B.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent P.ringCatSheaf).prop_of_iso eB.symm hB
  have : F.IsQuasicoherent := (SheafOfModules.isQuasicoherent P.ringCatSheaf).prop_of_iso eF.symm
    (DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _)
  obtain ⟨a, b, hT⟩ := exists_distinguished_unit_of_shortExact i eB eF h
  exact ⟨singleQuasiCoherentDegreeZero I,
    nonempty_lineSingle_tensor_unit hI (isInvertible_divisorSheaf _) e, a, b, hT⟩

section DegreeOne

variable {P S H : Scheme.{u}} [CompactSpace S] {ϖ : P ⟶ S} {L : P.Modules}
  (h : IsProjectiveLineBundle ϖ L) (ι : H ⟶ P) [IsClosedImmersion ι]
  [QuasiCompact ϖ] [QuasiSeparated ϖ]
include h

/-- A complex $K$ on a closed subscheme $\iota \colon H \to P$ with $\mathbf{R}\pi_*K = 0 =
\mathbf{R}\pi_*(K \otimes \iota^*\mathcal{O}(1))$ is zero, where $\pi$ is the projection to $S$. -/
theorem isZero_of_isZero_pushforward_of_degree_one [QuasiSeparatedSpace S] {π : H ⟶ S}
    [QuasiCompact π] [QuasiSeparated π] (hπ : ι ≫ ϖ = π) (K : quasiCoherentDerivedCategory H)
    (h₀ : IsZero ((Rp π).obj K))
    (h₁ : IsZero ((Rp π).obj (K ⊗ (Lp ι).obj (lineSingle L h.isInvertible)))) : IsZero K := by
  subst hπ
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace ϖ
  refine isZero_of_isZero_pushforward_of_isAffineHom ι (h.isZero_of_isZero_pushforward _
    (h₀.of_iso ((pushforwardCompIso ι ϖ).app K)) ?_)
  exact h₁.of_iso ((Rp ϖ).mapIso (CayleyTrick.pushTensorIso (adjQ ι) K _) ≪≫
    (pushforwardCompIso ι ϖ).app _)

/-- Let $H$ be an effective Cartier divisor of class $\varpi^*\nu \otimes \mathcal{O}(1)$ in a
projective line bundle.  Then $K \to \mathbf{R}\pi_*\mathbf{L}\pi^*K$ is an isomorphism for the
projection $\pi$ of $H$. -/
theorem isIso_unit_app_of_degree_one [IsEffectiveCartierDivisor ι.ker] {π : H ⟶ S}
    [QuasiCompact π] [QuasiSeparated π] (hπ : ι ≫ ϖ = π) {ν ν' : quasiCoherentDerivedCategory S}
    (eν : ν ⊗ ν' ≅ 𝟙_ _) (k : lineSingle (divisorSheaf ι.ker) (isInvertible_divisorSheaf _) ≅
      (Lp ϖ).obj ν ⊗ lineSingle L h.isInvertible) (K : quasiCoherentDerivedCategory S) :
    IsIso ((adjQ π).unit.app K) := by
  subst hπ
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace ϖ
  obtain ⟨N, ⟨e⟩, a, b, hT⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor ι
  obtain ⟨L', ⟨eL⟩⟩ : ∃ L', Nonempty (lineSingle L h.isInvertible ⊗ L' ≅ 𝟙_ _) := by
    obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor L h.isInvertible
    exact ⟨_, ⟨β_ _ _ ≪≫ d⟩⟩
  obtain ⟨n⟩ : Nonempty (N ≅ (Lp ϖ).obj ν' ⊗ L') := by
    refine nonempty_iso_of_tensor_iso (β_ _ _ ≪≫ e) (whiskerRightIso k _ ≪≫
      tensorInverseIso ?_ eL)
    exact Functor.Monoidal.μIso (Lp ϖ) _ _ ≪≫ (Lp ϖ).mapIso eν ≪≫
      (Functor.Monoidal.εIso (Lp ϖ)).symm
  have hN : IsZero ((Rp ϖ).obj N) :=
    (CayleyTrick.isZero_push_pull_tensor (adjQ ϖ) (h.isZero_pushforward_inv eL) ν').of_iso
      ((Rp ϖ).mapIso n)
  have hi : IsIso ((Rp ϖ).map ((adjQ ι).unit.app (𝟙_ _))) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((Rp ϖ).map_distinguished _ hT)).1 hN
  have := h.isIso_unit_app (𝟙_ _)
  have : IsIso ((adjQ (ι ≫ ϖ)).unit.app (𝟙_ _)) := (adjQ (ι ≫ ϖ)).isIso_unit_app_tensorUnit_of_iso
    (((pushforwardCompIso ι ϖ).app _).symm ≪≫ (Rp ϖ).mapIso ((Rp ι).mapIso
        ((Functor.Monoidal.εIso (Lp (ι ≫ ϖ))).symm ≪≫ Functor.Monoidal.εIso (Lp ι))) ≪≫
      (@asIso _ _ _ _ _ hi).symm ≪≫ (Rp ϖ).mapIso (Functor.Monoidal.εIso (Lp ϖ)) ≪≫
        (asIso ((adjQ ϖ).unit.app (𝟙_ _))).symm)
  exact (adjQ (ι ≫ ϖ)).isIso_unit_app_of_tensorUnit K

end DegreeOne

end DCAG.Duality
