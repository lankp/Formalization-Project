/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.TwoZeroLoci
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelZeroScheme

/-!
# The projective bundles of a cokernel and of the cokernel of the dual

Let $\theta \colon F \to E$ be a morphism of modules of rank two on a regular integral scheme $X$ of
finite type over a field. If $\mathbf{P}(\operatorname{coker} \theta)$,
$\mathbf{P}(\operatorname{coker} \theta^\vee)$ and their fibre product over $X$ have codimension
one, then the first two have equivalent bounded derived categories of coherent sheaves.

## Main results

* `DCAG.Duality.isEquivalenceOn_pull_push_projectiveBundle_cokernel`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.RelativeProj DCAG.CategoricalPreliminaries

universe u

namespace DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

/-- **The equivalence of the two projective bundles** ([JL22, Theorem 3.1]), for modules of rank
two. The pullback from $\mathbf{P}(\operatorname{coker} \theta)$ to the fibre product, followed by
the direct image to $\mathbf{P}(\operatorname{coker} \theta^\vee)$, is an equivalence of the bounded
derived categories of coherent sheaves. -/
theorem isEquivalenceOn_pull_push_projectiveBundle_cokernel {k : Type u} [Field k]
    {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hX : IsRegular X) {F E C₁ C₂ : X.Modules}
    [E.IsQuasicoherent] [(dualSheaf F).IsQuasicoherent] [C₁.IsQuasicoherent] [C₂.IsQuasicoherent]
    [IsNoetherian (projectiveBundle X C₁)] [IsNoetherian (projectiveBundle X C₂)]
    (hF : Scheme.Modules.IsFiniteLocallyFreeOfRank F 2)
    (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2) (θ : F ⟶ E)
    (u₁ : dualSheaf F ⟶ C₁) [Epi u₁] (w₁ : dualMap θ ≫ u₁ = 0)
    (hu₁ : IsColimit (CokernelCofork.ofπ u₁ w₁))
    (u₂ : E ⟶ C₂) [Epi u₂] (w₂ : θ ≫ u₂ = 0) (hu₂ : IsColimit (CokernelCofork.ofπ u₂ w₂))
    (h₁ : topologicalKrullDim (projectiveBundle X C₁) + 1 = topologicalKrullDim X)
    (h₂ : topologicalKrullDim (projectiveBundle X C₂) + 1 = topologicalKrullDim X)
    {W : Scheme.{u}} (p₁ : W ⟶ projectiveBundle X C₁) (p₂ : W ⟶ projectiveBundle X C₂)
    (hW : IsPullback p₁ p₂ (projectiveBundleToBase X C₁) (projectiveBundleToBase X C₂))
    (hd : topologicalKrullDim W + 1 = topologicalKrullDim X) [IsProper p₁] :
    IsEquivalenceOn (boundedCoherent (projectiveBundle X C₂))
      (boundedCoherent (projectiveBundle X C₁)) (Lp p₂ ⋙ Rp p₁) := by
  have hF₀ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 hF
  have hE₀ := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).1 hE
  have z₁ := isZeroLocus_projectiveBundleMapOfEpi (dualMap θ) u₁ w₁ hu₁
  have z₂ := isZeroLocus_projectiveBundleMapOfEpi θ u₂ w₂ hu₂
  have hW' : IsPullback p₁ p₂ (projectiveBundleMapOfEpi u₁ ≫ projectiveBundleToBase X (dualSheaf F))
      (projectiveBundleMapOfEpi u₂ ≫ projectiveBundleToBase X E) := by
    rwa [projectiveBundleMapOfEpi_comp_toBase, projectiveBundleMapOfEpi_comp_toBase]
  exact isEquivalenceOn_pull_push_of_isZeroLocus hF₀ hE₀ z₁ z₂ f hX hW' h₁ h₂ hd

end DCAG.Duality
