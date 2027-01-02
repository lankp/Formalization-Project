/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.InvertibleTwistDerived
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.WedgeFiltrationGlobal
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Schemes.Modules.StalkImage.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Basic

/-!
# The isomorphism of stalks which an isomorphism of twists induces

## Main definitions

* `DCAG.FieldKernels.IsInducedStalkEquiv`: the property which determines $\psi$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open DCAG.Duality hiding derivedPullback
open AlgebraicGeometry.Scheme.Modules
open DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Comparison

variable {S U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
  [AlgebraicGeometry.IsIntegral Y₁] {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  [IsOpenImmersion i] [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁)
  {E : DerivedCategory (pullback f₁ f₂).Modules} {M₁ : Y₁.Modules} {M₂ : Y₂.Modules}

/-- **Notation 4.12** (`not:partner`), the isomorphism $\psi$: an isomorphism $\psi$ from the stalk
of $\mathcal{M}_1$ at the generic point $\xi_1$ of $Y_1$ to that of $\mathcal{M}_2$ at $\xi_2$ **is
induced in degree $n$** by an isomorphism $\theta$ from
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\mathcal{M}_1$ to
$E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\mathcal{M}_2$ if it is $k(Y_1)$-linear and $\theta$ is
on $H^n$ of the stalks at $v_0$ the product of the identity of $H^n(E_{v_0})$ with $\psi$.

Source statement: "We fix an isomorphism $\theta$ as in Lemma 4.11 (1). Denote by $\psi$ the
isomorphism of Lemma 4.11 (4)."

For the dualizing sheaves there is exactly one such $\psi$
(`existsUnique_isInducedStalkEquiv_dualizingSheaf`). -/
@[paper Lan26n "not:partner" "the comparison"]
structure IsInducedStalkEquiv
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂)).obj ((DerivedCategory.singleFunctor _ 0).obj M₁)) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂)).obj ((DerivedCategory.singleFunctor _ 0).obj M₂)))
          (n : ℤ)
    (ψ : M₁.presheaf.stalk (genericPoint Y₁) ≃+ M₂.presheaf.stalk (φ (genericPoint U))) :
    Prop where
  /-- The isomorphism is linear along that of $k(Y_1)$ and $\mathcal{O}_{Y_2, \xi_2}$. -/
  map_smul (c : Y₁.presheaf.stalk (genericPoint Y₁)) (x : M₁.presheaf.stalk (genericPoint Y₁)) :
    ψ (c • x) = (functionFieldEquiv i φ).symm c • ψ x
  /-- The map of $\theta$ on $H^n$ of the stalks at $v_0$ sends $a \cdot (x \otimes 1)$ to
  $a \cdot (\psi(x) \otimes 1)$. -/
  map_stalkProduct (a) (x : M₁.presheaf.stalk (genericPoint Y₁)) :
    (DerivedCategory.homologyFunctor _ (n + 0)).map
        ((derivedStalkFunctor (graphMap w (genericPoint U))).map θ.hom)
          ((pullback.fst f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E M₁ n a
            (M₁.stalkCongrEquiv (genericPoint_eq_fst_graphMap w) x)) =
      (pullback.snd f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E M₂ n a
        (M₂.stalkCongrEquiv (snd_graphMap_apply w (genericPoint U)).symm (ψ x))

end Comparison

end DCAG.FieldKernels
