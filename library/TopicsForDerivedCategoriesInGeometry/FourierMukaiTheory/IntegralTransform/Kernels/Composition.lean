/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Convolution
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal

/-!
# Kernels over algebraic spaces: GL26 Lemmas 2.25 and 2.26

Guisado Villalgordo–Lank (GL26), §2.5.  The proofs use Stacks 08F4, 08F5, 08IN, 0D6D and 0A1K/08IR
(`AlgebraicSpace/DerivedCategoriesOfSpaces/DqcFunctors/Defs.lean`).

* **Lemma 2.25** (`lem:funct_on_kernel`): `nonempty_transformOver_diagKernel_iso`
  (`IntegralTransform.nonempty_transformOver_diagKernel_iso_of_isProper`);
* **Lemma 2.26** (`lem:convolution`): `nonempty_transformOver_comp_iso_convolution`
  (`IntegralTransform.nonempty_transformOver_comp_iso_convolution_of_isProper`).

## Main results

* `nonempty_transformOver_diagKernel_iso`: Lemma 2.25 (`lem:funct_on_kernel`).
* `nonempty_transformOver_comp_iso_convolution`: Lemma 2.26 (`lem:convolution`).

## References

* [GL26] Lemmas 2.25 and 2.26.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08F5, 08IN, 0A1K, 0D6D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.25** (`lem:funct_on_kernel`), as stated: for a proper morphism `f : Y ⟶ S'` of
algebraic spaces with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, `Φ_{RΔ_*𝒪_Y} ≅ id` on `D_qc(Y)`
(`IntegralTransform.nonempty_transformOver_diagKernel_iso_of_isProper`, by 08F4 and 08IN).

Source statement: Let $f\colon Y \to S$ be a proper morphism of algebraic spaces. Write
$\Delta\colon Y \to Y\times_S Y$ for the diagonal morphism. Then $\Phi_{\mathbf{R}\Delta_\ast
\mathcal{O}_Y}\cong \operatorname{id}_{D_{\operatorname{qc}}(Y)}$. -/
@[paper GL26 "lem:funct_on_kernel"]
theorem nonempty_transformOver_diagKernel_iso {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (hf : IsProperHom f) :
    Nonempty ((AlgebraicSpace.Dqc Y).ι ⋙ transformOver f f (diagKernel f) ≅
      (AlgebraicSpace.Dqc Y).ι) :=
  nonempty_transformOver_diagKernel_iso_of_isProper f hf

/-- **Lemma 2.26** (`lem:convolution`), as stated: for morphisms `f_i : Y_i ⟶ S'` of algebraic
spaces with `f₁` proper and flat and `f₂` proper, `K₁ ∈ D_qc(Y₁ ×_{S'} Y₂)` and
`K₂ ∈ D_qc(Y₂ ×_{S'} Y₃)`, `Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁}` on `D_qc(Y₁)`
(`IntegralTransform.nonempty_transformOver_comp_iso_convolution_of_isProper`, by 0A1K/08IR, 0D6D,
08IN, 08F4 and 08F5).

Source statement: With the above notation, assume moreover that $f_1$ is proper and flat. Then there
exists an isomorphism on $D_{\operatorname{qc}}$ \begin{displaymath} \Phi_{K_2} \circ
\Phi_{K_1}\cong \Phi_{K_2 \star K_1}. \end{displaymath} -/
@[paper GL26 "lem:convolution"]
theorem nonempty_transformOver_comp_iso_convolution {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}
    {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {f₃ : Y₃ ⟶ S'} {K₁ : D B S hS (pullback f₁ f₂)}
    {K₂ : D B S hS (pullback f₂ f₃)} (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hK₁ : AlgebraicSpace.Dqc _ K₁) (hK₂ : AlgebraicSpace.Dqc _ K₂) :
    Nonempty ((AlgebraicSpace.Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (AlgebraicSpace.Dqc Y₁).ι ⋙ transformOver f₁ f₃ (convolution f₁ f₂ f₃ K₁ K₂)) :=
  nonempty_transformOver_comp_iso_convolution_of_isProper
    hf₁ hfl₁ hf₂ hK₁ hK₂

end DCAG.IntegralTransform
