/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformAsConvolution

/-!
# Convolution of kernels over a field

Let $Z_1$, $Z_2$, $Z_3$ and $Z_4$ be quasi-compact separated schemes over a field $k$.  For $E_1$ on
$Z_1 \times_k Z_2$ and $E_2$ on $Z_2 \times_k Z_3$ with quasi-coherent cohomology, the convolution
is
$E_2 \star E_1 = \mathbf R(p_{13})_*(\mathbf Lp_{12}^*E_1 \otimes^{\mathbf L}
\mathbf Lp_{23}^*E_2)$, which is `fourierMukaiConvolution f₁ f₂ f₃ E₁ E₂`.

## Main definitions

* `DCAG.FieldKernels.convolutionAssoc`: the convolution is associative.
* `DCAG.FieldKernels.convolutionDiagonal`, `DCAG.FieldKernels.diagonalConvolution`:
  the structure sheaves of the diagonals are its units.
* `DCAG.FieldKernels.fourierMukaiComp`, `DCAG.FieldKernels.fourierMukaiDiagonal`:
  the integral transform of a convolution is the composition, and that of the structure sheaf of the
  diagonal is the identity.  They are the first two for the schemes $\operatorname{Spec} k$, $Z_1$,
  $Z_2$ and $Z_3$, since $\Phi_E(A) = E \star A$.

All are isomorphisms of functors in every object involved.  Written out for morphisms, they are the
commutative squares `AlgebraicGeometry.fourierMukaiConvolutionAssocIso_commSq`,
`AlgebraicGeometry.diagonalKernelConvolutionIso_commSq`,
`AlgebraicGeometry.convolutionDiagonalKernelIso_commSq` and
`AlgebraicGeometry.quasiCoherentFourierMukaiCompNatIso_commSq`, which hold over any base.

## References

* [Stacks Project, Tags 08EU, 08HY, 08IB, 0B53](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.KunnethLowDegree (flat_of_spec_field)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z₁ Z₂ Z₃ Z₄ : Scheme.{u}} (f₁ : Z₁ ⟶ Spec (.of k))
  (f₂ : Z₂ ⟶ Spec (.of k)) (f₃ : Z₃ ⟶ Spec (.of k)) (f₄ : Z₄ ⟶ Spec (.of k))
  [QuasiCompact f₁] [IsSeparated f₁] [QuasiCompact f₂] [IsSeparated f₂]
  [QuasiCompact f₃] [IsSeparated f₃] [QuasiCompact f₄] [IsSeparated f₄]

/-- **Lemma 3.8 (1)** (`lem:convolution`).

Source statement: "Let $k$ be a field. Suppose $Z_1$, $Z_2$, $Z_3$, and $Z_4$ are separated schemes
of finite presentation over $k$. Pick $E_i\in D_{\operatorname{qc}}(Z_i \times_k Z_{i+1})$ for
$i = 1, 2, 3$. […] There exists an isomorphism $E_3 \star (E_2 \star E_1) \cong (E_3 \star E_2)
\star E_1$ which is natural in $E_1$, $E_2$, and $E_3$."

The two sides are isomorphic as functors of the three variables $E_1$, $E_2$ and $E_3$.  The schemes
are quasi-compact and separated over $k$; they need not be of finite presentation. -/
@[paper Lan26n "lem:convolution" "(1)"]
def convolutionAssoc :
    bifunctorComp₁₂ (convolutionBifunctor f₁ f₂ f₃) (convolutionBifunctor f₁ f₃ f₄) ≅
      bifunctorComp₂₃ (convolutionBifunctor f₁ f₂ f₄) (convolutionBifunctor f₂ f₃ f₄) :=
  have := flat_of_spec_field f₁
  have := flat_of_spec_field f₄
  convolutionAssocNatIso f₁ f₂ f₃ f₄

/-- **Lemma 3.8 (2, first isomorphism)** (`lem:convolution`).

Source statement: "There exist isomorphisms $E_1 \star \mathbf{R}(\Delta_{Z_1})_\ast
\mathcal{O}_{Z_1} \cong E_1$ and $\mathbf{R}(\Delta_{Z_2})_\ast \mathcal{O}_{Z_2} \star E_1 \cong
E_1$ which are natural in $E_1$."

The functor $E_1 \mapsto E_1 \star \mathbf{R}(\Delta_{Z_1})_*\mathcal{O}_{Z_1}$ is isomorphic to
the identity. -/
@[paper Lan26n "lem:convolution" "(2, first isomorphism)"]
def convolutionDiagonal :
    (convolutionBifunctor f₁ f₁ f₂).obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _ :=
  have := flat_of_spec_field f₂
  diagonalConvolutionNatIso f₁ f₂

/-- **Lemma 3.8 (2, second isomorphism)** (`lem:convolution`).

Source statement: "There exist isomorphisms $E_1 \star \mathbf{R}(\Delta_{Z_1})_\ast
\mathcal{O}_{Z_1} \cong E_1$ and $\mathbf{R}(\Delta_{Z_2})_\ast \mathcal{O}_{Z_2} \star E_1 \cong
E_1$ which are natural in $E_1$."

The functor $E_1 \mapsto \mathbf{R}(\Delta_{Z_2})_*\mathcal{O}_{Z_2} \star E_1$ is isomorphic to
the identity. -/
@[paper Lan26n "lem:convolution" "(2, second isomorphism)"]
def diagonalConvolution :
    (convolutionBifunctor f₁ f₂ f₂).flip.obj
      ⟨diagonalKernel f₂, isQuasicoherent_homology_diagonalKernel f₂⟩ ≅ 𝟭 _ :=
  have := flat_of_spec_field f₁
  convolutionDiagonalNatIso f₁ f₂

/-- **Lemma 3.8 (3, composition)** (`lem:convolution`).

Source statement: "There exist isomorphisms $(\Phi_{E_2} \circ \Phi_{E_1})(A) \cong \Phi_{E_2 \star
E_1}(A)$ and $\Phi_{\mathbf{R}(\Delta_{Z_1})_\ast \mathcal{O}_{Z_1}}(A) \cong A$ which are natural
in $A\in D_{\operatorname{qc}}(Z_1)$, $E_1$, and $E_2$."

The two sides are isomorphic as functors of the three variables $A$, $E_1$ and $E_2$. -/
@[paper Lan26n "lem:convolution" "(3, composition)"]
def fourierMukaiComp :
    bifunctorComp₁₂ (fourierMukaiBifunctor f₁ f₂) (fourierMukaiBifunctor f₂ f₃) ≅
      bifunctorComp₂₃ (fourierMukaiBifunctor f₁ f₃) (convolutionBifunctor f₁ f₂ f₃) :=
  compIsoOfConvolutionAssoc (fourierMukaiConvolutionNatIso f₁ f₂)
    (fourierMukaiConvolutionNatIso f₂ f₃) (fourierMukaiConvolutionNatIso f₁ f₃)
    (baseProdCounitIso f₂) (convolutionAssoc (𝟙 _) f₁ f₂ f₃)

/-- **Lemma 3.8 (3, diagonal)** (`lem:convolution`).

Source statement: "There exist isomorphisms $(\Phi_{E_2} \circ \Phi_{E_1})(A) \cong \Phi_{E_2 \star
E_1}(A)$ and $\Phi_{\mathbf{R}(\Delta_{Z_1})_\ast \mathcal{O}_{Z_1}}(A) \cong A$ which are natural
in $A\in D_{\operatorname{qc}}(Z_1)$, $E_1$, and $E_2$."

The integral transform with kernel $\mathbf{R}(\Delta_{Z_1})_*\mathcal{O}_{Z_1}$ is isomorphic to
the identity functor. -/
@[paper Lan26n "lem:convolution" "(3, diagonal)"]
def fourierMukaiDiagonal :
    (fourierMukaiBifunctor f₁ f₁).flip.obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _ :=
  ((evaluation _ _).obj _).mapIso ((flipFunctor _ _ _).mapIso
      (fourierMukaiConvolutionNatIso f₁ f₁)) ≪≫
    Functor.isoWhiskerLeft (pullbackBaseProd f₁)
      (Functor.isoWhiskerRight (diagonalConvolution (𝟙 _) f₁) (pushforwardBaseProd f₁)) ≪≫
      baseProdUnitIso f₁

end DCAG.FieldKernels
