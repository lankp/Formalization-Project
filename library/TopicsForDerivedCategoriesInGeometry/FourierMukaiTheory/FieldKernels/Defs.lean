/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf.Defs
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import TriangulatedCategories.Defs

/-!
# Kernels of Fourier–Mukai partners

Let $f_i \colon Y_i \to S$, $i = 1, 2$, be morphisms of schemes with projections $p_1$ and $p_2$ of
$Y_1 \times_S Y_2$, and let $E$ be an object of $D^b_{\mathrm{coh}}(Y_1 \times_S Y_2)$.  The schemes
$Y_1$ and $Y_2$ are Fourier–Mukai partners given by $E$ if the integral transform
$\Phi_E \colon D_{qc}(Y_1) \to D_{qc}(Y_2)$ is an equivalence.  The kernels of the adjoints are the
complexes $E^r = \mathbf{R}\mathcal{H}om(E, p_2^!\mathcal{O}_{Y_2})$ and
$E^\ell = \mathbf{R}\mathcal{H}om(E, p_1^!\mathcal{O}_{Y_1})$, pulled back along the isomorphism
$s \colon Y_2 \times_S Y_1 \to Y_1 \times_S Y_2$ which exchanges the factors.  For a proper morphism
$p$ the complex $p^!\mathcal{O}$ is the value at $\mathcal{O}$ of the right adjoint of
$\mathbf{R}p_*$ on the complexes with quasi-coherent cohomology:
`AlgebraicGeometry.Scheme.Hom.twistedStructureSheaf`.

For a field $k$ and an extension $k'$ of $k$, the base change of a scheme $Z$ over $k$ is
$Z \times_k \operatorname{Spec}(k')$.

## Main definitions

* `DCAG.FieldKernels.inDegreeZero`: a module as a complex in degree zero.
* `DCAG.FieldKernels.IsPartnerKernel`: the condition on $E$.
* `DCAG.FieldKernels.rightKernel`, `DCAG.FieldKernels.leftKernel`: the complexes
  $E^r$ and $E^\ell$.
* `DCAG.FieldKernels.swapKernel`: the pullback $\mathbf{L}s^*$ of kernels.
* `DCAG.FieldKernels.fieldExtensionMap`: the morphism
  $\operatorname{Spec}(k') \to \operatorname{Spec}(k)$ of a field extension.
* `DCAG.FieldKernels.productBaseChangeProj`: the projection from
  $(Z \times_k Y) \times_k \operatorname{Spec}(k')$ to $Z \times_k Y$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory Limits AlgebraicGeometry
open DCAG.CategoricalPreliminaries
open DCAG.Duality hiding derivedPullback
open DerivedCategoryB (derivedCategoryB)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

/-- The complex with the module `M` in degree zero. An abbreviation, so that the lemmas on
`DerivedCategory.singleFunctor` apply. -/
abbrev inDegreeZero {Z : Scheme.{u}} (M : Z.Modules) : DerivedCategory Z.Modules :=
  (DerivedCategory.singleFunctor Z.Modules 0).obj M

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

section Swap

/-- **Setup 3.1 (exchange of the factors)** (`setup:kernel`).

Source statement: "Let $s\colon Y_2 \times_k Y_1 \to Y_1 \times_k Y_2$ be the isomorphism for which
$p_2 \circ s$ and $p_1 \circ s$ are the projections from $Y_2 \times_k Y_1$ to $Y_2$ and $Y_1$."

The pullback $\mathbf{L}s^*A$ of a kernel $A$ on $Y_1 \times_S Y_2$ along the isomorphism
$s \colon Y_2 \times_S Y_1 \to Y_1 \times_S Y_2$ which exchanges the factors. -/
@[paper Lan26n "setup:kernel" "(exchange of the factors)"]
def swapKernel (A : DerivedCategory (pullback f₁ f₂).Modules) :
    DerivedCategory (pullback f₂ f₁).Modules :=
  (derivedPullback (pullbackSymmetry f₂ f₁).hom).obj A

end Swap

section Partners

/-- **Setup 3.1 (partners)** (`setup:kernel`).

Source statement: "Suppose $Y_1$ and $Y_2$ are proper schemes over $k$ which are Fourier–Mukai
partners given by $E\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$."

The complex $E$ on $Y_1 \times_S Y_2$ is bounded with coherent cohomology and its integral
transform $\Phi_E \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ is an equivalence:
$Y_1$ and $Y_2$ are **Fourier–Mukai partners given by $E$**.
The base is any scheme. -/
@[paper Lan26n "setup:kernel" "(partners)"]
structure IsPartnerKernel (E : DerivedCategory (pullback f₁ f₂).Modules) : Prop where
  /-- The kernel is bounded with coherent cohomology. -/
  mem_boundedCoherentDerived : boundedCoherentDerived _ E
  /-- The integral transform is an equivalence on the complexes with quasi-coherent cohomology. -/
  isEquivalenceOn : IsEquivalenceOn (derivedQuasiCoherent Y₁) (derivedQuasiCoherent Y₂)
    (fourierMukai f₁ f₂ E)

end Partners

section AdjointKernels

variable [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]

section Right

/-- **Setup 3.1 (right kernel)** (`setup:kernel`).

Source statement: "In $D_{\operatorname{qc}}(Y_1 \times_k Y_2)$, set $E^r :=
\mathbf{R}\mathcal{H}om(E, (p_2)^! \mathcal{O}_{Y_2})$ and $E^\ell := \mathbf{R}\mathcal{H}om(E,
(p_1)^! \mathcal{O}_{Y_1})$."

The complex $E^r = \mathbf{R}\mathcal{H}om(E, p_2^!\mathcal{O}_{Y_2})$, for $p_2^!$ the right
adjoint of $\mathbf{R}(p_2)_*$ on the complexes with quasi-coherent cohomology.  An abbreviation, so
that the results on `AlgebraicGeometry.Scheme.Hom.relativeDual` apply. -/
@[paper Lan26n "setup:kernel" "(right kernel)"]
abbrev rightKernel [CompactSpace S] [QuasiSeparatedSpace S]
    (E : DerivedCategory (pullback f₁ f₂).Modules) : DerivedCategory (pullback f₁ f₂).Modules :=
  haveI := QuasiCompact.compactSpace_of_compactSpace f₂
  haveI := quasiSeparatedSpace_of_quasiSeparated f₂
  haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₁ f₂)
  haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f₁ f₂)
  (pullback.snd f₁ f₂).relativeDual E

end Right

section Left

/-- **Setup 3.1 (left kernel)** (`setup:kernel`).

Source statement: "In $D_{\operatorname{qc}}(Y_1 \times_k Y_2)$, set $E^r :=
\mathbf{R}\mathcal{H}om(E, (p_2)^! \mathcal{O}_{Y_2})$ and $E^\ell := \mathbf{R}\mathcal{H}om(E,
(p_1)^! \mathcal{O}_{Y_1})$."

The complex $E^\ell = \mathbf{R}\mathcal{H}om(E, p_1^!\mathcal{O}_{Y_1})$, for $p_1^!$ the right
adjoint of $\mathbf{R}(p_1)_*$ on the complexes with quasi-coherent cohomology.  An abbreviation, so
that the results on `AlgebraicGeometry.Scheme.Hom.relativeDual` apply. -/
@[paper Lan26n "setup:kernel" "(left kernel)"]
abbrev leftKernel [CompactSpace S] [QuasiSeparatedSpace S]
    (E : DerivedCategory (pullback f₁ f₂).Modules) : DerivedCategory (pullback f₁ f₂).Modules :=
  haveI := QuasiCompact.compactSpace_of_compactSpace f₁
  haveI := quasiSeparatedSpace_of_quasiSeparated f₁
  haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂)
  haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.fst f₁ f₂)
  (pullback.fst f₁ f₂).relativeDual E

end Left

end AdjointKernels

section BaseChange

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}

variable (k) in
/-- The morphism $\operatorname{Spec}(k') \to \operatorname{Spec}(k)$ of a field extension. An
abbreviation, so that the results on morphisms of affine schemes apply. -/
abbrev fieldExtensionMap : Spec (.of k') ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

variable (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- The projection from $(Z \times_k Y) \times_k \operatorname{Spec}(k')$ to $Z \times_k Y$, with
its source written as the fibre product over $k'$ of the base changes of $Z$ and $Y$. -/
def productBaseChangeProj :
    pullback (pullback.snd a (fieldExtensionMap k k'))
        (pullback.snd b (fieldExtensionMap k k')) ⟶ pullback a b :=
  pullback.map _ _ _ _ (pullback.fst _ _) (pullback.fst _ _) (fieldExtensionMap k k')
    pullback.condition.symm pullback.condition.symm

end BaseChange

end DCAG.FieldKernels
