/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Countability.ObjectwiseOrlov
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.FamilyOfPoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeTwistedBaseChange

/-!
# The adjoint kernels of a Fourier–Mukai equivalence

Let $Y_1$ and $Y_2$ be schemes proper over a Noetherian scheme $S$, for instance the spectrum of a
field, with projections $p_1$ and $p_2$ of $Y_1 \times_S Y_2$, and let $E$ be a bounded complex with
coherent cohomology on $Y_1 \times_S Y_2$ whose integral transform
$\Phi_E \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ is an equivalence.  Put
$E^r = \mathbf{R}\mathcal{H}om(E, p_2^\times\mathcal{O}_{Y_2})$ and
$E^\ell = \mathbf{R}\mathcal{H}om(E, p_1^\times\mathcal{O}_{Y_1})$, and let
$s \colon Y_2 \times_S Y_1 \to Y_1 \times_S Y_2$ be the isomorphism which exchanges the factors.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver`: $E$ is relatively perfect
  over $Y_1$ and over $Y_2$.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel`,
  `DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel`: the adjoints of
  $\Phi_E$ are $\Phi_{\mathbf{L}s^*E^r}$ and $\Phi_{\mathbf{L}s^*E^\ell}$.
* `DCAG.FieldKernels.IsPartnerKernel.swapKernel_rightKernel`,
  `DCAG.FieldKernels.IsPartnerKernel.swapKernel_leftKernel`: these are equivalences given by
  bounded complexes with coherent cohomology.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPullbackTensorIso)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.Duality hiding derivedPullback
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform

universe u

noncomputable section

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

section Isomorphism

variable {W' W X Y : Scheme.{u}} (e : W' ⟶ W) [IsIso e] {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X}
  {q' : W' ⟶ Y}

/-- Relative perfectness is invariant under isomorphisms. -/
theorem isRelativelyPerfectOver_of_iso_derivedPullback (hp : e ≫ p = p')
    {A : DerivedCategory W.Modules} {A' : DerivedCategory W'.Modules} (i :
      (derivedPullback e).obj A ≅ A')
    (hA : IsRelativelyPerfectOver p A) : IsRelativelyPerfectOver p' A' := by
  refine ⟨fun j ↦ (SheafOfModules.isQuasicoherent W'.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor W'.Modules j).mapIso i) (isQCohAll_derivedPullback e hA.1 j),
    fun K hK ↦ ?_⟩
  let t := (derivedPullbackTensorIso e ((derivedPullback p).obj K)).app A ≪≫
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      W'.toRingedSpace.sheaf).obj ((derivedPullback e).obj A)).mapIso
        ((Scheme.Modules.derivedPullbackFactorIso e p p' hp).app K) ≪≫
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      W'.toRingedSpace.sheaf).mapIso i).app ((derivedPullback p').obj K)
  have : (DerivedCategoryB.derivedCategoryBBounded (A := W'.Modules)
      (SheafOfModules.isQuasicoherent W'.ringCatSheaf)).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre W')
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hq⟩ := hA.2 K hK
  have hz (j : ℤ) {M : DerivedCategory W.Modules}
      (h : IsZero ((DerivedCategory.homologyFunctor W.Modules j).obj M)) :
      IsZero ((DerivedCategory.homologyFunctor W'.Modules j).obj ((derivedPullback e).obj M)) :=
    ((Scheme.Modules.pullback e).map_isZero h).of_iso
      ((Scheme.Modules.homologyDerivedPullbackIso e j).app M)
  exact (DerivedCategoryB.derivedCategoryBBounded (A := W'.Modules)
    (SheafOfModules.isQuasicoherent W'.ringCatSheaf)).prop_of_iso t
    ⟨⟨⟨a, fun j hj ↦ hz j (ha j hj)⟩, b, fun j hj ↦ hz j (hb j hj)⟩, isQCohAll_derivedPullback e hq⟩

end Isomorphism

section Swap

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

/-- The integral transform with kernel $\mathbf{L}s^*A$ on the complexes with quasi-coherent
cohomology. -/
def quasiCoherentFourierMukaiSwapKernelIso [QuasiCompact f₂] [QuasiSeparated f₂]
    {A : DerivedCategory (pullback f₁ f₂).Modules} (hA : derivedQuasiCoherent (pullback f₁ f₂) A) :
    quasiCoherentFourierMukai f₂ f₁ (swapKernel f₁ f₂ A)
        (isQCohAll_derivedPullback (pullbackSymmetry f₂ f₁).hom hA) ≅
      spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) A hA :=
  let i : quasiCoherentFourierMukai f₂ f₁ (swapKernel f₁ f₂ A)
        (isQCohAll_derivedPullback (pullbackSymmetry f₂ f₁).hom hA) ⋙ (derivedQuasiCoherent Y₁).ι ≅
      spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) A hA ⋙ (derivedQuasiCoherent Y₁).ι :=
    Functor.isoWhiskerLeft (derivedQuasiCoherent Y₂).ι (fourierMukaiSwapKernelIso f₁ f₂ A)
  ((derivedQuasiCoherent Y₁).fullyFaithfulι.whiskeringRight _).preimageIso i

end Swap

/-- Two proper schemes over a Noetherian scheme and their fibre product are Noetherian. -/
theorem isNoetherian_of_isProper {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] : AlgebraicGeometry.IsNoetherian Y₁ ∧
      AlgebraicGeometry.IsNoetherian Y₂ ∧ AlgebraicGeometry.IsNoetherian (pullback f₁ f₂) :=
  have := isNoetherian_of_locallyOfFiniteType f₁
  ⟨this, isNoetherian_of_locallyOfFiniteType f₂,
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₂)⟩

section Partner

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

namespace IsPartnerKernel

variable {f₁ f₂} [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

/-- The restriction of $\Phi_E$ to the bounded complexes with coherent cohomology is an
equivalence. -/
theorem isEquivalenceOn_boundedCoherentDerived :
    IsEquivalenceOn (boundedCoherentDerived Y₁)
      (boundedCoherentDerived Y₂) (fourierMukai f₁ f₂ E) :=
  isEquivalenceOn_boundedCoherentDerived_fourierMukai f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isEquivalenceOn

/-- **Proposition 3.3 (1)** (`prop:kernels`).

Source statement: "The kernel $E$ is relatively perfect over $Y_1$ and over $Y_2$."

**The kernel of an equivalence is relatively perfect** over $Y_1$ and over $Y_2$.
The base is a Noetherian scheme. -/
@[paper Lan26n "prop:kernels" "(1)"]
theorem isRelativelyPerfectOver : IsRelativelyPerfectOver (pullback.fst f₁ f₂) E ∧
    IsRelativelyPerfectOver (pullback.snd f₁ f₂) E :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  isRelativelyPerfectOver_of_isEquivalenceOn f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isEquivalenceOn

/-- **Proposition 3.3 (3, coherence of the right kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $E^r$ is bounded with coherent cohomology. -/
@[paper Lan26n "prop:kernels" "(3, coherence of the right kernel)"]
theorem boundedCoherentDerived_rightKernel :
    boundedCoherentDerived _ (rightKernel f₁ f₂ E) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  (nonempty_adjunction_relativeDual_snd f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isRelativelyPerfectOver.2).1

/-- **Proposition 3.3 (3, coherence of the left kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $E^\ell$ is bounded with coherent cohomology. -/
@[paper Lan26n "prop:kernels" "(3, coherence of the left kernel)"]
theorem boundedCoherentDerived_leftKernel :
    boundedCoherentDerived _ (leftKernel f₁ f₂ E) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  (nonempty_adjunction_relativeDual_fst f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isRelativelyPerfectOver.1).1

/-- **Proposition 3.3 (2, right adjoint)** (`prop:kernels`).

Source statement: "A right adjoint of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^r}$, and a left adjoint
of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^\ell}$."

**The right adjoint of $\Phi_E$** on the complexes with quasi-coherent cohomology is
$\Phi_{\mathbf{L}s^*E^r}$. -/
@[paper Lan26n "prop:kernels" "(2, right adjoint)"]
theorem nonempty_adjunction_rightKernel :
    Nonempty (quasiCoherentFourierMukai f₁ f₂ E hE.isQCohAll ⊣
      quasiCoherentFourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))
        (isQCohAll_derivedPullback _ (boundedCoherentDerived_le_isQuasicoherent _ _
          hE.boundedCoherentDerived_rightKernel))) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨a⟩ := (nonempty_adjunction_relativeDual_snd f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isRelativelyPerfectOver.2).2 (boundedCoherentDerived_le_isQuasicoherent _ _
      hE.boundedCoherentDerived_rightKernel)
  exact ⟨a.ofNatIsoRight (quasiCoherentFourierMukaiSwapKernelIso f₁ f₂ _).symm⟩

/-- **Proposition 3.3 (2, left adjoint)** (`prop:kernels`).

Source statement: "A right adjoint of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^r}$, and a left adjoint
of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^\ell}$."

**The left adjoint of $\Phi_E$** on the complexes with quasi-coherent cohomology is
$\Phi_{\mathbf{L}s^*E^\ell}$. -/
@[paper Lan26n "prop:kernels" "(2, left adjoint)"]
theorem nonempty_adjunction_leftKernel :
    Nonempty (quasiCoherentFourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E))
        (isQCohAll_derivedPullback _ (boundedCoherentDerived_le_isQuasicoherent _ _
          hE.boundedCoherentDerived_leftKernel)) ⊣
      quasiCoherentFourierMukai f₁ f₂ E hE.isQCohAll) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨a⟩ := (nonempty_adjunction_relativeDual_fst f₁ f₂ E hE.mem_boundedCoherentDerived
    hE.isRelativelyPerfectOver.1).2 (boundedCoherentDerived_le_isQuasicoherent _ _
      hE.boundedCoherentDerived_leftKernel)
  exact ⟨a.ofNatIsoLeft (quasiCoherentFourierMukaiSwapKernelIso f₁ f₂ _).symm⟩

/-- **Proposition 3.3 (3, right kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $\mathbf{L}s^*E^r$ makes $Y_2$ and $Y_1$ Fourier–Mukai partners. -/
@[paper Lan26n "prop:kernels" "(3, right kernel)"]
theorem swapKernel_rightKernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) where
  mem_boundedCoherentDerived :=
    have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
    boundedCoherentDerived_derivedPullback_of_isOpenImmersion _
      hE.boundedCoherentDerived_rightKernel
  isEquivalenceOn := by
    obtain ⟨a⟩ := hE.nonempty_adjunction_rightKernel
    have := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hE.isQCohAll).1
      hE.isEquivalenceOn
    exact (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₂ f₁ _).2
      a.isEquivalence_right_of_isEquivalence_left

/-- **Proposition 3.3 (3, left kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $\mathbf{L}s^*E^\ell$ makes $Y_2$ and $Y_1$ Fourier–Mukai partners. -/
@[paper Lan26n "prop:kernels" "(3, left kernel)"]
theorem swapKernel_leftKernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) where
  mem_boundedCoherentDerived :=
    have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
    boundedCoherentDerived_derivedPullback_of_isOpenImmersion _
      hE.boundedCoherentDerived_leftKernel
  isEquivalenceOn := by
    obtain ⟨a⟩ := hE.nonempty_adjunction_leftKernel
    have := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hE.isQCohAll).1
      hE.isEquivalenceOn
    exact (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₂ f₁ _).2
      a.isEquivalence_left_of_isEquivalence_right

/-- $\Phi_{\mathbf{L}s^*E^r}$ is a quasi-inverse of $\Phi_E$ on the complexes with quasi-coherent
cohomology. -/
theorem nonempty_quasiInverse_rightKernel :
    Nonempty ((derivedQuasiCoherent Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      (derivedQuasiCoherent Y₁).ι) ∧
    Nonempty ((derivedQuasiCoherent Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (derivedQuasiCoherent Y₂).ι) := by
  obtain ⟨a⟩ := hE.nonempty_adjunction_rightKernel
  have := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hE.isQCohAll).1
    hE.isEquivalenceOn
  exact ⟨⟨Functor.isoWhiskerRight a.toEquivalence.unitIso.symm (derivedQuasiCoherent Y₁).ι⟩,
    ⟨Functor.isoWhiskerRight a.toEquivalence.counitIso (derivedQuasiCoherent Y₂).ι⟩⟩

/-- $\Phi_{\mathbf{L}s^*E^\ell}$ is a quasi-inverse of $\Phi_E$ on the complexes with quasi-coherent
cohomology. -/
theorem nonempty_quasiInverse_leftKernel :
    Nonempty ((derivedQuasiCoherent Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ≅
      (derivedQuasiCoherent Y₁).ι) ∧
    Nonempty ((derivedQuasiCoherent Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (derivedQuasiCoherent Y₂).ι) := by
  obtain ⟨a⟩ := hE.nonempty_adjunction_leftKernel
  have := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hE.isQCohAll).1
    hE.isEquivalenceOn
  have := a.isEquivalence_left_of_isEquivalence_right
  exact ⟨⟨Functor.isoWhiskerRight a.toEquivalence.counitIso (derivedQuasiCoherent Y₁).ι⟩,
    ⟨Functor.isoWhiskerRight a.toEquivalence.unitIso.symm (derivedQuasiCoherent Y₂).ι⟩⟩

/-- **Proposition 3.3 (3, quasi-inverse of the right kernel)** (`prop:kernels`).

Source statement: "Moreover, the restrictions of $\Phi_{\mathbf{L}s^\ast E^r}$ and
$\Phi_{\mathbf{L}s^\ast E^\ell}$ to $D^b_{\operatorname{coh}}(Y_2)$ are quasi-inverses of the
equivalence $\Phi_E$ from $D^b_{\operatorname{coh}}(Y_1)$ to $D^b_{\operatorname{coh}}(Y_2)$."

The restrictions of $\Phi_E$ and $\Phi_{\mathbf{L}s^*E^r}$ to the bounded complexes with
coherent cohomology are quasi-inverse. -/
@[paper Lan26n "prop:kernels" "(3, quasi-inverse of the right kernel)"]
theorem nonempty_quasiInverse_rightKernel_boundedCoherentDerived :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := hE.nonempty_quasiInverse_rightKernel
  exact ⟨⟨Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₁)) i⟩,
    ⟨Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₂)) j⟩⟩

/-- **Proposition 3.3 (3, quasi-inverse of the left kernel)** (`prop:kernels`).

Source statement: "Moreover, the restrictions of $\Phi_{\mathbf{L}s^\ast E^r}$ and
$\Phi_{\mathbf{L}s^\ast E^\ell}$ to $D^b_{\operatorname{coh}}(Y_2)$ are quasi-inverses of the
equivalence $\Phi_E$ from $D^b_{\operatorname{coh}}(Y_1)$ to $D^b_{\operatorname{coh}}(Y_2)$."

The restrictions of $\Phi_E$ and $\Phi_{\mathbf{L}s^*E^\ell}$ to the bounded complexes with
coherent cohomology are quasi-inverse. -/
@[paper Lan26n "prop:kernels" "(3, quasi-inverse of the left kernel)"]
theorem nonempty_quasiInverse_leftKernel_boundedCoherentDerived :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := hE.nonempty_quasiInverse_leftKernel
  exact ⟨⟨Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₁)) i⟩,
    ⟨Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₂)) j⟩⟩

omit hE in
/-- If $\mathbf{L}s^*A$ makes $Y_2$ and $Y_1$ Fourier–Mukai partners, then $A$ is relatively perfect
over $Y_1$ and over $Y_2$. -/
theorem isRelativelyPerfectOver_of_swapKernel {A : DerivedCategory (pullback f₁ f₂).Modules}
    (hA : IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ A)) :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) A ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) A := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd f₂ f₁)
  let s := pullbackSymmetry f₂ f₁
  let i : (derivedPullback s.inv).obj (swapKernel f₁ f₂ A) ≅ A :=
    (derivedPullbackCompIsoIdOfCompEqId s.inv s.hom s.inv_hom_id).app A
  obtain ⟨h₂, h₁⟩ := hA.isRelativelyPerfectOver
  exact ⟨isRelativelyPerfectOver_of_iso_derivedPullback s.inv
      (pullbackSymmetry_inv_comp_snd f₂ f₁) i h₁,
    isRelativelyPerfectOver_of_iso_derivedPullback s.inv
      (pullbackSymmetry_inv_comp_fst f₂ f₁) i h₂⟩

/-- **Proposition 3.3 (3, right kernel relatively perfect)** (`prop:kernels`).

Source statement: "In particular, $E^r$ and $E^\ell$ are relatively perfect over $Y_1$ and over
$Y_2$."

The complex $E^r$ is relatively perfect over $Y_1$ and over $Y_2$. -/
@[paper Lan26n "prop:kernels" "(3, right kernel relatively perfect)"]
theorem isRelativelyPerfectOver_rightKernel :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (rightKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (rightKernel f₁ f₂ E) :=
  isRelativelyPerfectOver_of_swapKernel hE.swapKernel_rightKernel

/-- **Proposition 3.3 (3, left kernel relatively perfect)** (`prop:kernels`).

Source statement: "In particular, $E^r$ and $E^\ell$ are relatively perfect over $Y_1$ and over
$Y_2$."

The complex $E^\ell$ is relatively perfect over $Y_1$ and over $Y_2$. -/
@[paper Lan26n "prop:kernels" "(3, left kernel relatively perfect)"]
theorem isRelativelyPerfectOver_leftKernel :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (leftKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (leftKernel f₁ f₂ E) :=
  isRelativelyPerfectOver_of_swapKernel hE.swapKernel_leftKernel

end IsPartnerKernel

end Partner

end DCAG.FieldKernels
