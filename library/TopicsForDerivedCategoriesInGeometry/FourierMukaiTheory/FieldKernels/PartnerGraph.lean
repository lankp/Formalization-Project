/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelDuality
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.SchemePartners

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
import Preliminaries.Topology.Dimension.LocalDimensionComponents

/-!
# The dualizing sheaves of partners at the generic point of a graph

Let $Y_1$ and $Y_2$ be proper over a field $k$, with $Y_1$ integral and Cohen–Macaulay of dimension
$d$, and let $E$ be the kernel of an equivalence.  Then $Y_2$ is connected, Cohen–Macaulay and
equidimensional of dimension $d$, and $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_{Y_1}$ is
isomorphic to $E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_{Y_2}$.

Suppose moreover that $E$ is, over a nonempty open subscheme $U$ of $Y_1$, the direct image of
$\mathcal{L}[\varsigma]$ along the graph of an open immersion $\phi \colon U \to Y_2$.  Let $\xi$ be
the generic point of $U$ and $v_0$ its image under the graph.  Then the local rings of $Y_1$ and
$Y_2$ at the images of $v_0$ are identified with $\kappa(v_0)$, and every isomorphism of the twists
of $E$ is, at $v_0$, the product of the identity of $E_{v_0}$ with an isomorphism of the stalks of
$\omega_{Y_1}$ and $\omega_{Y_2}$.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift`: the properties of
  $Y_2$, with $f_i^!\mathcal{O} \cong \omega_{Y_i}[d]$.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso`: the isomorphism of
  the twists of $E$ by the dualizing sheaves.
* `DCAG.FieldKernels.graph_genericPoint`: the closure of $\phi(\xi)$ is an irreducible
  component of $Y_2$, and $i$ and $\phi$ identify the local rings.
* `DCAG.FieldKernels.nonempty_derivedStalk_genericPoint_iso`: the stalk of $E$ at $v_0$.
* `DCAG.FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf`,
  `DCAG.FieldKernels.bijective_tensorStalkProduct_dualizingSheaf`,
  `DCAG.FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf`: the stalk at $v_0$ of an
  isomorphism of the twists of $E$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01KS and 00AE.

## Tags

dualizing sheaf, Fourier–Mukai partner, graph, generic point
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open DCAG.Duality hiding derivedPullback derivedPushforward
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProperSupportCoherent DCAG.DerivedTensor.RingedSite
open DCAG.ModuleSkyscraper
open DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

namespace IsPartnerKernel

/-- Schemes that are partners given by a kernel are Fourier–Mukai partners. -/
theorem areFourierMukaiPartners (hE : IsPartnerKernel f₁ f₂ E) : AreFourierMukaiPartners f₁ f₂ := by
  obtain ⟨h, h'⟩ := hE.isEquivalenceOn_boundedCoherentDerived
  exact ⟨E, hE.mem_boundedCoherentDerived, fun M ↦ h _ M.property, h'⟩

/-- **Lemma 4.11** (`lem:partner`), (1), the first two claims: **a partner of a Cohen–Macaulay
variety.**  If $Y_1$ is integral and Cohen–Macaulay of dimension $d$, then $Y_2$ is connected,
Cohen–Macaulay and equidimensional of dimension $d$, and
$f_i^!\mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_i}[d]$ for $i = 1, 2$.

Source statement: "The scheme $Y_2$ is connected, Cohen--Macaulay, and equidimensional of Krull
dimension $d$. Moreover, there exist isomorphisms
$(f_1)^! \mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_1}[d]$ and
$(f_2)^! \mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_2}[d]$".

Here $k$ is an arbitrary field, and $Y_1$ need not be normal. -/
@[paper Lan26n "lem:partner" "(1), the partner"]
theorem nonempty_iso_dualizingSheaf_shift [AlgebraicGeometry.IsIntegral Y₁]
    (hE : IsPartnerKernel f₁ f₂ E) (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) {d : ℕ}
    (hd : topologicalKrullDim Y₁ = d) :
    ConnectedSpace Y₂ ∧ AlgebraicGeometry.IsCohenMacaulay Y₂ ∧ Equidimensional Y₂ ∧
      topologicalKrullDim Y₂ = d ∧
      Nonempty (dualizingComplex f₁ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))⟦(d : ℤ)⟧) ∧
      Nonempty (dualizingComplex f₂ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂))⟦(d : ℤ)⟧) := by
  have : AlgebraicGeometry.IsNoetherian Y₁ := isNoetherian_of_locallyOfFiniteType f₁
  have : AlgebraicGeometry.IsNoetherian Y₂ := isNoetherian_of_locallyOfFiniteType f₂
  have h := hE.areFourierMukaiPartners
  have hd₁ : Equidimensional Y₁ := .of_preirreducibleSpace Y₁
  obtain ⟨h₂, hd₂⟩ := h.isCohenMacaulay_and_equidimensional h₁ hd₁
  have hd' : topologicalKrullDim Y₂ = d := h.topologicalKrullDim_eq.symm.trans hd
  have e₁ := nonempty_dualizingComplex_iso_dualizingSheaf_shift f₁ h₁ hd₁
  have e₂ := nonempty_dualizingComplex_iso_dualizingSheaf_shift f₂ h₂ hd₂
  have hn₁ : natDim Y₁ = d := by rw [natDim, hd]; rfl
  have hn₂ : natDim Y₂ = d := by rw [natDim, hd']; rfl
  rw [hn₁] at e₁
  rw [hn₂] at e₂
  exact ⟨h.connectedSpace, h₂, hd₂, hd', e₁, e₂⟩

/-- The dualizing sheaf of a proper scheme over a field, in degree zero, is bounded with coherent
cohomology. -/
theorem boundedCoherentDerived_dualizingSheaf (f₁ : Y₁ ⟶ Spec (.of k))
    [AlgebraicGeometry.IsProper f₁] :
    boundedCoherentDerived Y₁ ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)) :=
  have : AlgebraicGeometry.IsNoetherian Y₁ := isNoetherian_of_locallyOfFiniteType f₁
  boundedCoherentDerived_single
    (isCoherent_homology_of_isDualizingComplex (isDualizingComplex_dualizingComplex f₁) _)

/-- **Lemma 4.11** (`lem:partner`), (1), the last claim: the two twists of the kernel by the
dualizing sheaves are bounded with coherent cohomology.

Source statement: "… in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$." -/
@[paper Lan26n "lem:partner" "(1), the category of the twists"]
theorem boundedCoherentDerived_tensor_dualizingSheaf (hE : IsPartnerKernel f₁ f₂ E) :
    boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((derivedPullback (pullback.fst f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))) ∧
      boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((derivedPullback (pullback.snd f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :=
  ⟨hE.boundedCoherentDerived_tensor_fst (boundedCoherentDerived_dualizingSheaf f₁),
    hE.boundedCoherentDerived_tensor_snd (boundedCoherentDerived_dualizingSheaf f₂)⟩

/-- **Lemma 4.11** (`lem:partner`), (1), the last claim: **the twists of the kernel by the
dualizing sheaves.**  If $Y_1$ is Cohen–Macaulay and equidimensional, then
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_{Y_1} \cong
E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_{Y_2}$.

Source statement: "… and an isomorphism
$\theta\colon E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast \omega_{Y_1} \to
E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast \omega_{Y_2}$ in
$D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$."

Both sides are bounded with coherent cohomology by
`boundedCoherentDerived_tensor_dualizingSheaf`. -/
@[paper Lan26n "lem:partner" "(1), the twists"]
theorem nonempty_tensor_dualizingSheaf_iso (hE : IsPartnerKernel f₁ f₂ E)
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd : Equidimensional Y₁) :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨t⟩ := hE.nonempty_tensor_dualizingComplex_iso
  have h := hE.areFourierMukaiPartners
  obtain ⟨h₂, hd₂⟩ := h.isCohenMacaulay_and_equidimensional h₁ hd
  obtain ⟨e₁⟩ := nonempty_dualizingComplex_iso_dualizingSheaf_shift f₁ h₁ hd
  obtain ⟨e₂⟩ := nonempty_dualizingComplex_iso_dualizingSheaf_shift f₂ h₂ hd₂
  have hn : natDim Y₂ = natDim Y₁ := by rw [natDim, natDim, h.topologicalKrullDim_eq]
  rw [hn] at e₂
  let _ := (canonicalDerivedTensorProduct (pullback f₁ f₂).toRingedSpace.sheaf).commShiftRight E
  let T := (derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E
  let n : ℤ := natDim Y₁
  exact ⟨(shiftFunctor _ n).preimageIso
    ((T.commShiftIso n).symm.app _ ≪≫
      T.mapIso (((derivedPullback (pullback.fst f₁ f₂)).commShiftIso n).symm.app _) ≪≫
      T.mapIso ((derivedPullback (pullback.fst f₁ f₂)).mapIso e₁.symm) ≪≫ t ≪≫
      T.mapIso ((derivedPullback (pullback.snd f₁ f₂)).mapIso e₂) ≪≫
      T.mapIso (((derivedPullback (pullback.snd f₁ f₂)).commShiftIso n).app _) ≪≫
      (T.commShiftIso n).app _)⟩

end IsPartnerKernel

section Graph

variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂] in
/-- The closure of $\phi(\xi)$ is that of the image of $\phi$. -/
theorem closure_singleton_genericPoint (φ : U ⟶ Y₂) :
    closure {φ (genericPoint U)} = closure (Set.range φ) := by
  rw [← Set.image_singleton, ← closure_image_closure φ.continuous, genericPoint_closure,
    Set.image_univ]

/-- The closure of the image of an open immersion from an irreducible scheme is an irreducible
component. -/
theorem closure_range_mem_irreducibleComponents (φ : U ⟶ Y₂) [IsOpenImmersion φ] :
    closure (Set.range φ) ∈ irreducibleComponents Y₂ := by
  have : IrreducibleSpace φ.opensRange :=
    Function.Surjective.irreducibleSpace
      φ.isOpenEmbedding.toHomeomorph.continuous φ.isOpenEmbedding.toHomeomorph.surjective
  have h : (Set.univ : Set φ.opensRange) ∈ irreducibleComponents φ.opensRange := by
    rw [irreducibleComponents_eq_singleton]; rfl
  have h' := closure_image_mem_irreducibleComponents_of_isOpen φ.opensRange.isOpen h
  convert h'
  exact (Set.image_univ.trans Subtype.range_coe).symm

omit [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂] in
/-- **Lemma 4.11** (`lem:partner`), (2): **the generic point of the graph.**  Let $\xi$ be the
generic point of $U$ and suppose that $Y_1$ is integral.  The function $\varsigma$ is constant,
$i(\xi)$ is the generic point of $Y_1$, the closure of $\phi(\xi)$ is that of the image of $\phi$
and an irreducible component of $Y_2$, and $i$ and $\phi$ induce isomorphisms of the local rings at
$i(\xi)$ and $\phi(\xi)$ with that of $U$ at $\xi$.

Source statement: "The function $\varsigma$ is constant with value $m$, and $S$ is the closure of
$U_2$ in $Y_2$. In particular, $S$ is an irreducible component of $Y_2$. Moreover, $\phi$ induces an
isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $k(Y_1) = \mathcal{O}_{Y_1,\xi_1}$."

The source has for $U$ the open subset $U_1$ of the points of $Y_1$ that the transform maps to
shifted points, with its isomorphism $\phi$ onto an open subset of $Y_2$
(`IsPartnerKernel.exists_iso_pointLocus`, Proposition 3.15). Here $U$ is an integral scheme with
open immersions $i$ to $Y_1$ and $\phi$ to $Y_2$. -/
@[paper Lan26n "lem:partner" "(2)"]
theorem graph_genericPoint [AlgebraicGeometry.IsIntegral Y₁] (i : U ⟶ Y₁) (φ : U ⟶ Y₂)
    [IsOpenImmersion i] [IsOpenImmersion φ] (s : LocallyConstant U ℤ) :
    (∀ z, s z = s (genericPoint U)) ∧ i (genericPoint U) = genericPoint Y₁ ∧
      closure {φ (genericPoint U)} = closure (Set.range φ) ∧
      closure {φ (genericPoint U)} ∈ irreducibleComponents Y₂ ∧
      IsIso (i.stalkMap (genericPoint U)) ∧ IsIso (φ.stalkMap (genericPoint U)) :=
  ⟨fun z ↦ s.isLocallyConstant.apply_eq_of_preconnectedSpace z _,
    genericPoint_eq_of_isOpenImmersion i, closure_singleton_genericPoint φ,
    closure_singleton_genericPoint φ ▸ closure_range_mem_irreducibleComponents φ, inferInstance,
    inferInstance⟩

/-- A vector space of dimension one, over a commutative ring which is a field, is isomorphic to
the ring. -/
private theorem nonempty_linearEquiv_of_finrank_eq_one {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (hR : IsField R) (h : Module.finrank R M = 1) : Nonempty (R ≃ₗ[R] M) := by
  let := hR.toField
  have := Module.finite_of_finrank_eq_succ h
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ((Module.finrank_self R).trans h.symm)

omit [AlgebraicGeometry.IsProper f₂] [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (4), the first claim for $Y_1$: the stalk of $\omega_{Y_1}$ at
the first projection of $v_0$ is free of rank one.

Source statement: "Then $\omega_{Y_1,\xi_1}$ and $\omega_{Y_2,\xi_2}$ are $k(Y_1)$-vector spaces of
dimension one."

The first projection of $v_0$ is $\xi_1$ by `fst_graphMap_apply`. -/
@[paper Lan26n "lem:partner" "(4), the dimension for the first factor"]
theorem nonempty_stalk_dualizingSheaf_graphMap_fst
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁) :
    Nonempty (Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁)) := by
  have : AlgebraicGeometry.IsNoetherian Y₁ := isNoetherian_of_locallyOfFiniteType f₁
  have h := (graphStalkEquivFst w (genericPoint U)).toMulEquiv.isField
    (Field.toIsField U.functionField)
  exact nonempty_linearEquiv_of_finrank_eq_one h (finrank_stalk_dualizingSheaf_eq_one f₁ h₁ hd₁ h)

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion i] in
/-- **Lemma 4.11** (`lem:partner`), (4), the first claim for $Y_2$: the stalk of $\omega_{Y_2}$ at
the second projection of $v_0$ is free of rank one.

Source statement: "Then $\omega_{Y_1,\xi_1}$ and $\omega_{Y_2,\xi_2}$ are $k(Y_1)$-vector spaces of
dimension one."

The second projection of $v_0$ is $\xi_2$ by `snd_graphMap_apply`. -/
@[paper Lan26n "lem:partner" "(4), the dimension for the second factor"]
theorem nonempty_stalk_dualizingSheaf_graphMap_snd
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂) :
    Nonempty (Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂)) := by
  have : AlgebraicGeometry.IsNoetherian Y₂ := isNoetherian_of_locallyOfFiniteType f₂
  have h := (graphStalkEquivSnd w (genericPoint U)).toMulEquiv.isField
    (Field.toIsField U.functionField)
  exact nonempty_linearEquiv_of_finrank_eq_one h (finrank_stalk_dualizingSheaf_eq_one f₂ h₂ hd₂ h)

/-- **Lemma 4.11** (`lem:partner`), (4), the source and the target of the comparison: the products
identify $H^{-m}(E_{v_0}) \otimes \omega_{Y_i,\xi_i}$ with $H^{-m}$ of the stalk at $v_0$ of
$E \otimes^{\mathbf{L}} \mathbf{L}p_i^*\omega_{Y_i}$, for $i = 1, 2$.

Source statement: "… as a map
$H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_1,\xi_1} \to
H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_2,\xi_2}$."

The tensor products are over the local rings at $\xi_1$ and $\xi_2$, which are both identified
with $k(Y_1)$. -/
@[paper Lan26n "lem:partner" "(4), the tensor products"]
theorem bijective_tensorStalkProduct_dualizingSheaf
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Function.Bijective ((pullback.fst f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₁) (-s (genericPoint U))) ∧
      Function.Bijective ((pullback.snd f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₂) (-s (genericPoint U))) := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨e₁⟩ := nonempty_stalk_dualizingSheaf_graphMap_fst w h₁ hd₁
  obtain ⟨e₂⟩ := nonempty_stalk_dualizingSheaf_graphMap_snd w h₂ hd₂
  obtain ⟨c⟩ := nonempty_locallyConstantShift_iso_of_forall_eq L s
    fun z ↦ s.isLocallyConstant.apply_eq_of_preconnectedSpace z (genericPoint U)
  obtain ⟨t⟩ := nonempty_homology_derivedStalk_graphMap_linearEquiv w (genericPoint U)
    (Field.toIsField U.functionField) hL (e ≪≫ (derivedPushforward _).mapIso c)
  have : _root_.IsNoetherian ((pullback f₁ f₂).presheaf.stalk (graphMap w (genericPoint U)))
      (IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk (graphMap w (genericPoint U)))) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have := isNoetherian_of_linearEquiv t.symm
  exact ⟨Scheme.Hom.bijective_tensorStalkProduct _ _ E e₁,
    Scheme.Hom.bijective_tensorStalkProduct _ _ E e₂⟩

/-- **Lemma 4.11** (`lem:partner`), (4), the last claim: **the stalks of the dualizing sheaves at
the generic point of a graph.**

Source statement: "… and there exists a unique $k(Y_1)$-linear isomorphism
$\psi\colon \omega_{Y_1,\xi_1} \to \omega_{Y_2,\xi_2}$ such that $H^{-m}(\theta_{v_0})$ is the
tensor product of the identity of $H^{-m}(E_{v_0})$ with $\psi$, as a map
$H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_1,\xi_1} \to
H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_2,\xi_2}$."

The first condition says that $\psi$ is linear along the identification of the local rings at
$\xi_1$ and $\xi_2$.  The second says that $H^{-m}(\theta_{v_0})$ maps the product of $a$ and $x$ to
that of $a$ and $\psi(x)$; by `bijective_tensorStalkProduct_dualizingSheaf` these products generate
the source and the target and identify them with the printed tensor products. -/
@[paper Lan26n "lem:partner" "(4), the comparison"]
theorem existsUnique_addEquiv_stalk_dualizingSheaf
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :
    ∃! ψ : (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁) ≃+
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂),
      (∀ c x, ψ (c • x) = (graphStalkEquivSnd w (genericPoint U)).symm
        (graphStalkEquivFst w (genericPoint U) c) • ψ x) ∧
      ∀ a x, (DerivedCategory.homologyFunctor _ (-s (genericPoint U) + 0)).map
          ((derivedStalkFunctor (graphMap w (genericPoint U))).map θ.hom)
            ((pullback.fst f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
              (dualizingSheaf f₁) (-s (genericPoint U)) a x) =
        (pullback.snd f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
          (dualizingSheaf f₂) (-s (genericPoint U)) a (ψ x) := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨e₁⟩ := nonempty_stalk_dualizingSheaf_graphMap_fst w h₁ hd₁
  obtain ⟨e₂⟩ := nonempty_stalk_dualizingSheaf_graphMap_snd w h₂ hd₂
  obtain ⟨c⟩ := nonempty_locallyConstantShift_iso_of_forall_eq L s
    fun z ↦ s.isLocallyConstant.apply_eq_of_preconnectedSpace z (genericPoint U)
  exact existsUnique_addEquiv_graphMap w (genericPoint U) hL (e ≪≫ (derivedPushforward _).mapIso c)
    e₁ e₂ θ

/-- **Lemma 4.11** (`lem:partner`), (4), the second claim: the source and the target of the stalk at
$v_0$ of an isomorphism of the twists of $E$ by the dualizing sheaves have cohomology only in degree
$-\varsigma(\xi)$.

Source statement: "Moreover, for every isomorphism $\theta$ as in (1), the source and the target of
its stalk $\theta_{v_0}$ at $v_0$ have cohomology only in degree $-m$". -/
@[paper Lan26n "lem:partner" "(4), the degrees"]
theorem isZero_homology_stalk_tensor_dualizingSheaf
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) {n : ℤ}
    (hn : n ≠ -s (genericPoint U)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((derivedPullback (pullback.fst f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))))) ∧
      IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((derivedPullback (pullback.snd f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))))) := by
  obtain ⟨e₁⟩ := nonempty_stalk_dualizingSheaf_graphMap_fst w h₁ hd₁
  obtain ⟨e₂⟩ := nonempty_stalk_dualizingSheaf_graphMap_snd w h₂ hd₂
  obtain ⟨c⟩ := nonempty_locallyConstantShift_iso_of_forall_eq L s
    fun z ↦ s.isLocallyConstant.apply_eq_of_preconnectedSpace z (genericPoint U)
  have h := isZero_homology_derivedStalk_graphMap w (genericPoint U) hL
    (e ≪≫ (derivedPushforward _).mapIso c) hn
  exact ⟨Scheme.Hom.isZero_homology_stalk_derivedTensor _ _ E e₁ h,
    Scheme.Hom.isZero_homology_stalk_derivedTensor _ _ E e₂ h⟩

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (3), the last claim: **the stalk of the kernel at the generic
point of the graph** is $\kappa(v_0)[\varsigma(\xi)]$.

Source statement: "In fact, $E_{v_0} \cong \kappa(v_0)[m]$ in
$D(\mathcal{O}_{Y_1 \times_k Y_2,v_0})$."

The isomorphism `e` says that the restriction of the kernel to $U \times_k Y_2$ is a shifted
invertible sheaf on the graph of $\phi$ (Proposition 3.15 (2)). -/
@[paper Lan26n "lem:partner" "(3), the stalk of the kernel"]
theorem nonempty_derivedStalk_genericPoint_iso
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Nonempty ((derivedStalkFunctor (graphMap w (genericPoint U))).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of ((pullback f₁ f₂).presheaf.stalk (graphMap w (genericPoint U)))
          (IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk
            (graphMap w (genericPoint U))))))⟦s (genericPoint U)⟧) := by
  obtain ⟨c⟩ := nonempty_locallyConstantShift_iso_of_forall_eq L s
    fun z ↦ s.isLocallyConstant.apply_eq_of_preconnectedSpace z (genericPoint U)
  exact nonempty_derivedStalk_graphMap_iso_residueField w (genericPoint U)
    (Field.toIsField U.functionField) hL (e ≪≫ (derivedPushforward _).mapIso c)

end Graph

end DCAG.FieldKernels
