/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors

/-!
# The integral transform of the exchanged kernel in both variables

Let $s \colon Y_2 \times_S Y_1 \to Y_1 \times_S Y_2$ exchange the factors.  The isomorphism
$\Phi_{\mathbf Ls^*A}(B) \cong \mathbf R(p_1)_*(\mathbf Lp_2^*B \otimes^{\mathbf L} A)$ is
natural in $A$ and $B$.

## Main definitions

* `DCAG.FieldKernels.fourierMukaiSwapKernelNatIso`: the isomorphism of functors of two
  variables.

## Main results

* `DCAG.FieldKernels.fourierMukaiSwapKernelIso_commSq`: the naturality for morphisms.

## References

* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open AlgebraicGeometry CategoryTheory Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Isomorphism

variable {W' W X Y : Scheme.{u}} (e : W' ⟶ W) [IsIso e] {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X}
  {q' : W' ⟶ Y}

/-- The square with sides `a` and `b` and the components of the isomorphisms of functors `i` and
`i'` commutes. -/
private def IsoSq {C D : Type*} [Category* C] [Category* D] {F G F' G' : C ⥤ D}
    (i : F ≅ G) (i' : F' ≅ G') (A B : C) (a : F.obj A ⟶ F'.obj B) (b : G.obj A ⟶ G'.obj B) :
    Prop :=
  CommSq a (i.hom.app A) (i'.hom.app B) b

section Chain

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  (P : A ⥤ B) (P' : A ⥤ B') (E : B ⥤ B') (E' : B' ⥤ B) (Q : B ⥤ C) (Q' : B' ⥤ C)
  (T : B ⥤ B) (T' : B' ⥤ B') (i₁ : P ⋙ E ≅ P') (i₂ : T ⋙ E ≅ E ⋙ T') (i₃ : E' ⋙ Q ≅ Q')
  (i₄ : 𝟭 B ≅ E ⋙ E')

/-- The composite of the four isomorphisms of `spanPullbackIso`, for functors between arbitrary
categories. -/
private def spanChainIso : P' ⋙ T' ⋙ Q' ≅ P ⋙ T ⋙ Q :=
  Functor.isoWhiskerRight i₁.symm (T' ⋙ Q') ≪≫
    Functor.isoWhiskerLeft P (Functor.isoWhiskerRight i₂.symm Q' ≪≫
      Functor.isoWhiskerLeft (T ⋙ E) i₃.symm ≪≫
        Functor.isoWhiskerLeft T (Functor.isoWhiskerRight i₄.symm Q))

/-- Commutative squares for the first two isomorphisms give one for the composite. -/
private theorem spanChainIso_commSq {U : B ⥤ B} {U' : B' ⥤ B'} {j₂ : U ⋙ E ≅ E ⋙ U'} {M N : A}
    {a₀ : T'.obj (P'.obj M) ⟶ U'.obj (P'.obj N)}
    {a₁ : T'.obj (E.obj (P.obj M)) ⟶ U'.obj (E.obj (P.obj N))}
    {a₂ : T.obj (P.obj M) ⟶ U.obj (P.obj N)}
    (h₁ : CommSq a₀ (T'.map (i₁.inv.app M)) (U'.map (i₁.inv.app N)) a₁)
    (h₂ : CommSq a₁ (i₂.inv.app (P.obj M)) (j₂.inv.app (P.obj N)) (E.map a₂)) :
    IsoSq (spanChainIso P P' E E' Q Q' T T' i₁ i₂ i₃ i₄)
      (spanChainIso P P' E E' Q Q' U U' i₁ j₂ i₃ i₄) M N (Q'.map a₀) (Q.map a₂) :=
  (Q'.map_commSq h₁).vert_comp ((Q'.map_commSq h₂).vert_comp
    ((i₃.inv.commSq (E.map a₂)).vert_comp (Q.map_commSq (i₄.inv.commSq a₂))))

end Chain

/-- The isomorphism `spanPullbackIso` is an instance of `spanChainIso`. -/
private theorem spanPullbackIso_eq (hp : e ≫ p = p') (hq : e ≫ q = q')
    (A : DerivedCategory W.Modules) :
    spanPullbackIso e hp hq A =
      spanChainIso (derivedPullback p) (derivedPullback p') (derivedPullback e)
        (derivedPushforward e) (derivedPushforward q)
      (derivedPushforward q') ((derivedTensor W).flip.obj A)
        ((derivedTensor W').flip.obj ((derivedPullback e).obj A))
      (Scheme.Modules.derivedPullbackFactorIso e p p' hp) (derivedPullbackTensorIso e A)
      (Scheme.Modules.derivedPushforwardFactorIso e q q' hq) (Scheme.Modules.derivedUnitIso e) :=
  rfl

/-- The isomorphism `spanPullbackIso` is natural in the complex and in the kernel. -/
theorem spanPullbackIso_commSq (hp : e ≫ p = p') (hq : e ≫ q = q')
    {M N : DerivedCategory X.Modules} (m : M ⟶ N) {A B : DerivedCategory W.Modules} (u : A ⟶ B) :
    CommSq ((derivedPushforward q').map
      (dtenMap ((derivedPullback p').map m) ((derivedPullback e).map u)))
      ((spanPullbackIso e hp hq A).hom.app M) ((spanPullbackIso e hp hq B).hom.app N)
      ((derivedPushforward q).map (dtenMap ((derivedPullback p).map m) u)) := by
  have h₁ := dtenMap_commSq_left
    ((Scheme.Modules.derivedPullbackFactorIso e p p' hp).inv.commSq m) ((derivedPullback e).map u)
  have h₂ := (derivedPullbackTensorIso_commSq e ((derivedPullback p).map m) u).vert_inv
  refine (congrArg₂ (fun i i' ↦ IsoSq i i' M N
    ((derivedPushforward q').map (dtenMap ((derivedPullback p').map m) ((derivedPullback e).map u)))
    ((derivedPushforward q).map (dtenMap ((derivedPullback p).map m) u)))
      (spanPullbackIso_eq e hp hq A) (spanPullbackIso_eq e hp hq B)).mpr ?_
  apply spanChainIso_commSq
  · exact h₁
  · exact h₂

end Isomorphism

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

/-- The components of `fourierMukaiSwapKernelIso` are those of `spanPullbackIso`. -/
theorem fourierMukaiSwapKernelIso_hom_app (A : DerivedCategory (pullback f₁ f₂).Modules)
    (M : DerivedCategory Y₂.Modules) :
    (fourierMukaiSwapKernelIso f₁ f₂ A).hom.app M =
      (spanPullbackIso (pullbackSymmetry f₂ f₁).hom (pullbackSymmetry_hom_comp_snd f₂ f₁)
        (pullbackSymmetry_hom_comp_fst f₂ f₁) A).hom.app M :=
  congrArg (fun i : fourierMukai f₂ f₁ (swapKernel f₁ f₂ A) ≅ derivedPullback (pullback.snd f₁ f₂) ⋙
      (derivedTensor (pullback f₁ f₂)).flip.obj A ⋙ derivedPushforward (pullback.fst f₁ f₂) ↦
        i.hom.app M)
    (show fourierMukaiSwapKernelIso f₁ f₂ A = spanPullbackIso (pullbackSymmetry f₂ f₁).hom
      (pullbackSymmetry_hom_comp_snd f₂ f₁) (pullbackSymmetry_hom_comp_fst f₂ f₁) A from rfl)

/-- The isomorphism
$\Phi_{\mathbf Ls^*A}(B) \cong \mathbf R(p_1)_*(\mathbf Lp_2^*B \otimes^{\mathbf L} A)$ is
natural in $A$ and $B$. -/
theorem fourierMukaiSwapKernelIso_commSq {M N : DerivedCategory Y₂.Modules} (m : M ⟶ N)
    {A B : DerivedCategory (pullback f₁ f₂).Modules} (u : A ⟶ B) :
    CommSq (fourierMukaiMap f₂ f₁ m ((derivedPullback (pullbackSymmetry f₂ f₁).hom).map u))
      ((fourierMukaiSwapKernelIso f₁ f₂ A).hom.app M)
      ((fourierMukaiSwapKernelIso f₁ f₂ B).hom.app N)
      ((derivedPushforward (pullback.fst f₁ f₂)).map
        (dtenMap ((derivedPullback (pullback.snd f₁ f₂)).map m) u)) :=
  have h := spanPullbackIso_commSq (pullbackSymmetry f₂ f₁).hom
    (pullbackSymmetry_hom_comp_snd f₂ f₁) (pullbackSymmetry_hom_comp_fst f₂ f₁) m u
  ⟨(congrArg (_ ≫ ·) (fourierMukaiSwapKernelIso_hom_app f₁ f₂ B N)).trans
    (h.w.trans (congrArg (· ≫ _) (fourierMukaiSwapKernelIso_hom_app f₁ f₂ A M).symm))⟩

/-- The complex of the value of `swapKernelFunctor` at $A$ is $\mathbf Ls^*A$. -/
@[simp]
theorem swapKernelFunctor_obj_obj (A : QuasicoherentDerivedCategory (pullback f₁ f₂)) :
    ((swapKernelFunctor f₁ f₂).obj A).obj = swapKernel f₁ f₂ A.obj := rfl

variable [QuasiCompact f₂] [QuasiSeparated f₂]

/-- **Remark 3.2** (`eq:swap`).

Source statement: "Hence, the integral transform from $D_{\operatorname{qc}}(Y_2)$ to
$D_{\operatorname{qc}}(Y_1)$ with kernel $\mathbf{L}s^\ast A\in D_{\operatorname{qc}}(Y_2 \times_k
Y_1)$ satisfies $\Phi_{\mathbf{L}s^\ast A}(B) = \mathbf{R}(p_1 \circ s)_\ast (\mathbf{L}(p_2 \circ
s)^\ast B \otimes^{\mathbf{L}} \mathbf{L}s^\ast A) \cong \mathbf{R}(p_1)_\ast (\mathbf{L}(p_2)^\ast
B \otimes^{\mathbf{L}} A)$. This isomorphism is natural in $A$ and $B$."

The two sides are isomorphic as functors of the two variables $B$ and $A$, and the components are
those of `fourierMukaiSwapKernelIso`.  The base is any scheme, and $Y_2$ is quasi-compact and
quasi-separated over it. -/
@[paper Lan26n "3.2"]
def fourierMukaiSwapKernelNatIso :
    fourierMukaiBifunctor f₂ f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (swapKernelFunctor f₁ f₂) ≅
      reverseTransformBifunctor f₁ f₂ :=
  NatIso.ofComponents₂
    (fun M A ↦ ObjectProperty.isoMk _ ((fourierMukaiSwapKernelIso f₁ f₂ A.obj).app M.obj))
    (fun m A ↦ ObjectProperty.hom_ext _ <|
      (congrArg (fun t ↦ fourierMukaiMap f₂ f₁ m.hom t ≫ _)
        ((derivedPullback (pullbackSymmetry f₂ f₁).hom).map_id A.obj).symm).trans
          (fourierMukaiSwapKernelIso_commSq f₁ f₂ m.hom (𝟙 A.obj)).w)
    (fun M _ _ u ↦ ObjectProperty.hom_ext _
      (fourierMukaiSwapKernelIso_commSq f₁ f₂ (𝟙 M.obj) u.hom).w)

/-- The components of `fourierMukaiSwapKernelNatIso` are those of `fourierMukaiSwapKernelIso`. -/
theorem fourierMukaiSwapKernelNatIso_hom_app_app (M : QuasicoherentDerivedCategory Y₂)
    (A : QuasicoherentDerivedCategory (pullback f₁ f₂)) :
    ((fourierMukaiSwapKernelNatIso f₁ f₂).hom.app M).app A =
      (ObjectProperty.isoMk _
        ((fourierMukaiSwapKernelIso f₁ f₂ A.obj).app M.obj)).hom := rfl

end DCAG.FieldKernels
