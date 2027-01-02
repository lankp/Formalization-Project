/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import Preliminaries.Categories.Monoidal.Cartesian.Translation
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.AdjointKernels
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform.Defs

/-!
# Translations transported by a Fourier–Mukai equivalence

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$ which are Fourier–Mukai partners given by
$E$, and let a group scheme $G$ over $k$ act on $Y_1$. A rational point $\lambda$ of $G$ gives an
automorphism $\mu_\lambda$ of $Y_1$, and the functor
$\Theta_\lambda = \Phi_E \circ \mathbf{R}(\mu_\lambda)_* \circ \Phi_{\mathbf{L}s^*E^r}$ is the
corresponding autoequivalence for $Y_2$.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform`:
  $\Theta_\lambda$ is an equivalence on the bounded complexes with coherent cohomology.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_one_iso` and
  `DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso`:
  $\Theta_1 \cong \mathrm{id}$ and
  $\Theta_{\lambda\lambda'} \cong \Theta_\lambda \circ \Theta_{\lambda'}$ on these complexes.

## Tags

Fourier–Mukai partner, group action, autoequivalence
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open DCAG.CategoricalPreliminaries AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

section Pushforward

variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- The derived direct image along a proper morphism of Noetherian schemes, on the bounded complexes
with coherent cohomology. -/
abbrev properPushforward (f : X ⟶ Y) [IsProper f] :
    (boundedCoherentDerived X).FullSubcategory ⥤ (boundedCoherentDerived Y).FullSubcategory :=
  (boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙ derivedPushforward f)
    fun M ↦ mem_boundedCoherentDerived_derivedPushforward f M.obj M.property

end Pushforward

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]

instance isIso_translateHom (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) : IsIso (translateHom f₁ l) :=
  inferInstanceAs (IsIso ((Over.forget _).map (ModObj.translate (Over.mk f₁) l)))

section Translate

variable [AlgebraicGeometry.IsNoetherian Y₁]

/-- The functor $\mathbf{R}(\mu_\lambda)_*$ on the bounded complexes with coherent cohomology. -/
abbrev translatePushforward (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (boundedCoherentDerived Y₁).FullSubcategory ⥤ (boundedCoherentDerived Y₁).FullSubcategory :=
  properPushforward (translateHom f₁ l)

/-- $\mathbf{R}(\mu_1)_*$ is the identity. -/
def translatePushforwardOneIso :
    translatePushforward f₁ (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≅ 𝟭 _ :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ι _) (eqToIso (congrArg derivedPushforward
      (congrArg CommaMorphism.left (ModObj.translate_one (X := Over.mk f₁) (G := G)))) ≪≫
        derivedPushforwardIdIso Y₁))

/-- $\mathbf{R}(\mu_{\lambda\lambda'})_*$ is the composition of $\mathbf{R}(\mu_{\lambda'})_*$ and
$\mathbf{R}(\mu_\lambda)_*$. -/
def translatePushforwardMulIso (l l' : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    translatePushforward f₁ (l * l') ≅ translatePushforward f₁ l' ⋙ translatePushforward f₁ l :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ι _) (derivedPushforwardFactorIso _ _ _
      (congrArg CommaMorphism.left (ModObj.translate_mul (X := Over.mk f₁) l l')).symm).symm)

instance isEquivalence_translatePushforward (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translatePushforward f₁ l).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (translatePushforward f₁ l) (translatePushforward f₁ l⁻¹)
    ((translatePushforwardOneIso f₁).symm ≪≫
      eqToIso (congrArg (translatePushforward f₁) (inv_mul_cancel l)).symm ≪≫
      translatePushforwardMulIso f₁ l⁻¹ l)
    ((translatePushforwardMulIso f₁ l l⁻¹).symm ≪≫
      eqToIso (congrArg (translatePushforward f₁) (mul_inv_cancel l)) ≪≫
      translatePushforwardOneIso f₁)).isEquivalence_functor

end Translate

variable [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂]

namespace IsPartnerKernel

variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

omit [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂] in
/-- $\Phi_E$ and $\Phi_{\mathbf{L}s^*E^r}$ are quasi-inverse equivalences of the categories of
bounded complexes with coherent cohomology. -/
theorem exists_equivalence_boundedCoherentDerived :
    ∃ e : (boundedCoherentDerived Y₁).FullSubcategory ≌ (boundedCoherentDerived Y₂).FullSubcategory,
      Nonempty (e.functor ⋙ (boundedCoherentDerived Y₂).ι ≅
        (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E) ∧
      Nonempty (e.inverse ⋙ (boundedCoherentDerived Y₁).ι ≅ (boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))) := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := hE.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
  have h₁ := hE.isEquivalenceOn_boundedCoherentDerived
  have h₂ := hE.swapKernel_rightKernel.isEquivalenceOn_boundedCoherentDerived
  exact ⟨CategoryTheory.Equivalence.mk
    ((boundedCoherentDerived Y₂).lift ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E)
      fun M ↦ h₁.1 M.obj M.property)
    ((boundedCoherentDerived Y₁).lift ((boundedCoherentDerived Y₂).ι ⋙
      fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))) fun M ↦ h₂.1 M.obj M.property)
    (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso a.symm)
    (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso b),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

omit hE [IsProper f₁] [IsProper f₂] in
/-- If $e$ is an equivalence with $e \cong \Phi_E$ and $e^{-1} \cong \Phi_{\mathbf{L}s^*E^r}$, then
$\Theta_\lambda \cong e \circ \mathbf{R}(\mu_\lambda)_* \circ e^{-1}$. -/
def translationTransformIso
    (e : (boundedCoherentDerived Y₁).FullSubcategory ≌ (boundedCoherentDerived Y₂).FullSubcategory)
    (a : e.functor ⋙ (boundedCoherentDerived Y₂).ι ≅
      (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E)
    (b : e.inverse ⋙ (boundedCoherentDerived Y₁).ι ≅ (boundedCoherentDerived Y₂).ι ⋙
      fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)))
    (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (e.inverse ⋙ translatePushforward f₁ l ⋙ e.functor) ⋙ (boundedCoherentDerived Y₂).ι ≅
      (boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E l :=
  Functor.isoWhiskerLeft (e.inverse ⋙ translatePushforward f₁ l) a ≪≫
    Functor.isoWhiskerRight b (derivedPushforward (translateHom f₁ l) ⋙ fourierMukai f₁ f₂ E)

/-- **Notation 5.12 (equivalence)** (`not:group`).

Source statement: "$\Theta_\lambda$ is an equivalence."

The functor $\Theta_\lambda$ is an equivalence on the bounded complexes with coherent
cohomology. -/
@[paper Lan26n "not:group" "(equivalence)"]
theorem isEquivalenceOn_translationTransform (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    IsEquivalenceOn (boundedCoherentDerived Y₂) (boundedCoherentDerived Y₂)
      (translationTransform f₁ f₂ E l) := by
  obtain ⟨e, ⟨a⟩, ⟨b⟩⟩ := hE.exists_equivalence_boundedCoherentDerived
  have : (boundedCoherentDerived Y₂).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _)
  exact Equivalence.isEquivalenceOn_of_iso (e.inverse ⋙ translatePushforward f₁ l ⋙ e.functor)
    (translationTransformIso e a b l)

variable (G) in
/-- **Notation 5.12 (unit)** (`not:group`).

Source statement: "$\Theta_{1_G}$ is isomorphic to the identity functor."

$\Theta_1$ is the identity on the bounded complexes with coherent cohomology. -/
@[paper Lan26n "not:group" "(unit)"]
theorem nonempty_translationTransform_one_iso :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        translationTransform f₁ f₂ E (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≅
      (boundedCoherentDerived Y₂).ι) := by
  obtain ⟨e, ⟨a⟩, ⟨b⟩⟩ := hE.exists_equivalence_boundedCoherentDerived
  exact ⟨(translationTransformIso e a b 1).symm ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft e.inverse
      (Functor.isoWhiskerRight (translatePushforwardOneIso f₁) e.functor) ≪≫ e.counitIso) _⟩

/-- **Notation 5.12 (products)** (`not:group`).

Source statement: "$\Theta_{\lambda \lambda^\prime} \cong \Theta_\lambda \circ
\Theta_{\lambda^\prime}$ for closed points $\lambda$ and $\lambda^\prime$ of $G$."

$\Theta_{\lambda\lambda'} \cong \Theta_\lambda \circ \Theta_{\lambda'}$ on the bounded complexes
with coherent cohomology. -/
@[paper Lan26n "not:group" "(products)"]
theorem nonempty_translationTransform_mul_iso (l l' : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E (l * l') ≅
      (boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E l' ⋙
        translationTransform f₁ f₂ E l) := by
  obtain ⟨e, ⟨a⟩, ⟨b⟩⟩ := hE.exists_equivalence_boundedCoherentDerived
  exact ⟨(translationTransformIso e a b (l * l')).symm ≪≫ Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft e.inverse
        (Functor.isoWhiskerRight (translatePushforwardMulIso f₁ l l') e.functor ≪≫
          Functor.isoWhiskerLeft (translatePushforward f₁ l') (Functor.isoWhiskerRight e.unitIso
            (translatePushforward f₁ l ⋙ e.functor)))) (ObjectProperty.ι _) ≪≫
    Functor.isoWhiskerLeft (e.inverse ⋙ translatePushforward f₁ l' ⋙ e.functor)
      (translationTransformIso e a b l) ≪≫
    Functor.isoWhiskerRight (translationTransformIso e a b l') (translationTransform f₁ f₂ E l)⟩

end IsPartnerKernel

end DCAG.FieldKernels
