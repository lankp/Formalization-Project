/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.ProjectiveLineOverDivisor

/-!
# Comparison of two parts for a divisor in a product of two projective line bundles

Let $A$ and $B$ be projective line bundles over $X$ and let $H \subset A \times_X B$ be a divisor of
class $\mathcal{O}(1,1)$, with projections $\pi_1$ and $\pi_2$. The derived category of $H$ has a
part $D_1$ that is complementary to the inverse images from $A$ and a part $D_2$ that is
complementary to those from $B$. The two parts are equivalent.

## Main results

* `DCAG.CayleyTrick.isEquivalenceOn_of_two_projectiveLineBundles`: an exact functor that vanishes on
  $\pi_1^*D(A) \otimes \mathcal{O}(0,1)$ and is an equivalence on $D_1$ is one on $D_2$.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

@[expose] public noncomputable section

namespace DCAG.CayleyTrick

open CategoryTheory Limits Pretriangulated MonoidalCategory CategoricalPreliminaries
open DCAG.Equivalence

variable {X A B H E : Type*} [Category* X] [Category* A] [Category* B] [Category* H] [Category* E]
  [MonoidalCategory X] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory H]
  [SymmetricCategory X] [SymmetricCategory A] [SymmetricCategory B] [SymmetricCategory H]
  [HasZeroObject X] [HasShift X ℤ] [Preadditive X] [∀ n : ℤ, (shiftFunctor X n).Additive]
  [Pretriangulated X] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasZeroObject B] [HasShift B ℤ] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [IsTriangulated H]
  [HasZeroObject E] [HasShift E ℤ] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]
  [∀ K : X, (tensorRight K).CommShift ℤ] [∀ K : X, (tensorRight K).IsTriangulated]
  [∀ K : A, (tensorRight K).CommShift ℤ] [∀ K : A, (tensorRight K).IsTriangulated]
  [∀ K : B, (tensorRight K).CommShift ℤ] [∀ K : B, (tensorRight K).IsTriangulated]
  [∀ K : H, (tensorRight K).CommShift ℤ] [∀ K : H, (tensorRight K).IsTriangulated]
  {q₁ : X ⥤ A} {q₁' : A ⥤ X} [q₁.Monoidal] (adjq₁ : q₁ ⊣ q₁')
  [∀ K M, IsIso (adjq₁.projectionMap K M)] [∀ K, IsIso (adjq₁.unit.app K)]
  {q₂ : X ⥤ B} {q₂' : B ⥤ X} [q₂.Monoidal] (adjq₂ : q₂ ⊣ q₂')
  [∀ K M, IsIso (adjq₂.projectionMap K M)] [∀ K, IsIso (adjq₂.unit.app K)]
  {π₁ : A ⥤ H} {π₁' : H ⥤ A} [π₁.Monoidal] (adjπ₁ : π₁ ⊣ π₁')
  [∀ K M, IsIso (adjπ₁.projectionMap K M)] [∀ K, IsIso (adjπ₁.unit.app K)]
  {π₂ : B ⥤ H} {π₂' : H ⥤ B} [π₂.Monoidal] (adjπ₂ : π₂ ⊣ π₂')
  [∀ K M, IsIso (adjπ₂.projectionMap K M)] [∀ K, IsIso (adjπ₂.unit.app K)]
  [q₁'.CommShift ℤ] [q₁'.IsTriangulated] [q₂'.CommShift ℤ] [q₂'.IsTriangulated]
  [π₂.CommShift ℤ] [π₂.IsTriangulated] [π₁'.CommShift ℤ] [π₁'.IsTriangulated]
  (θ : q₁ ⋙ π₁ ≅ q₂ ⋙ π₂) (θ' : π₁' ⋙ q₁' ≅ π₂' ⋙ q₂')
  {L₁ L₁' : A} {L₂ L₂' : B} (e₁ : L₁ ⊗ L₁' ≅ 𝟙_ A) (e₂ : L₂ ⊗ L₂' ≅ 𝟙_ B)
  (hq₁ : IsZero (q₁'.obj L₁')) (hq₂ : IsZero (q₂'.obj L₂'))
  (hL₁ : ∀ K, IsZero (q₁'.obj K) → IsZero (q₁'.obj (K ⊗ L₁)) → IsZero K)
  (hL₂ : ∀ K, IsZero (q₂'.obj K) → IsZero (q₂'.obj (K ⊗ L₂)) → IsZero K)
  {D₁ D₂ : ObjectProperty H} [D₁.IsTriangulated] [D₂.IsTriangulated] [D₁.IsClosedUnderIsomorphisms]
  {P : ObjectProperty E} [P.IsClosedUnderIsomorphisms]

include adjq₁ adjq₂ adjπ₁ adjπ₂ θ θ' e₁ e₂ hq₁ hq₂ hL₁ hL₂ in
/-- **The two parts for a divisor of class $\mathcal{O}(1,1)$ are equivalent** ([JL22, Theorem 3.1]
for modules of rank two). Let $D_1$ and $D_2$ be the parts of $D(H)$ that are complementary to the
inverse images from the projective line bundles $A$ and $B$ over $X$, in the sense of the
decompositions $\langle D_1, \pi_1^*D(A)(0,1) \rangle$ and $\langle \pi_2^*D(B), D_2 \rangle$. An
exact functor that vanishes on $\pi_1^*D(A)(0,1)$ and is an equivalence on $D_1$ is an equivalence
on $D_2$. -/
theorem isEquivalenceOn_of_two_projectiveLineBundles
    (h₁ : ∀ K, D₁ K → IsZero (π₁'.obj (K ⊗ π₂.obj L₂')))
    (h₂ : ∀ K, D₂ K → IsZero (π₂'.obj (K ⊗ π₁.obj L₁')))
    (hπ₁ : π₁.essImage ≤ D₁.rightOrthogonal) (hπ₂ : π₂.essImage ≤ D₂.rightOrthogonal)
    (hD₂ : D₂ ≤ (π₁ ⋙ tensorRight (π₂.obj L₂)).essImage.extensionProduct D₁)
    (hD₁ : D₁ ≤ D₂.extensionProduct π₂.essImage)
    (T : H ⥤ E) [T.CommShift ℤ] [T.IsTriangulated]
    (hT : ∀ K, IsZero (T.obj (π₁.obj K ⊗ π₂.obj L₂))) (hT₁ : IsEquivalenceOn D₁ P T) :
    IsEquivalenceOn D₂ P T := by
  have : π₂.Full :=
    have : IsIso adjπ₂.unit := NatIso.isIso_of_isIso_app _
    adjπ₂.fullyFaithfulLOfIsIsoUnit.full
  let ε₂ : π₂.obj L₂ ⊗ π₂.obj L₂' ≅ 𝟙_ H :=
    Functor.Monoidal.μIso π₂ _ _ ≪≫ π₂.mapIso e₂ ≪≫ (Functor.Monoidal.εIso π₂).symm
  refine ObjectProperty.isEquivalenceOn_of_semiorthogonal
    (V₁ := (π₁ ⋙ tensorRight (π₂.obj L₂)).essImage) (U₁ := π₁.essImage) (U₂ := π₂.essImage)
    ?_ hD₂ hπ₁ hπ₂ hD₁ ?_ ?_ T ?_ hT₁
  · rintro K hK V k ⟨M, ⟨e⟩⟩
    rw [← cancel_epi e.hom, comp_zero]
    exact eq_zero_of_forall_tensor_inverse ε₂
      (fun m ↦ (adjπ₁.homEquiv _ _).injective ((h₁ K hK).eq_of_tgt _ _)) _
  · rintro T hT ⟨M, ⟨e⟩⟩ hK hQ
    have i := (Triangle.isZero₃_iff_isIso₁ _
      ((tensorRight (π₂.obj L₂') ⋙ π₁').map_distinguished _ hT)).1 (h₁ _ hQ)
    have hM : M ≅ π₁'.obj (T.obj₂ ⊗ π₂.obj L₂') := asIso (adjπ₁.unit.app M) ≪≫
      π₁'.mapIso ((tensorCancelIso ε₂).symm ≪≫ whiskerRightIso e _) ≪≫ @asIso _ _ _ _ _ i
    have hz : IsZero (q₁'.obj (M ⊗ L₁')) := by
      have h₃ : IsZero (q₂'.obj (π₂'.obj (T.obj₂ ⊗ π₁.obj L₁') ⊗ L₂')) :=
        q₂'.map_isZero ((tensorRight L₂').map_isZero (h₂ _ hK))
      refine h₃.of_iso (q₁'.mapIso (whiskerRightIso hM _ ≪≫ pushTensorIso adjπ₁ _ _) ≪≫
        θ'.app _ ≪≫ q₂'.mapIso (π₂'.mapIso ?_ ≪≫ (pushTensorIso adjπ₂ _ _).symm))
      exact α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm
    obtain ⟨N, ⟨n⟩⟩ := exists_iso_pull_tensor adjq₁ e₁ hq₁ hL₁ hz
    have n' : M ≅ q₁.obj N := (tensorCancelIso (β_ _ _ ≪≫ e₁ : L₁' ⊗ L₁ ≅ 𝟙_ A)).symm ≪≫
      whiskerRightIso n _ ≪≫ tensorCancelIso (β_ _ _ ≪≫ e₁)
    exact ⟨q₂.obj N ⊗ L₂, ⟨(Functor.Monoidal.μIso π₂ _ _).symm ≪≫
      whiskerRightIso ((θ.app N).symm ≪≫ π₁.mapIso n'.symm) _ ≪≫ e⟩⟩
  · rintro K ⟨hK, M, ⟨e⟩⟩
    have hz : IsZero (q₂'.obj (M ⊗ L₂')) := (q₁'.map_isZero (h₁ K hK)).of_iso
      (q₂'.mapIso (asIso (adjπ₂.unit.app _) ≪≫ π₂'.mapIso ((Functor.Monoidal.μIso π₂ _ _).symm ≪≫
        whiskerRightIso e _)) ≪≫ (θ'.app _).symm)
    obtain ⟨N, ⟨n⟩⟩ := exists_iso_pull_tensor adjq₂ e₂ hq₂ hL₂ hz
    have n' : M ≅ q₂.obj N := (tensorCancelIso (β_ _ _ ≪≫ e₂ : L₂' ⊗ L₂ ≅ 𝟙_ B)).symm ≪≫
      whiskerRightIso n _ ≪≫ tensorCancelIso (β_ _ _ ≪≫ e₂)
    exact ⟨q₁.obj N, ⟨θ.app N ≪≫ π₂.mapIso n'.symm ≪≫ e⟩⟩
  · rintro K ⟨M, ⟨e⟩⟩
    exact (hT M).of_iso (T.mapIso e.symm)

end DCAG.CayleyTrick
