/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.OrlovDecomposition
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import TriangulatedCategories.TwoProjectiveLineBundles

/-!
# A divisor of class $\mathcal{O}(1, 1)$ in the product of two projective line bundles

Let $A$ and $B$ be projective line bundles over a scheme $X$ and $H \subseteq A \times_X B$ an
effective Cartier divisor of class $\mathcal{O}(1, 1)$.  Let $Z_1 \subseteq A$ and
$Z_2 \subseteq B$ be closed subschemes whose inverse images $D_1$ and $D_2$ in $A \times_X B$ are
effective Cartier divisors in $H$.

## Main results

* `DCAG.Duality.isEquivalenceOn_orlovPart_of_two`: the functor
  $p_{1*}(j_1^*(-) \otimes \mathcal{O}(0, -2))$ is an equivalence from the part of
  $D^b_{\mathrm{coh}}(H)$ given by $Z_2$ to $D^b_{\mathrm{coh}}(Z_1)$.
* `DCAG.Duality.isEquivalenceOn_pull_push_of_two`: if $D_1$ and $D_2$ are Tor-independent over $H$,
  then the pullback to $Z_1 \times_X Z_2$ followed by the direct image is an equivalence from
  $D^b_{\mathrm{coh}}(Z_2)$ to $D^b_{\mathrm{coh}}(Z_1)$.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated

universe u

namespace DCAG.Duality

open DerivedPushforward DCAG.Divisors DCAG.CayleyTrick DCAG.CategoricalPreliminaries
open TwistedInverseImageDuality (Std IsDualizing)
open DCAG.Equivalence (isEquivalenceOn_of_natIso)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
local notation "adjS" f:max => twistedInverseImageAdjunction f
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

section OneSide

variable {S P H Z D : Scheme.{u}} [IsNoetherian S] [IsNoetherian P] [IsNoetherian H]
  [IsNoetherian Z] [IsNoetherian D] {ϖ : P ⟶ S} [IsProper ϖ] {ι : H ⟶ P} [IsClosedImmersion ι]
  {i : Z ⟶ S} [IsClosedImmersion i] {j : D ⟶ H} [IsClosedImmersion j] {p : D ⟶ Z} [IsProper p]
  (sq : IsPullback (j ≫ ι) p ϖ i) {𝓛 : P.Modules} (h : IsProjectiveLineBundle ϖ 𝓛)
  {L L' : quasiCoherentDerivedCategory H} (eL : L ⊗ L' ≅ 𝟙_ _)
  (l : L ≅ (Lp ι).obj (lineSingle 𝓛 h.isInvertible)) [IsEffectiveCartierDivisor j.ker]
  {lam : S.Modules}
  (hlam : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property lam)
  (m : lineSingle (divisorSheaf j.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ ϖ)).obj (lineSingle lam hlam) ⊗ L')

omit [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian P] [IsProper ϖ]
  [IsClosedImmersion ι] [IsClosedImmersion i] in
include sq h eL l m in
/-- The objects $j_*p^*G$ are a triangulated subcategory. -/
theorem isTriangulated_orlovPart [Flat p] : (orlovPart p j).IsTriangulated := by
  have := full_push_pull (adjQ p) (adjS j) (boundedCoherent Z)
    (isIso_unit_orlovFunctor sq h eL l hlam m)
  exact inferInstanceAs ((boundedCoherent Z).ι ⋙ Lp p ⋙ Rp j).essImage.IsTriangulated

end OneSide

variable {X A B P H Z₁ Z₂ D₁ D₂ : Scheme.{u}} [IsNoetherian X] [IsNoetherian A] [IsNoetherian B]
  [IsNoetherian P] [IsNoetherian H] [IsNoetherian Z₁] [IsNoetherian Z₂] [IsNoetherian D₁]
  [IsNoetherian D₂] {q₁ : A ⟶ X} [IsProper q₁] {q₂ : B ⟶ X} [IsProper q₂] {pr₁ : P ⟶ A}
  [IsProper pr₁] [Flat pr₁] {pr₂ : P ⟶ B} [IsProper pr₂] [Flat pr₂] (sq : IsPullback pr₁ pr₂ q₁ q₂)
  {𝓛₁ : A.Modules} (h₁ : IsProjectiveLineBundle q₁ 𝓛₁)
  {𝓛₂ : B.Modules} (h₂ : IsProjectiveLineBundle q₂ 𝓛₂)
  {ι : H ⟶ P} [IsClosedImmersion ι] [IsEffectiveCartierDivisor ι.ker]
  (k : lineSingle (divisorSheaf ι.ker) (isInvertible_divisorSheaf _) ≅
    (Lp pr₁).obj (lineSingle 𝓛₁ h₁.isInvertible) ⊗ (Lp pr₂).obj (lineSingle 𝓛₂ h₂.isInvertible))
  {i₁ : Z₁ ⟶ A} [IsClosedImmersion i₁] {j₁ : D₁ ⟶ H} [IsClosedImmersion j₁] {p₁ : D₁ ⟶ Z₁}
  [IsProper p₁] [Flat p₁] (sq₁ : IsPullback (j₁ ≫ ι) p₁ pr₁ i₁) [IsEffectiveCartierDivisor j₁.ker]
  {i₂ : Z₂ ⟶ B} [IsClosedImmersion i₂] {j₂ : D₂ ⟶ H} [IsClosedImmersion j₂] {p₂ : D₂ ⟶ Z₂}
  [IsProper p₂] [Flat p₂] (sq₂ : IsPullback (j₂ ≫ ι) p₂ pr₂ i₂) [IsEffectiveCartierDivisor j₂.ker]
  {L₁' : quasiCoherentDerivedCategory A} (e₁ : lineSingle 𝓛₁ h₁.isInvertible ⊗ L₁' ≅ 𝟙_ _)
  {L₂' : quasiCoherentDerivedCategory B} (e₂ : lineSingle 𝓛₂ h₂.isInvertible ⊗ L₂' ≅ 𝟙_ _)
  {lam₁ : A.Modules} (hlam₁ : SheafOfModules.IsInvertible A.sheaf.obj A.ringCatSheaf.property lam₁)
  (m₁ : lineSingle (divisorSheaf j₁.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ pr₁)).obj (lineSingle lam₁ hlam₁) ⊗ (Lp (ι ≫ pr₂)).obj L₂')
  {lam₂ : B.Modules} (hlam₂ : SheafOfModules.IsInvertible B.sheaf.obj B.ringCatSheaf.property lam₂)
  (m₂ : lineSingle (divisorSheaf j₂.ker) (isInvertible_divisorSheaf _) ≅
    (Lp (ι ≫ pr₂)).obj (lineSingle lam₂ hlam₂) ⊗ (Lp (ι ≫ pr₁)).obj L₁')
  {U₁ : A.Opens} (hU₁ : (Set.range i₁)ᶜ ⊆ U₁) [IsIso ((ι ≫ pr₁) ∣_ U₁)]
  {U₂ : B.Opens} (hU₂ : (Set.range i₂)ᶜ ⊆ U₂) [IsIso ((ι ≫ pr₂) ∣_ U₂)]

/-- The pullbacks of inverse complexes are inverse. -/
def pullbackInverseIso {Y Y' : Scheme.{u}} (f : Y ⟶ Y') {L L' : quasiCoherentDerivedCategory Y'}
    (e : L ⊗ L' ≅ 𝟙_ _) : (Lp f).obj L ⊗ (Lp f).obj L' ≅ 𝟙_ _ :=
  Functor.Monoidal.μIso (Lp f) _ _ ≪≫ (Lp f).mapIso e ≪≫ (Functor.Monoidal.εIso (Lp f)).symm

/-- The pullback of an invertible sheaf along a composition. -/
def pullbackTwistIso {Y Y' Y'' : Scheme.{u}} (f : Y ⟶ Y') (g : Y' ⟶ Y'') {𝓛 : Y''.Modules}
    (hL : SheafOfModules.IsInvertible Y''.sheaf.obj Y''.ringCatSheaf.property 𝓛) :
    (Lp (f ≫ g)).obj (lineSingle 𝓛 hL) ≅ (Lp f).obj (lineSingle
      ((Scheme.Modules.pullback g).obj 𝓛) (DCAG.RelativeProj.isInvertible_pullback_obj g 𝓛 hL)) :=
  ((quasiCoherentDerivedPullbackCompIso f g).app _).symm ≪≫ (Lp f).mapIso
    (nonempty_lineSingle_pullback g hL (DCAG.RelativeProj.isInvertible_pullback_obj g 𝓛 hL)
      (Iso.refl _)).some

variable [JacobsonSpace H] {ω : Std H} (hω : IsDualizing ω) (hA : IsRegular A) (hB : IsRegular B)

/-- The compositions of a morphism to a fibre product with the two morphisms to the base agree. -/
private lemma comp_comp_eq_of_isPullback {P H A B X : Scheme.{u}} (ι : H ⟶ P)
    {pr₁ : P ⟶ A} {pr₂ : P ⟶ B} {q₁ : A ⟶ X} {q₂ : B ⟶ X} (sq : IsPullback pr₁ pr₂ q₁ q₂) :
    (ι ≫ pr₁) ≫ q₁ = (ι ≫ pr₂) ≫ q₂ := by
  simp only [Category.assoc, sq.w]

include sq h₁ h₂ k sq₁ sq₂ e₁ e₂ m₁ m₂ hU₁ hU₂ hω hA hB in
/-- **The two parts of $D^b_{\mathrm{coh}}(H)$ are equivalent** ([JL22, Theorem 3.1]): the functor
$p_{1*}(j_1^*(-) \otimes \mathcal{O}(0, -2))$ is an equivalence from the objects $j_{2*}p_2^*G$ to
$D^b_{\mathrm{coh}}(Z_1)$. -/
theorem isEquivalenceOn_orlovPart_of_two :
    IsEquivalenceOn (orlovPart p₂ j₂) (boundedCoherent Z₁)
      (Lp j₁ ⋙ tensorRight ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂' ⊗ (Lp (ι ≫ pr₂)).obj L₂')) ⋙
        Rp p₁) := by
  let ε₁ := pullbackInverseIso (ι ≫ pr₁) e₁
  let ε₂ := pullbackInverseIso (ι ≫ pr₂) e₂
  have h₂' := h₂.of_isPullback sq.flip
  have h₁' := h₁.of_isPullback sq
  let l₂ := pullbackTwistIso ι pr₂ h₂.isInvertible
  let l₁ := pullbackTwistIso ι pr₁ h₁.isInvertible
  obtain ⟨n₂⟩ := nonempty_lineSingle_pullback pr₂ h₂.isInvertible h₂'.isInvertible (Iso.refl _)
  obtain ⟨n₁⟩ := nonempty_lineSingle_pullback pr₁ h₁.isInvertible h₁'.isInvertible (Iso.refl _)
  let k₂ := k ≪≫ whiskerLeftIso _ n₂
  let k₁ := k ≪≫ β_ _ _ ≪≫ whiskerLeftIso _ n₁
  have (K : quasiCoherentDerivedCategory X) := h₁.isIso_unit_app K
  have (K : quasiCoherentDerivedCategory X) := h₂.isIso_unit_app K
  have (K : quasiCoherentDerivedCategory A) := isIso_unit_projection h₂' h₁.isInvertible k₂ K
  have (K : quasiCoherentDerivedCategory B) := isIso_unit_projection h₁' h₂.isInvertible k₁ K
  have := isTriangulated_orlovPart sq₁ h₂' ε₂ l₂ hlam₁ m₁
  have := isTriangulated_orlovPart sq₂ h₁' ε₁ l₁ hlam₂ m₂
  exact isEquivalenceOn_of_two_projectiveLineBundles (adjQ q₁) (adjQ q₂) (adjQ (ι ≫ pr₁))
    (adjQ (ι ≫ pr₂)) (pullbackSquareIso (comp_comp_eq_of_isPullback ι sq))
    (pushforwardSquareIso (comp_comp_eq_of_isPullback ι sq)) e₁ e₂ (h₁.isZero_pushforward_inv e₁)
    (h₂.isZero_pushforward_inv e₂) h₁.isZero_of_isZero_pushforward
    h₂.isZero_of_isZero_pushforward (fun K ↦ isZero_push_orlovPart_tensor sq₁ h₂' ε₂ l₂)
    (fun K ↦ isZero_push_orlovPart_tensor sq₂ h₁' ε₁ l₁)
    (essImage_pullback_le_rightOrthogonal sq₁ h₂' ε₂ l₂ hlam₁ m₁)
    (essImage_pullback_le_rightOrthogonal sq₂ h₁' ε₁ l₁ hlam₂ m₂)
    ((orlovPart_le_boundedCoherent (p := p₂) (j := j₂)).trans
      (boundedCoherent_le_pullback_orlovPart sq₁ h₂' ε₂ l₂ h₁.isInvertible k₂ hU₁ hω hlam₁ m₁ hA))
    ((orlovPart_le_boundedCoherent (p := p₁) (j := j₁)).trans
      (boundedCoherent_le_orlovPart_pullback sq₂ h₁' ε₁ l₁ h₂.isInvertible k₁ hU₂ hω hlam₂ m₂ hB))
    _ (isZero_push_restrict_pull_tensor sq₁ h₂' ε₂ l₂)
    (isEquivalenceOn_push_restrict sq₁ h₂' ε₂ l₂ hlam₁ m₁)

variable {W : Scheme.{u}} {a₁ : W ⟶ D₁} {a₂ : W ⟶ D₂}
  (sqW : IsPullback a₁ a₂ j₁ j₂) (hW : TorIndependent j₂ j₁)

omit [AlgebraicGeometry.IsNoetherian B] [AlgebraicGeometry.IsNoetherian P]
  [AlgebraicGeometry.IsNoetherian Z₂] [IsProper pr₂] [Flat pr₂] [IsClosedImmersion ι]
  [IsEffectiveCartierDivisor ι.ker] [Flat p₁] [IsEffectiveCartierDivisor j₁.ker]
  [IsClosedImmersion i₂] [IsProper p₂] [Flat p₂] [IsEffectiveCartierDivisor j₂.ker]
  [JacobsonSpace H] in
include sq₂ sqW hW in
/-- The functor $p_{1*}(j_1^*j_{2*}p_2^*(-) \otimes L^{-2})$ is the pullback to $W$ of
$- \otimes i_2^*L^{-2}$ followed by the direct image, by base change for the Tor-independent
$D_1$ and $D_2$. -/
theorem nonempty_push_pull_tensor_iso [IsProper a₁] [IsProper a₂]
    (L₂' : quasiCoherentDerivedCategory B) :
    Nonempty ((Lp p₂ ⋙ Rp j₂) ⋙ Lp j₁ ⋙
      tensorRight ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂' ⊗ (Lp (ι ≫ pr₂)).obj L₂')) ⋙ Rp p₁ ≅
        tensorRight ((Lp i₂).obj L₂' ⊗ (Lp i₂).obj L₂') ⋙ Lp (a₂ ≫ p₂) ⋙ Rp (a₁ ≫ p₁)) := by
  let T := tensorRight ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂' ⊗ (Lp (ι ≫ pr₂)).obj L₂')) ⋙ Rp p₁
  let N : quasiCoherentDerivedCategory Z₂ := (Lp i₂).obj L₂' ⊗ (Lp i₂).obj L₂'
  have w : (a₂ ≫ p₂) ≫ i₂ = a₁ ≫ j₁ ≫ ι ≫ pr₂ := by
    rw [Category.assoc, ← sq₂.w, Category.assoc, ← sqW.w_assoc]
  let c : (Lp (a₂ ≫ p₂)).obj ((Lp i₂).obj L₂') ≅ (Lp a₁).obj
    ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂')) :=
    (quasiCoherentDerivedPullbackCompIso _ i₂ ≪≫ quasiCoherentDerivedPullbackCongr w ≪≫
      (quasiCoherentDerivedPullbackCompIso a₁ (j₁ ≫ ι ≫ pr₂)).symm ≪≫ Functor.isoWhiskerRight
        (quasiCoherentDerivedPullbackCompIso j₁ (ι ≫ pr₂)).symm (Lp a₁)).app L₂'
  let c' : (Lp (a₂ ≫ p₂)).obj N ≅
      (Lp a₁).obj ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂' ⊗ (Lp (ι ≫ pr₂)).obj L₂')) :=
    (Functor.Monoidal.μIso (Lp (a₂ ≫ p₂)) _ _).symm ≪≫ (c ⊗ᵢ c) ≪≫
      Functor.Monoidal.μIso (Lp a₁) _ _ ≪≫ (Lp a₁).mapIso (Functor.Monoidal.μIso (Lp j₁) _ _)
  exact ⟨(Lp p₂).isoWhiskerLeft
    (Functor.isoWhiskerRight (torIndependentBaseChangeIso sqW.flip hW) T ≪≫
      (Lp a₂).isoWhiskerLeft (Functor.isoWhiskerRight (pushTensorNatIso (adjQ a₁) _) (Rp p₁))) ≪≫
      Functor.isoWhiskerRight (quasiCoherentDerivedPullbackCompIso a₂ p₂)
        (tensorRight _ ⋙ Rp a₁ ⋙ Rp p₁) ≪≫
      (Lp (a₂ ≫ p₂)).isoWhiskerLeft (Functor.isoWhiskerRight ((tensoringRight _).mapIso c'.symm)
        (Rp a₁ ⋙ Rp p₁) ≪≫ (tensorRight _).isoWhiskerLeft (pushforwardCompIso a₁ p₁)) ≪≫
      Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight (Lp (a₂ ≫ p₂)) N)
        (Rp (a₁ ≫ p₁))⟩

include sq h₁ h₂ k sq₁ sq₂ e₁ e₂ m₁ m₂ hU₁ hU₂ hω hA hB sqW hW in
/-- **The equivalence of the two centres** ([JL22, Theorem 3.1]).  Let $D_1$ and $D_2$ be
Tor-independent over $H$, with intersection $W$.  The pullback from $Z_2$ to $W$ followed by the
direct image to $Z_1$ is an equivalence from $D^b_{\mathrm{coh}}(Z_2)$ to
$D^b_{\mathrm{coh}}(Z_1)$. -/
theorem isEquivalenceOn_pull_push_of_two [IsProper a₁] [IsProper a₂] :
    IsEquivalenceOn (boundedCoherent Z₂) (boundedCoherent Z₁)
      (Lp (a₂ ≫ p₂) ⋙ Rp (a₁ ≫ p₁)) := by
  let ε₁ := pullbackInverseIso (ι ≫ pr₁) e₁
  let T := tensorRight ((Lp j₁).obj ((Lp (ι ≫ pr₂)).obj L₂' ⊗ (Lp (ι ≫ pr₂)).obj L₂')) ⋙ Rp p₁
  have h₁' := h₁.of_isPullback sq
  have hu := isIso_unit_orlovFunctor sq₂ h₁' ε₁ (pullbackTwistIso ι pr₁ h₁.isInvertible) hlam₂ m₂
  have hT := (isEquivalenceOn_comp_iff_essImage (F := Lp p₂ ⋙ Rp j₂)
    fun X Y hY ↦
      have := hu Y hY
      bijective_map_of_isIso_unit ((adjQ p₂).comp (adjS j₂)) X Y).2
      (isEquivalenceOn_orlovPart_of_two sq h₁ h₂ k sq₁ sq₂ e₁ e₂ hlam₁ m₁ hlam₂ m₂ hU₁ hU₂ hω hA hB)
  let N : quasiCoherentDerivedCategory Z₂ := (Lp i₂).obj L₂' ⊗ (Lp i₂).obj L₂'
  let N' : quasiCoherentDerivedCategory Z₂ := (Lp i₂).obj (lineSingle 𝓛₂ h₂.isInvertible) ⊗
    (Lp i₂).obj (lineSingle 𝓛₂ h₂.isInvertible)
  have eN : N' ⊗ N ≅ 𝟙_ _ := tensorInverseIso (pullbackInverseIso i₂ e₂) (pullbackInverseIso i₂ e₂)
  obtain ⟨β⟩ := nonempty_push_pull_tensor_iso (p₁ := p₁) (pr₂ := pr₂) sq₂ sqW hW L₂'
  have hN (G : quasiCoherentDerivedCategory Z₂) (hG : boundedCoherent Z₂ G) :
      boundedCoherent Z₂ (G ⊗ N') :=
    (boundedCoherent Z₂).prop_of_iso (α_ _ _ _) (boundedCoherent_tensor_pull_lineSingle i₂ _
      (boundedCoherent_tensor_pull_lineSingle i₂ _ hG))
  have hN' (G : quasiCoherentDerivedCategory Z₂) (hG : boundedCoherent Z₂ G) :
      boundedCoherent Z₂ (G ⊗ N) := by
    obtain ⟨d⟩ := nonempty_dual_lineSingle_tensor 𝓛₂ h₂.isInvertible
    obtain ⟨n⟩ := nonempty_iso_of_tensor_iso e₂ (β_ _ _ ≪≫ d)
    let n' := whiskerLeftIso G ((Lp i₂).mapIso n.symm ⊗ᵢ (Lp i₂).mapIso n.symm)
    exact (boundedCoherent Z₂).prop_of_iso (α_ _ _ _ ≪≫ n')
      (boundedCoherent_tensor_pull_lineSingle i₂ _ (boundedCoherent_tensor_pull_lineSingle i₂ _ hG))
  have hβ : IsEquivalenceOn (boundedCoherent Z₂) (boundedCoherent Z₁)
      (tensorRight N ⋙ Lp (a₂ ≫ p₂) ⋙ Rp (a₁ ≫ p₁)) := isEquivalenceOn_of_natIso β hT
  have hβ' := isEquivalenceOn_comp (isEquivalenceOn_tensorRight eN _ hN hN') hβ
  exact isEquivalenceOn_of_natIso (Functor.isoWhiskerRight ((tensorRightTensor N' N).symm ≪≫
    (tensoringRight _).mapIso eN ≪≫ rightUnitorNatIso _) (Lp (a₂ ≫ p₂) ⋙ Rp (a₁ ≫ p₁))) hβ'

end DCAG.Duality
