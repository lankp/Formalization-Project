/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleGerm
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.BaseChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Defs

/-!
# The singular Fourier–Mukai loci

Let `E` be a kernel on `Y₁ ×_{S'} Y₂` relatively perfect over each `Y_i`.  The loci `fm_sg(E)` and
`FM_sg(E)` in `|S'|` consist of the points `p` that have an étale germ `(U, u)` such that the base
change of `E` to `Spec 𝒪_{U,u}` induces a fully faithful functor, respectively an equivalence, on
singularity categories.

## Main definitions

* `DCAG.SingularityCategory.germTransformSg`, `…symmGermTransformSg`: the functor
  `Φ_{E_t}^sg` for the morphism `t : Spec 𝒪_{U,u} ⟶ S'` of an étale germ, and the functor in the
  other direction.

## Main results

* `DCAG.SingularityCategory.mem_fullyFaithfulLocus_iff`, `…mem_equivalenceLocus_iff`: the points of
  `fm_sg(E)` and of `FM_sg(E)` are those at which `Φ_{E_t}^sg` is fully faithful, respectively an
  equivalence, for some étale germ.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 5.2, Remark 5.3.
* [GL26, Corollary 6.18, Lemma 2.19, Proposition 9.3].

## Tags

Fourier–Mukai locus, singularity category, étale germ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)

include hS' hf₁ hfl₁ hf₂ hfl₂ in
/-- **Remark 5.3**, relative perfectness: let `(U, u)` be an étale germ of `(S', p)` with morphism
`t : Spec 𝒪_{U,u} ⟶ S'`.  If `K` is relatively perfect over each `Y_i`, then the base change `K_t`
is relatively perfect over each `Y_i ×_{S'} Spec 𝒪_{U,u}` ([GL26, Corollary 6.18]).  The statement
assumes that `S'` is Noetherian, not that it is quasi-excellent, and `K` is any object of `D(𝒪)`
that is relatively perfect over each `Y_i`.

Source statement: "By \cite[Corollary 6.18]{GuisadoVillalgordo/Lank:2026}, $E_{s\circ t}$ is
relatively perfect over each $Y_i \times_S \operatorname{Spec}(\mathcal{O}_{U,u})$ where $t\colon
\operatorname{Spec}(\mathcal{O}_{U,u}) \to U$ is the canonical morphism. A similar statement holds
for $E_R$ by loc.\ cit." -/
@[paper Lan26g "5.3" "(relatively perfect)"]
theorem isRelPerfOver_baseChangeKernel_localHom {p : Pts S'} (s : EtaleGerm S' p)
    {K : D B S hS (pullback f₁ f₂)} (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    IsRelPerfOverFst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
        (IntegralTransform.baseChangeKernel f₁ f₂ s.localHom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
        (IntegralTransform.baseChangeKernel f₁ f₂ s.localHom K) :=
  have hT := s.isNoetherianSpace_localSpace hS'
  have ht := s.isQuasiAffineHom_localHom hS'.2.1
  ⟨isRelPerfOverFst_baseChangeKernel f₁ f₂ _ hS' hT hf₁ hf₂ hfl₂ ht h₁,
    isRelPerfOverSnd_baseChangeKernel f₁ f₂ _ hS' hT hf₁ hfl₁ hf₂ ht h₂⟩

include hfl₁ in
/-- **Remark 5.3**, the kernel of the right adjoint: let `(U, u)` be an étale germ of `(S', p)` with
morphism `t : Spec 𝒪_{U,u} ⟶ S'`, and let `E` be pseudo-coherent and relatively perfect over `Y₂`.
Then the integral transforms with kernels `(E_R)_t` and `(E_t)_R` are isomorphic ([GL26, Proposition
9.3]).  The statement assumes that `S'` is Noetherian, not that it is quasi-excellent, and it does
not assume that `f₂` is flat or that `E` is relatively perfect over `Y₁`.

Source statement: "Moreover, \cite[Proposition 9.3]{GuisadoVillalgordo/Lank:2026} says that
$\Phi_{(E_R)_{s \circ t}} \cong \Phi_{(E_{s\circ t})_R}$." -/
@[paper Lan26g "5.3" "(right adjoint)"]
theorem nonempty_spanTransform_baseChangeKernel_rightAdjointKernel_iso {p : Pts S'}
    (s : EtaleGerm S' p) (E : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hE : AlgebraicSpace.IsPseudoCoherent _ E.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    {QT : D B S hS (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)) ⥤
      (Dqc (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))).FullSubcategory}
    (adjZT : (Dqc (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))).ι ⊣ QT) :
    Nonempty (spanTransform (pullback.snd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
        (pullback.fst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
        (IntegralTransform.baseChangeKernel f₁ f₂ s.localHom
          (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj) ≅
      spanTransform (pullback.snd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
        (pullback.fst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
        (properRightAdjointKernel (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
          (s.isNoetherianSpace_localSpace hS') (isProperHom_snd hf₁) (isProperHom_snd hf₂) adjZT
          ((pullQc (cubeMap f₁ f₂ s.localHom)).obj E)).obj) := by
  obtain ⟨⟨e⟩, -⟩ :=
    DCAG.BaseChange.rightAdjointKernel_baseChange f₁ f₂ s.localHom
      hS' (s.isNoetherianSpace_localSpace hS') (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ E
      hE h₂ _ adjZ _ adjZT
  exact ⟨spanTransformMapIso _ _ ((Dqc _).ι.mapIso e)⟩

variable {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

/-- The functor `Φ_{K_t}^sg` on singularity categories for the morphism `t : Spec 𝒪_{U,u} ⟶ S'` of
an étale germ `(U, u)` of `(S', p)` and a kernel `K` relatively perfect over each `Y_i`. -/
def germTransformSg {p : Pts S'} (s : EtaleGerm S' p) :
    Dsg (pullback f₁ s.localHom) ⥤ Dsg (pullback f₂ s.localHom) :=
  fibreTransformSg f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
    (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂

/-- The functor of a germ is `fibreTransformSg` along `Spec 𝒪_{U,u} ⟶ S'`. -/
theorem germTransformSg_eq {p : Pts S'} (s : EtaleGerm S' p) :
    germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ s =
      fibreTransformSg f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
        (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ :=
  rfl

/-- The functor `D_sg(Y₂ ×_{S'} Spec 𝒪_{U,u}) ⥤ D_sg(Y₁ ×_{S'} Spec 𝒪_{U,u})` in the other
direction, induced by the integral transform with kernel `K_t`, for the morphism `t : Spec 𝒪_{U,u} ⟶
S'` of an étale germ `(U, u)` of `(S', p)`. -/
def symmGermTransformSg {p : Pts S'} (s : EtaleGerm S' p) :
    Dsg (pullback f₂ s.localHom) ⥤ Dsg (pullback f₁ s.localHom) :=
  symmFibreTransformSg f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
    (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂

/-- `symmGermTransformSg` is `symmFibreTransformSg` for the morphism `Spec 𝒪_{U,u} ⟶ S'`. -/
theorem symmGermTransformSg_eq {p : Pts S'} (s : EtaleGerm S' p) :
    symmGermTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ s =
      symmFibreTransformSg f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
        (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ :=
  rfl

/-- Let `f_i : Y_i ⟶ S'` be proper and flat, `S'` Noetherian, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
relatively perfect over each `Y_i`.  A point `p` lies in `fm_sg(K)` if and only if `Φ_{K_t}^sg` is
fully faithful for the morphism `t : Spec 𝒪_{U,u} ⟶ S'` of some étale germ `(U, u)` of `(S', p)`. -/
theorem mem_fullyFaithfulLocus_iff {p : Pts S'} :
    p ∈ fullyFaithfulLocus f₁ f₂ K ↔
      ∃ s : EtaleGerm S' p, (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ s).Faithful :=
  mem_fullyFaithfulLocus_iff_exists.trans <| exists_congr fun s ↦
    isFullyFaithfulOnDsg_fibreTransform_iff f₁ f₂ s.localHom hS'
      (s.isNoetherianSpace_localSpace hS') (s.isQuasiAffineHom_localHom hS'.2.1)
      hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂

/-- Let `f_i : Y_i ⟶ S'` be proper and flat, `S'` Noetherian, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
relatively perfect over each `Y_i`.  A point `p` lies in `FM_sg(K)` if and only if `Φ_{K_t}^sg` is
an equivalence for the morphism `t : Spec 𝒪_{U,u} ⟶ S'` of some étale germ `(U, u)` of `(S', p)`. -/
theorem mem_equivalenceLocus_iff {p : Pts S'} :
    p ∈ equivalenceLocus f₁ f₂ K ↔
      ∃ s : EtaleGerm S' p,
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ s).IsEquivalence :=
  mem_equivalenceLocus_iff_exists.trans <| exists_congr fun s ↦
    isEquivalenceOnDsg_fibreTransform_iff f₁ f₂ s.localHom hS' (s.isNoetherianSpace_localSpace hS')
    (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂

/-- An equivalence is fully faithful: `FM_sg(K) ⊆ fm_sg(K)`. -/
theorem equivalenceLocus_subset_fullyFaithfulLocus :
    equivalenceLocus f₁ f₂ K ⊆ fullyFaithfulLocus f₁ f₂ K :=
  fun _ hp ↦
    let ⟨s, h⟩ := mem_equivalenceLocus_iff_exists.1 hp
    mem_fullyFaithfulLocus_iff_exists.2 ⟨s, h.isFullyFaithfulOnDsg⟩

end DCAG.SingularityCategory
