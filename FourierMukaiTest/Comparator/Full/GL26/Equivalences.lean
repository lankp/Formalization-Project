/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.BoundedCoherent.Coherent
import FourierMukai.BaseChange.Properness.CoherentTestObjects
import FourierMukai.Equivalence.AdjointBaseChange
import FourierMukai.Equivalence.DescentAscent
import FourierMukai.Equivalence.DescentClosedFibres
import FourierMukai.Equivalence.DescentFaithfullyFlat
import FourierMukai.Equivalence.Induced
import FourierMukai.Invariance.RelativelyPerfectFree

/-!
# Full faithfulness and equivalences: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on full faithfulness and equivalences (Section 10),
proved from the library's tagged theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.Duality FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Remark 10.8**, by
`FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`. -/
theorem remark_10_8 {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) (p : Pts X)
    (hp : IsClosedPt p) : ∃ t : Representative X, t.Represents p ∧ IsFiniteTypeHom t.hom :=
  BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt B S hS hZ hX p hp

section Descent

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 10.9**, by `FourierMukai.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf`. -/
theorem lem_equivalences_induced (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] ∧
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] :=
  have h := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf hZ f₁ f₂ hS'
    (BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂) hf₁ hf₂ K hK h₁ h₂
  ⟨h false, h true⟩

/-- **Lemma 10.9**, the last sentence, by
`FourierMukai.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`. -/
theorem lem_equivalences_induced_generator (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) (hK : DbCoh _ K.obj)
    (_h₁ : IsRelPerfOverFst f₁ f₂ K.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (adj : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      hp₂.qc hp₂.qs K ⊣ R)
    (G₁ : (Dqc Y₁).FullSubcategory) (hG₁ : IsCompactGeneratorQc G₁)
    (G₂ : (Dqc Y₂).FullSubcategory) (hG₂ : IsCompactGeneratorQc G₂) :
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Full ∧
        (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Faithful ↔
      IsIso (adj.unit.app G₁)) ∧
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).IsEquivalence ↔
      IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)) :=
  Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_generator hZ f₁ f₂
    (BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂) hf₁ K hK.2 h₂ hp₂ adj
    (Equivalence.isCompactAb_and_isZeroDetecting hG₁).1
    (Equivalence.isCompactAb_and_isZeroDetecting hG₁).2
    (Equivalence.isCompactAb_and_isZeroDetecting hG₂).1
    (Equivalence.isCompactAb_and_isZeroDetecting hG₂).2

/-- **Remark 10.10**, by `FourierMukai.Invariance.isEquivalenceOn_transformOver_tfae`. -/
theorem remark_10_10 (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hP := BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have h := (BaseChange.dbCoh_iff_of_isNoetherian hZ hP K).1 hK
  have h' := Invariance.isEquivalenceOn_transformOver_tfae hZ f₁ f₂ hY₁ hY₂ hf₁ hf₂
    (K := K) ⟨h.1.2, fun i ↦ ⟨(h.2 i).1, (h.2 i).2⟩⟩
  tfae_have 1 ↔ 2 := h'.out 1 3
  tfae_have 1 ↔ 3 := h'.out 1 4
  tfae_finish

/-- **Proposition 10.11**, by
`FourierMukai.Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat`. -/
theorem prop_descent1 (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace hZ T)
    (ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) :=
  have h := Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat hZ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
    hfl₂ ht htfl hts K hK hK' h₁ h₂
  ⟨h false, h true⟩

/-- **Proposition 10.11**, by `FourierMukai.Equivalence.descent_dbCoh_closedFibres`. -/
theorem prop_descent2_closed (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) :=
  have h := Equivalence.descent_dbCoh_closedFibres hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK' h₁ h₂
  ⟨h false, h true⟩

/-- **Proposition 10.12**, by `FourierMukai.Equivalence.ascent_dbCoh_quasiAffine`. -/
theorem prop_ascending (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace hZ T)
    (ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t
          K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t
          K)) :=
  have h := Equivalence.ascent_dbCoh_quasiAffine hZ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht K hK hK'
    h₁ h₂
  ⟨h false, h true⟩

/-- **Theorem 10.13**, by `FourierMukai.Equivalence.tfae_descentAscent`. -/
theorem thm_descent_ascent (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          FourierMukai.AlgebraicSpace.IsQuasiAffineHom t → FullyFaithfulOn (DbCoh _) (DbCoh _)
            (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FullyFaithfulOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] ∧
    List.TFAE
      [IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          FourierMukai.AlgebraicSpace.IsQuasiAffineHom t → IsEquivalenceOn (DbCoh _) (DbCoh _)
            (FourierMukai.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] :=
  have h := Equivalence.tfae_descentAscent hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK' h₁ h₂
  ⟨h false, h true⟩

end Descent

end GL26
