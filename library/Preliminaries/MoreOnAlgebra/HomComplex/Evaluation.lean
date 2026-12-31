/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/Evaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHomComparison
import Mathlib.Tactic.LinearCombination

/-!
# The evaluation map `Hom^•(J, I) ⊗ K ⟶ Hom^•(Hom^•(K, J), I)`

`R` is a commutative ring, and `K`, `J`, `I` are cochain complexes of `R`-modules.

## Main definitions

* `DCAG.HomComplex.chainEvaluation`: the map `φ ⊗ k ↦ (ψ ↦ ± φ(ψ(k)))`.

## Main results

* `DCAG.HomComplex.chainEvaluation_isIso_of_bounded`: it is an isomorphism if `K` is a bounded
  complex of finite projective modules.
* `DCAG.HomComplex.chainEvaluation_isIso_of_boundedAbove_boundedBelow`: so it is if `K` is a bounded
  above complex of finite projective modules, `J` is bounded below, and `I` is bounded above.

## References

* [Stacks: Tag 0A60](https://stacks.math.columbia.edu/tag/0A60)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex HomologicalComplex
  TensorProduct Limits DCAG.HomComplex.MonoidalClosed DCAG.HomComplex.TensorHomMap
  DCAG.HomComplex.Currying DCAG.HomComplex.TensorHomComparison

universe u

namespace DCAG.HomComplex

variable {R : Type u} [CommRing R]

/-- **Stacks 0A60**.  The map `Hom^•(J, I) ⊗ K ⟶ Hom^•(Hom^•(K, J), I)`, the transpose of evaluation
at `K` followed by evaluation at `J`.  The braiding gives the sign. -/
@[stacks 0A60]
noncomputable def chainEvaluation (K J I : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomComplexR R J I ⊗ K ⟶ HomComplexR R (HomComplexR R K J) I :=
  letI := Koszul.koszulSymmetric R
  (tensorHomEquiv _ _ I).symm ((α_ _ K _).hom ≫
    _ ◁ ((β_ K (HomComplexR R K J)).hom ≫ evaluation K J) ≫ evaluation J I)

private lemma braiding_evaluation_apply (K J : CochainComplex (ModuleCat.{u} R) ℤ) {s q a : ℤ}
    (ha : s + q = a) (k : K.X s) (ψ : Cochain K J q) :
    letI := Koszul.koszulSymmetric R
    ((β_ K (HomComplexR R K J)).hom ≫ evaluation K J).f a
      (ιTensorObj K (HomComplexR R K J) s q a ha (k ⊗ₜ[R] ψ)) =
      (s * q).negOnePow • ψ.v s a ha k := by
  have h := congr((evaluation K J).f a
    ($(Koszul.koszulSymmetric_braiding_ιTensorObj R K (HomComplexR R K J) s q a ha)
      (k ⊗ₜ[R] ψ)))
  refine h.trans ((map_zsmul_unit _ _ _).trans ?_)
  exact congr((s * q).negOnePow • $(evaluation_apply (by lia) ψ k))

/-- **Stacks 0A60**.  `φ ⊗ k` goes to `ψ ↦ ± φ(ψ(k))`, with the sign `(-1)^(s + (-a) s)`. -/
@[stacks 0A60]
theorem chainEvaluation_tmul (K J I : CochainComplex (ModuleCat.{u} R) ℤ) (t s n q p a : ℤ)
    (hn : t + s = n) (hq : q + n = p) (ha : s + q = a) (hp : a + t = p) (φ : Cochain J I t)
    (k : K.X s) (ψ : Cochain K J q) :
    ((((chainEvaluation K J I).f n).hom
      ((ιTensorObj (HomComplexR R J I) K t s n hn).hom (φ ⊗ₜ[R] k))).v q p hq).hom ψ =
      (s + (-a) * s).negOnePow • (φ.v a p hp).hom ((ψ.v s a ha).hom k) := by
  let := Koszul.koszulSymmetric R
  have hs : (s + (-a) * s).negOnePow = (s * q).negOnePow := (Int.negOnePow_eq_iff _ _).2 <| by
    obtain ⟨r, hr⟩ := Int.even_mul_pred_self s
    exact ⟨-r - s * q, by subst ha; linear_combination -hr⟩
  refine (tensorHomEquiv_apply (chainEvaluation K J I) n q p (by lia) _ ψ).symm.trans ?_
  rw [chainEvaluation, Equiv.apply_symm_apply, hs]
  have := congr($(LeftDual.ι_associator_hom (HomComplexR R J I) K (HomComplexR R K J) t s q n a p
    hn ha (by lia)) ((φ ⊗ₜ[R] k) ⊗ₜ[R] ψ))
  refine congr((_ ◁ ((β_ K (HomComplexR R K J)).hom ≫ evaluation K J) ≫
    evaluation J I).f p $this).trans ?_
  refine congr((evaluation J I).f p $(tensorHom_apply (𝟙 _) _ t a p (by lia) φ
    (ιTensorObj K (HomComplexR R K J) s q a ha (k ⊗ₜ[R] ψ)))).trans ?_
  refine (evaluation_apply (by lia) φ _).trans ?_
  refine congr(φ.v a p hp $(braiding_evaluation_apply K J ha k ψ)).trans ?_
  exact map_zsmul_unit (φ.v a p hp).hom _ _

/-- The evaluation map is natural in `K`. -/
theorem chainEvaluation_naturality {K K' : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ K')
    (J I : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomComplexR R J I ◁ f ≫ chainEvaluation K' J I =
      chainEvaluation K J I ≫ precomp R _ _ I (precomp R K K' J f) := by
  let := Koszul.koszulSymmetric R
  apply (tensorHomEquiv _ _ I).injective
  rw [tensorHomEquiv_naturality_left, tensorHomEquiv_naturality_middle, chainEvaluation,
    chainEvaluation, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    associator_naturality_middle_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← whiskerRight_precomp_evaluation f J,
    BraidedCategory.braiding_naturality_right_assoc]

private lemma chainEvaluation_eq (K J I : CochainComplex (ModuleCat.{u} R) ℤ) :
    letI := Koszul.koszulSymmetric R
    chainEvaluation K J I = (LeftDual.tensorHomAdjunction (HomComplexR R K J)).homEquiv _ I
      ((α_ _ K _).hom ≫ _ ◁ ((β_ K (HomComplexR R K J)).hom ≫
        (LeftDual.tensorHomAdjunction K).counit.app J) ≫
          (LeftDual.tensorHomAdjunction J).counit.app I) := by
  rw [homEquiv_tensorHomAdjunction, tensorHomAdjunction_counit_app,
    tensorHomAdjunction_counit_app]
  rfl

/-- The evaluation map is an isomorphism if `K` is a bounded complex of finite projective
modules. -/
theorem chainEvaluation_isIso_of_bounded (K J I : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] : IsIso (chainEvaluation K J I) := by
  let := Koszul.koszulSymmetric R
  obtain ⟨N, ⟨p⟩⟩ := exists_exactPairing K a b
  rw [chainEvaluation_eq]
  exact isIso_ihomEvaluation (N := N) (LeftDual.tensorHomAdjunction J)
    (LeftDual.tensorHomAdjunction K) (LeftDual.tensorHomAdjunction (HomComplexR R K J)) I

private theorem chainEvaluation_isIso_of_boundedAbove_boundedBelow_aux {R : Type u} [CommRing R]
    {K J I : CochainComplex (ModuleCat.{u} R) ℤ} [∀ (i : ℤ), Module.Finite R ↑(K.X i)]
    [∀ (i : ℤ), Module.Projective R ↑(K.X i)] (a b d : ℤ) [K.IsStrictlyLE b] [J.IsStrictlyGE a]
    [I.IsStrictlyLE d] {n : ℤ} :
    IsIso ((chainEvaluation K J I).f n) := by
  obtain ⟨K', i, _, _, _, _, hi⟩ := exists_boundedBelow_truncation K (a + n - d) b
  have := chainEvaluation_isIso_of_bounded K' J I (a + n - d) b
  have hI (q : ℤ) (hq : d < q) : IsZero (I.X q) := I.isZero_of_isStrictlyLE d q hq
  have h₁ : IsIso ((precomp R _ _ I (precomp R K' K J i)).f n) :=
    isIso_precomp_f _ n fun p q hpq ↦ by
      by_cases hq : d < q
      · exact .inr (hI q hq)
      · exact .inl (isIso_precomp_f i p fun r s hrs ↦ by
          by_cases hs : s < a
          · exact .inr (J.isZero_of_isStrictlyGE a s hs)
          · exact .inl (hi r (by lia)))
  have h₂ : IsIso ((HomComplexR R J I ◁ i).f n) := by
    rw [← id_tensorHom]
    refine isIso_tensorHom_f _ _ n fun p q hpq ↦ ?_
    by_cases hp : p ≤ d - a
    · have := hi q (by lia)
      rw [HomologicalComplex.id_f]
      infer_instance
    · have h0 : IsZero ((HomComplexR R J I).X p) := by
        refine @ModuleCat.isZero_of_subsingleton _ _ _
          ⟨fun z w ↦ Cochain.ext _ _ fun r s hrs ↦ ?_⟩
        by_cases hr : r < a
        · exact (J.isZero_of_isStrictlyGE a r hr).eq_of_src _ _
        · exact (hI s (by lia)).eq_of_tgt _ _
      exact ⟨0, ((tensorRight _).map_isZero h0).eq_of_src _ _,
        ((tensorRight _).map_isZero h0).eq_of_src _ _⟩
  have h := congr(($(chainEvaluation_naturality i J I)).f n)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  exact IsIso.of_isIso_fac_left h

/-- The evaluation map is an isomorphism if `K` is a bounded above complex of finite projective
modules, `J` is bounded below, and `I` is bounded above. -/
theorem chainEvaluation_isIso_of_boundedAbove_boundedBelow
    (K J I : CochainComplex (ModuleCat.{u} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] (a b d : ℤ) [K.IsStrictlyLE b] [J.IsStrictlyGE a]
    [I.IsStrictlyLE d] : IsIso (chainEvaluation K J I) := by
  -- in degree `n` only the degrees of `K` from `a + n - d` on count
  have (n : ℤ) : IsIso ((chainEvaluation K J I).f n) :=
    chainEvaluation_isIso_of_boundedAbove_boundedBelow_aux a b d
  exact HomologicalComplex.Hom.isIso_of_components _

end DCAG.HomComplex
