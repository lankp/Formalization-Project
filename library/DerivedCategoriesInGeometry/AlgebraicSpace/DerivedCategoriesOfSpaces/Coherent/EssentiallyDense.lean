/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IntegralSchemeCoverGraphSplitting
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.EssentiallyDense
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.SeparatedElementarySquarePushout
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic

/-!
# Bounded coherent complexes along a separated étale morphism

Let `s : U ⟶ X` be a separated étale morphism of Noetherian algebraic spaces.  Every bounded
coherent complex on `U` is a direct summand of `Ls^*E` for a bounded coherent complex `E` on `X`.
By Zariski's main theorem `s` is an open immersion `p : U ⟶ T` followed by a finite morphism
`t : T ⟶ X`.  A bounded coherent complex on `U` is the restriction of one on `T`, and the graph of
`p` is an open and closed subspace of `U ×_X T`.

## Main results

* `DCAG.AlgebraicSpace.nonempty_retract_pull_pull_push`: `Lp^*E` is a direct summand of
  `Ls^*Rt_*E`.
* `DCAG.AlgebraicSpace.exists_dbCoh_nonempty_retract_pull`: the statement above.

## References

* [Lan26c, Proposition 1.4]
* [Stacks Project, Tag 082K](https://stacks.math.columbia.edu/tag/082K)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

open DCAG.RelativelyQuasiPerfect
open DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U T X : AlgebraicSpaces B S hS}

/-- **The structure sheaf of the graph splits off**: let `p : U ⟶ T` be an open immersion and
`t : T ⟶ X` a separated morphism such that `p ≫ t` is étale.  The graph `γ : U ⟶ U ×_X T` of `p` is
an open and closed immersion, so `Rγ_*Lγ^*𝒪` is a direct summand of `𝒪`. -/
theorem nonempty_retract_push_graph (p : U ⟶ T) (t : T ⟶ X) (hp : IsOpenImmersion B S hS p.hom)
    (ht : IsSeparated B S hS t.hom) (hs : IsEtale B S hS (p ≫ t).hom)
    (γ : U ⟶ AlgebraicSpaces.fiberProduct B S hS (p ≫ t) t)
    (hγ : γ.hom = graph B S hS p.hom t.hom) :
    IsQuasiCompact B S hS γ.hom ∧ IsQuasiSeparated B S hS γ.hom ∧
      Nonempty (Retract ((push γ).obj ((pull γ).obj (structureDerived _))) (structureDerived _)) :=
        by
  have hp' := isEtale_of_isOpenImmersion B S hS hp
  have hgo := isOpenImmersion_graph B S hS U.2 T.2 X.2 p.hom t.hom hp' hs
  have hgc := isClosedImmersion_graph_of_isSeparated B S hS p.hom t.hom ht
  obtain ⟨C, hCo, hCc, -, -, -, -, hC⟩ :=
    exists_graphComplement_decomposition B S hS U.2 T.2 X.2 p.hom t.hom hp' hs ht
  rw [← hγ] at hgo hgc hC
  have hγm : Mono γ :=
    (ObjectProperty.ι _).mono_of_mono_map (mono_of_isOpenImmersion B S hS γ.hom hgo)
  have hCm := mono_of_isOpenImmersion B S hS C.ι hCo.2
  let c : (⟨C.toFunctor, hCo.1⟩ : AlgebraicSpaces B S hS) ⟶
    AlgebraicSpaces.fiberProduct B S hS (p ≫ t) t := ObjectProperty.homMk C.ι
  have : Mono c := (ObjectProperty.ι _).mono_of_mono_map hCm
  have hqc := isQuasiCompact_of_isClosedImmersion' B S hS hgc
  have hqs := WeakApproximability.isQuasiSeparated_of_isOpenImmersion γ hgo
  obtain ⟨τ, hτ⟩ := Mates.exists_section_unit_of_clopen_pair γ c
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hgo)) hqc hqs
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hCo.2))
    (isQuasiCompact_of_isClosedImmersion' B S hS hCc.2) (isQuasiSeparated_of_mono B S hS _ hCm)
    (fun x ↦ (em (x ∈ Set.range (pointsMap B S hS U.1 γ.hom))).imp_right fun hx ↦ hC.ge hx)
    (fun x y h ↦ hC.le ⟨y, rfl⟩ ⟨x, h⟩) (structureDerived _) (Perfectness.dbqc_structureDerived _).2
  exact ⟨hqc, hqs, ⟨⟨τ, _, hτ⟩⟩⟩

/-- The projection formula for the structure sheaf:
$K \otimes^{\mathbf{L}} \mathbf{R}\gamma_*\mathcal{O}_U \cong
\mathbf{R}\gamma_*\mathbf{L}\gamma^*K$. -/
private lemma nonempty_tensor_push_pull_structure_iso {U W : AlgebraicSpaces B S hS} (γ : U ⟶ W)
    (hqc : IsQuasiCompact B S hS γ.hom) (hqs : IsQuasiSeparated B S hS γ.hom) {K : D B S hS W}
    (hK : Dqc W K) : Nonempty (tensorObj K ((push γ).obj ((pull γ).obj (structureDerived W))) ≅
      (push γ).obj ((pull γ).obj K)) := by
  let O := (pull γ).obj (structureDerived W)
  have hO : Dqc U O := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS γ _
    (Perfectness.dbqc_structureDerived W).2
  have := isIso_smallEtaleProjectionFormulaMap B S hS γ hqc hqs O hO K hK
  exact ⟨((tensorBraiding W).app K).app _ ≪≫ asIso (smallEtaleProjectionFormulaMap B S hS γ O K) ≪≫
      (push γ).mapIso (((tensor U).mapIso (smallEtaleDerivedPullbackUnitIso B S hS γ)).app _ ≪≫
        leftUnitIso _)⟩

/-- Let `p : U ⟶ T` be an open immersion and `t : T ⟶ X` a separated, quasi-compact morphism such
that `p ≫ t` is étale.  For `E` in $D_{qc}(T)$, `Lp^*E` is a direct summand of `L(p ≫ t)^*Rt_*E`: by
flat base change the latter is the direct image to `U` of the pullback of `E` to `U ×_X T`, of which
the graph of `p` is an open and closed subspace. -/
theorem nonempty_retract_pull_pull_push (p : U ⟶ T) (t : T ⟶ X)
    (hp : IsOpenImmersion B S hS p.hom) (ht : IsSeparated B S hS t.hom)
    (htqc : IsQuasiCompact B S hS t.hom) (hs : IsEtale B S hS (p ≫ t).hom) {E : D B S hS T}
    (hE : Dqc T E) :
    Nonempty (Retract ((pull p).obj E) ((pull (p ≫ t)).obj ((push t).obj E))) := by
  let W := AlgebraicSpaces.fiberProduct B S hS (p ≫ t) t
  let p₁ : W ⟶ U := ObjectProperty.homMk (pullback.fst (p ≫ t).hom t.hom)
  let q : W ⟶ T := ObjectProperty.homMk (pullback.snd (p ≫ t).hom t.hom)
  have sq : IsPullback q p₁ t (p ≫ t) :=
    (AlgebraicSpaces.isPullback_fiberProduct B S hS (p ≫ t) t).flip
  let γ : U ⟶ W := ObjectProperty.homMk (graph B S hS p.hom t.hom)
  have h₁ : γ ≫ p₁ = 𝟙 U := ObjectProperty.hom_ext _ (graph_comp_fst B S hS p.hom t.hom)
  have h₂ : γ ≫ q = p := ObjectProperty.hom_ext _ (graph_comp_snd B S hS p.hom t.hom)
  obtain ⟨hqc, hqs, ⟨r⟩⟩ := nonempty_retract_push_graph p t hp ht hs γ rfl
  let K := (pull q).obj E
  have hK : Dqc W K := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS q E hE
  -- flat base change
  have hθ := Mates.isIso_theta_app_of_isFlat sq htqc
    (isQuasiSeparated_of_isSeparated B S hS ht) (isFlat_of_isEtale B S hS hs) E hE
  let e₁ : (push p₁).obj K ≅ (pull (p ≫ t)).obj ((push t).obj E) := (@asIso _ _ _ _ _ hθ).symm
  -- the splitting of the structure sheaf, tensored with `K`
  let r₁ := (r.map ((tensor W).obj K)).map (push p₁)
  let e₂ : tensorObj K (structureDerived W) ≅ K :=
    (smallEtaleDerivedTensorProduct B S hS W).unitIso K
  -- the projection formula for the graph
  obtain ⟨e₃⟩ := nonempty_tensor_push_pull_structure_iso γ hqc hqs hK
  let e₄ : (push p₁).obj ((push γ).obj ((pull γ).obj K)) ≅ (pull p).obj E :=
    ((pullPushData B S hS).pushComp γ p₁).symm.app _ ≪≫ (eqToIso (by rw [h₁])).app _ ≪≫
      ((pullPushData B S hS).pushId U).app _ ≪≫ (pullComp B S hS γ q).symm.app E ≪≫
        (eqToIso (by rw [h₂])).app E
  exact ⟨(Retract.ofIso (e₄.symm ≪≫ (push p₁).mapIso e₃.symm)).trans
    (r₁.trans (.ofIso ((push p₁).mapIso e₂ ≪≫ e₁)))⟩

/-- **Proposition 1.4** ([Lan26c]).  Let `s : U ⟶ X` be a separated étale morphism of Noetherian
algebraic spaces.  Then `Ls^*` is essentially dense on bounded coherent complexes: every `M` in
$D^b_{coh}(U)$ is a direct summand of `Ls^*E` for some `E` in $D^b_{coh}(X)$. -/
theorem exists_dbCoh_nonempty_retract_pull
    (hU : IsNoetherianSpace U) (hX : IsNoetherianSpace X) (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsep : IsSeparated B S hS s.hom) {M : D B S hS U}
    (hM : DbCoh U M) : ∃ E, DbCoh X E ∧ Nonempty (Retract M ((pull s).obj E)) := by
  obtain ⟨T, p, t, hT, hp, -, ht, hpt⟩ :=
    exists_isOpenImmersion_isFinite_comp_eq_of_isQuasiFinite s.hom U.2 X.2
      ⟨isLocallyQuasiFinite_of_isEtale' B S hS hs,
        isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hX.2.1 hU.1 s.hom⟩ hsep
          hX.1 hX.2.1
  let T' : AlgebraicSpaces B S hS := ⟨T, hT⟩
  let p' : U ⟶ T' := ObjectProperty.homMk p
  let t' : T' ⟶ X := ObjectProperty.homMk t
  obtain rfl : p' ≫ t' = s := ObjectProperty.hom_ext _ hpt
  have htp : IsProperHom t' := ((isFinite_iff_isAffineHom_and_isProper B S hS hT X.2 t).1 ht).2
  have hT' := isNoetherianSpace_of_isProperHom t' hX htp
  obtain ⟨E, -, hE, -, ⟨e⟩⟩ := exists_dbCoh_nonempty_pull_iso hT' p' hp hM
  obtain ⟨r⟩ := nonempty_retract_pull_pull_push p' t' hp htp.1
    (IntegralTransform.isQuasiCompact_of_isProper htp) hs hE.1.2
  exact ⟨(push t').obj E, BaseChange.dbCoh_push_of_isProper t' hX htp hE,
    ⟨(Retract.ofIso e.symm).trans r⟩⟩

end DCAG.AlgebraicSpace
