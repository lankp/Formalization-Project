/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherentDischarge
import FourierMukai.BaseChange.Adjoints.RelativeDualizingBaseChange

/-!
# Fourier–Mukai adjoints and their base change: GL26 Propositions 9.3, 9.6, Corollary 9.4, Lemma 9.5

Guisado Villalgordo–Lank (GL26), §9: for proper morphisms `f_i : Y_i ⟶ S'` to a Noetherian
algebraic space and a pseudo-coherent kernel `K` relatively perfect over `Y₂` (resp. `Y₁`), the
integral transform `Φ_K` has the right adjoint `Φ_{K^r}` (resp. left adjoint `Φ_{K^ℓ}`), its kernel
is bounded pseudo-coherent and commutes with quasi-affine base change, and `Φ_{K^r}` restricts to
`D^b_coh`.

## Main results

* `exists_adjunction_rightAdjointKernel` (**Proposition 9.3 (1)**,
  `prop:right_adjoint_pullback1`);
* `rightAdjointKernel_baseChange` (**Proposition 9.3 (2)**, `prop:right_adjoint_pullback2`);
* `dbCoh_obj_of_rightAdjointKernel`, `exists_adjunction_dbCoh_rightAdjointKernel` (**Corollary
  9.4**, `cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`: `Φ_{K^r}` restricts
  to `D^b_coh`, and `Φ_K ⊣ Φ_{K^r}` on `D^b_coh`);
* `exists_adjunction_leftAdjointKernel` (**Lemma 9.5**, `lem:left_adjoint`);
* `leftAdjointKernel_baseChange` (**Proposition 9.6**, `prop:left_adjoint_pullback`).

## Implementation notes

Corollary 9.4 follows from Proposition 9.3 (1) and `rightAdjointPreservesDbCoh_unconditional`.
Propositions 9.3, 9.6 and Lemma 9.5 are the theorems of the same names in
`FourierMukai/BaseChange/Adjoints/AdjointKernel.lean` at `tag0GFIQuasiPerfect` (Stacks 0GFI).
Proposition 6.2
(`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Lemma 4.4
(`RelPerfect.pushReflectsBounded_of_isQuasiAffineHom`) are used by name.
Non-vacuity: Setup
2.20 with `S' = T = h_S` affine Noetherian, `f₁ = f₂ = t = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`).

## References

* GL26, §9: Proposition 9.3 (`prop:right_adjoint_pullback1`, `prop:right_adjoint_pullback2`),
  Corollary 9.4, Lemma 9.5 (`lem:left_adjoint`), Proposition 9.6 (`prop:left_adjoint_pullback`);
  Lemmas 4.4, 5.3, 5.15, 9.2, Proposition 6.2, Setup 2.20.

## Tags

Fourier–Mukai transform, integral transform, adjoint kernel, base change, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces.BaseChangeAdjoints (leftAdjointKernel rightAdjointKernel)
open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.SpacesVerified.Duality
  RelativeFM.SpacesVerified.Reflexive

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 9.3 (1)** (`prop:right_adjoint_pullback1`).  Let `f_i : Y_i ⟶ S'` be proper
with `S'` Noetherian, and let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect
over `Y₂`.  Then `Φ_K ⊣ Φ_{K^r}` on `D_qc`: every pair of functors on `D_qc` lifting `Φ_K` and
`Φ_{K^r}` is adjoint, and `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (`rightAdjointKernel`) is bounded
pseudo-coherent.

Source statement: "Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic
spaces, $i=1,2$.  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ be pseudocoherent and
relatively perfect over $Y_2$.  Then: (1) The integral transform $\Phi_K\colon
D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ has a right adjoint, which is also an
integral transform $\Phi_{K^r}\colon D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$
where $K^r := \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(K, (p_2)^! \mathcal{O}_{Y_2})$ is
bounded pseudocoherent."  GL26 assumes the `f_i` moreover flat (Setup 2.20); the proof does not use
it.  The Noetherian sources are a consequence (Stacks 04ZK, 03ZM). -/
@[paper GL26 "prop:right_adjoint_pullback1"]
theorem exists_adjunction_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    (∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
      (G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (rightAdjointKernel f₁ f₂ hp adjZ K).obj) →
      Nonempty (F ⊣ G)) ∧
    DbCoh _ (rightAdjointKernel f₁ f₂ hp adjZ K).obj :=
  Spaces.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel (tag0GFIQuasiPerfect B S hS)
    hZ f₁ f₂ hS' hf₁ hf₂ K hKpc hKrp hp adjZ

/-- **Proposition 9.3 (2)** (`prop:right_adjoint_pullback2`).  In Setup 2.20 with `S'`, `T`
Noetherian, `t : T ⟶ S'` quasi-affine, `f_i` proper and `f₁` flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₂`.  Then `(K^r)_T ≅ (K_T)^r`, this complex is
bounded pseudo-coherent, and `Φ_{K_T} ⊣ Φ_{K_T^r}` on `D_qc` (as in Proposition 9.3 (1)).

Source statement: "The formation of the right-adjoint kernel \eqref{eq:right_adj_kernel} commutes
with quasi-affine base change.  Precisely: Consider \Cref{setup:fm_cube_pullback} with $t$
quasi-affine.  Then $(K^r)_T\cong (K_T)^r$, and this is a bounded pseudocoherent complex; let us
denote it by $K_T^r$.  Therefore, we have $\Phi_{K_T}\dashv \Phi_{K_T^r}$ on
$D_{\operatorname{qc}}$."  GL26 assumes `f₂` flat as well (Setup 2.20); the proof does not use
it. -/
@[paper GL26 "prop:right_adjoint_pullback2"]
theorem rightAdjointKernel_baseChange (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hTN : IsNoetherianSpace hZ T) (ht : IsQuasiAffineHom t)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (hpT : Spaces.Duality.IsQcqsHom hZ (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj (rightAdjointKernel f₁ f₂ hp adjZ K) ≅
      rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
    DbCoh _ (rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
      ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
    ∀ (F : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory)
      (G : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
        spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
            ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj) →
      Nonempty (F ⊣ G) :=
  Spaces.BaseChangeAdjoints.rightAdjointKernel_baseChange (tag0GFIQuasiPerfect B S hS)
    hZ f₁ f₂ t hS' hTN ht hf₁ hfl₁ hf₂ K hKpc hKrp hp adjZ hpT adjZT

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), the
restriction.  Let `f_i : Y_i ⟶ S'` be proper with `S'` Noetherian and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`
pseudo-coherent and relatively perfect over `Y₂`.  Then the integral transform `Φ_{K^r}` of
Proposition 9.3 (1) restricts to `D^b_coh`: every functor `G` on `D_qc` lifting `Φ_{K^r}` sends
`D^b_coh(Y₂)` into `D^b_coh(Y₁)`.

Source statement: "Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic
spaces with $i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent
and relatively perfect over each $Y_i$.  The integral transform $\Phi_{K^r}\colon
D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$ from \Cref{prop:right_adjoint_pullback1}
restricts to $D^b_{\operatorname{coh}}$.  Therefore, $\Phi_K\dashv\Phi_{K^r}$ on
$D^b_{\operatorname{coh}}$."  The statement implies the printed restriction: the corollary assumes
the `f_i` flat and `K` relatively perfect over `Y₁`, and the restriction uses neither. -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "(restriction to D^b_coh)"]
theorem dbCoh_obj_of_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory)
    (eG : G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
      spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (rightAdjointKernel f₁ f₂ hp
          adjZ K).obj)
    (A : (Dqc Y₂).FullSubcategory) (hA : DbCoh Y₂ A.obj) :
    DbCoh Y₁ (G.obj A).obj := by
  obtain ⟨adj⟩ := (exists_adjunction_rightAdjointKernel hZ f₁ f₂ hS' hf₁ hf₂ K hKpc hK₂ hp
    adjZ).1 (Spaces.BaseChangeAdjoints.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp.qc
      hp.qs K) G (Iso.refl _) eG
  exact rightAdjointPreservesDbCoh_unconditional hZ f₁ f₂ hS' hf₁ hf₂ K.obj K.property hKpc hK₂ _
    (Iso.refl _) G adj A hA

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), the
adjunction.  In the situation of `dbCoh_obj_of_rightAdjointKernel`, `Φ_K ⊣ Φ_{K^r}` on `D^b_coh`:
for all functors `F`, `G` on `D^b_coh` lifting `Φ_K` and `Φ_{K^r}`, `F ⊣ G`.

Source statement: "Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic
spaces with $i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent
and relatively perfect over each $Y_i$.  The integral transform $\Phi_{K^r}\colon
D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$ from \Cref{prop:right_adjoint_pullback1}
restricts to $D^b_{\operatorname{coh}}$.  Therefore, $\Phi_K\dashv\Phi_{K^r}$ on
$D^b_{\operatorname{coh}}$."  The functor `F` on `D^b_coh` with its comparison `eF` is taken as
given; that `Φ_K` restricts to `D^b_coh` is where the printed hypothesis "relatively perfect over
`Y₁`" enters, by Proposition 6.8 / Corollary 1.4
(`Spaces.Dbcoh.transformOver_preserves_dbCoh_of_isRelativelyPerfect`).  The flatness of the `f_i`
is not used. -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "(adjunction on D^b_coh)"]
theorem exists_adjunction_dbCoh_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : Spaces.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory)
    (G : (DbCoh Y₂).FullSubcategory ⥤ (DbCoh Y₁).FullSubcategory)
    (eF : F ⋙ (DbCoh _).ι ≅ (DbCoh _).ι ⋙ transformOver f₁ f₂ K.obj)
    (eG : G ⋙ (DbCoh _).ι ≅ (DbCoh _).ι ⋙
      spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (rightAdjointKernel f₁ f₂ hp
          adjZ K).obj) :
    Nonempty (F ⊣ G) := by
  have hY₁ := Spaces.Dbcoh.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hW := Spaces.Dbcoh.isNoetherianSpace_of_isProperHom hZ
    (pullback.fst f₁ f₂) hY₁ (Spaces.Dbcoh.isProperHom_fst hf₂)
  have hp₁ := Spaces.BaseChangeAdjoints.isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  let F₀ := Spaces.BaseChangeAdjoints.transform
    (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp.qc hp.qs K
  let G₀ := Spaces.BaseChangeAdjoints.transform
    (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
    (rightAdjointKernel f₁ f₂ hp adjZ K)
  obtain ⟨adj₀⟩ := (exists_adjunction_rightAdjointKernel hZ f₁ f₂ hS' hf₁ hf₂ K hKpc hK₂ hp
    adjZ).1 F₀ G₀ (Iso.refl _) (Iso.refl _)
  have h₁ : DbCoh Y₁ ≤ Spaces.Dqc Y₁ := Spaces.BaseChangeAdjoints.dbCoh_le_dqc
  have h₂ : DbCoh Y₂ ≤ Spaces.Dqc Y₂ := Spaces.BaseChangeAdjoints.dbCoh_le_dqc
  exact ⟨adj₀.restrictFullyFaithful (ObjectProperty.fullyFaithfulιOfLE h₁)
    (ObjectProperty.fullyFaithfulιOfLE h₂)
    (((Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimageIso eF.symm)
    (((Dqc Y₁).fullyFaithfulι.whiskeringRight _).preimageIso eG.symm)⟩

/-- **Lemma 9.5** (`lem:left_adjoint`).  Let `f_i : Y_i ⟶ S'` be proper with `S'` Noetherian, and
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over `Y₁`.  Then
`Φ_{K^ℓ} ⊣ Φ_K` on `D_qc`: every pair of functors on `D_qc` lifting `Φ_{K^ℓ}` and `Φ_K` is adjoint,
and `K^ℓ = 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` (`leftAdjointKernel`) is bounded pseudo-coherent.

Source statement: "Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic
spaces, $i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent and
relatively perfect over $Y_1$.  The integral transform $\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to
D_{\operatorname{qc}}(Y_2)$ has a left adjoint, which is also an integral transform
$\Phi_{K^\ell}\colon D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$, where $K^\ell :=
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (K, (p_1)^! \mathcal{O}_{Y_1})$ is bounded
pseudocoherent."  GL26 assumes the `f_i` moreover flat (Setup 2.20); the proof does not use it. -/
@[paper GL26 "lem:left_adjoint"]
theorem exists_adjunction_leftAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverFst f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    (∀ (F : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory)
      (G : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (leftAdjointKernel f₁ f₂ hp adjZ K).obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
      Nonempty (F ⊣ G)) ∧
    DbCoh _ (leftAdjointKernel f₁ f₂ hp adjZ K).obj :=
  Spaces.BaseChangeAdjoints.exists_adjunction_leftAdjointKernel (tag0GFIQuasiPerfect B S hS)
    hZ f₁ f₂ hS' hf₁ hf₂ K hKpc hKrp hp adjZ

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`).  In Setup 2.20 with `S'`, `T` Noetherian,
`t : T ⟶ S'` quasi-affine, `f_i` proper and `f₂` flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₁`.  Then `(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is
bounded pseudo-coherent, and `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on `D_qc` (as in Lemma 9.5).

Source statement: "The formation of the left-adjoint kernel \eqref{eq:left_adj_kernel} commutes
with quasi-affine base change.  Precisely: Consider \Cref{setup:fm_cube_pullback} with $t$
quasi-affine.  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ be pseudocoherent and
relatively perfect over $Y_1$.  Then $(K^\ell)_T\cong (K_T)^\ell$, and this is a bounded
pseudocoherent complex; let us denote it by $K_T^\ell$.  Therefore, we have
$\Phi_{K_T^\ell}\dashv \Phi_{K_T}$ on $D_{\operatorname{qc}}$."  GL26 assumes `f₁` flat as well
(Setup 2.20); the proof does not use it. -/
@[paper GL26 "prop:left_adjoint_pullback"]
theorem leftAdjointKernel_baseChange (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hTN : IsNoetherianSpace hZ T) (ht : IsQuasiAffineHom t)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverFst f₁ f₂ K.obj) (hp : Spaces.Duality.IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (hpT : Spaces.Duality.IsQcqsHom hZ (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj (leftAdjointKernel f₁ f₂ hp adjZ K) ≅
      leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
    DbCoh _ (leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
      ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
    ∀ (F : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory)
      (G : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
        spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hpT adjZT
            ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
      Nonempty (F ⊣ G) :=
  Spaces.BaseChangeAdjoints.leftAdjointKernel_baseChange (tag0GFIQuasiPerfect B S hS)
    hZ f₁ f₂ t hS' hTN ht hf₁ hf₂ hfl₂ K hKpc hKrp hp adjZ hpT adjZT

end RelativeFM.SpacesVerified.BaseChangeAdjoints
