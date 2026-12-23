/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Adjoints.RelativeDualizingBaseChange
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
import FourierMukai.BaseChange.BoundedCoherent.QuasiAffineBaseChange
import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Propositions 9.3, 9.6, Lemma 9.5 and Corollary 9.4: adjoint kernels

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9:
**Proposition 9.3** (`prop:right_adjoint_pullback`), **Lemma 9.5** (`lem:left_adjoint`) and
**Proposition 9.6** (`prop:left_adjoint_pullback`).  Let `f_i : Y_i ⟶ S'` be proper morphisms
of Noetherian algebraic spaces (GL26: proper and flat; flatness is assumed only where the proofs
use it, that of `f₁` in 9.3 (2) and of `f₂` in 9.6), `p_i : Y₁ ×_{S'} Y₂ ⟶ Y_i` the
projections, and, in Setup 2.20 (`setup:fm_cube_pullback`), `t : T ⟶ S'` a morphism of Noetherian
algebraic spaces, `t' = cubeMap f₁ f₂ t` and `K_T = L(t')^*K`.

## What is proved

* `rightAdjointKernel`: `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (`eq:right_adj_kernel`);
  `leftAdjointKernel`: `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` (`eq:left_adj_kernel`).
* `exists_adjunction_rightAdjointKernel`, **Proposition 9.3 (1)**: for
  `K` pseudo-coherent and relatively perfect over `Y₂`, `Φ_K ⊣ Φ_{K^r}` on `D_qc` and `K^r` is
  bounded pseudo-coherent (`D^b_coh`).
* `rightAdjointKernel_baseChange`, **Proposition 9.3
  (2)**: for `t` quasi-affine, `(K^r)_T ≅ (K_T)^r`, this complex is in `D^b_coh`, and
  `Φ_{K_T} ⊣ Φ_{K_T^r}` on `D_qc`.
* `exists_adjunction_leftAdjointKernel`, **Lemma 9.5**: for `K`
  pseudo-coherent and relatively perfect over `Y₁`, `Φ_{K^ℓ} ⊣ Φ_K` on `D_qc` and `K^ℓ` is in
  `D^b_coh`.
* `leftAdjointKernel_baseChange`, **Proposition 9.6**:
  for `t` quasi-affine, `(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is in `D^b_coh`, and
  `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on `D_qc`.
* `dbCoh_obj_of_rightAdjointKernel`, `exists_adjunction_dbCoh_rightAdjointKernel`, **Corollary 9.4**
  (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): `Φ_{K^r}` restricts to
  `D^b_coh`, and `Φ_K ⊣ Φ_{K^r}` there.
* `nonempty_adjunction_of_isos`: an adjunction transfers to functors isomorphic to its functors
  after the inclusions.

## Proof

* 9.3 (1): `K` is `p₂`-quasi-perfect (Proposition 6.2), so Proposition 5.12 at `G = 𝒪` gives
  `𝐑𝓗om(K, p₂^×A) ≅ K^r ⊗^L L(p₂)^*A`, and `Φ_K ⊣ R(p₁)_*𝐑𝓗om(K, p₂^×(-))`
  (`transformAdjOfIso`); `K^r ∈ D^b_coh` by Lemmas 5.15 and 5.3
  (`dbCoh_qcHom_upperTimes_structure`).
* 9.5: `K` is `p₁`-quasi-perfect (Proposition 6.2) and Theorem 5.18 gives the adjunction
  (`transformLeftAdj`); `K^ℓ ∈ D^b_coh` as above.
* 9.3 (2), 9.6: the isomorphism of kernels is Lemma 9.2 on the face `(t', q₂, p₂, t₂)` (resp.
  `(t', q₁, p₁, t₁)`) of the cube, `θ_□` being invertible by flat base change (Stacks 08IR); `K_T`
  is pseudo-coherent (Stacks 08H4) and relatively perfect over `Y₂ ×_{S'} T` (resp.
  `Y₁ ×_{S'} T`) by Theorem 6.16, so 9.3 (1) (resp. 9.5) applies to `K_T` over `T`.

## Rendering

`p^×` (the right adjoint of `R p_*`, Stacks 0E55) stands for GL26's `p^!`: they are isomorphic for
the proper `p` (Lemma 2.22).  `𝐑𝓗om` is `qcHom adjZ` for any coherator `adjZ` (Lemma 2.11); the
statements quantify over the coherators.  "`Φ_K ⊣ Φ_{K^r}` on `D_qc`" is: for every pair of
functors on `D_qc` lifting the two integral transforms, there is an adjunction between them.
`Φ_{K^r}` is the integral transform `A ↦ R(p₁)_*(L(p₂)^*A ⊗^L K^r)` (`spanTransform p₂ p₁`).
"Bounded pseudo-coherent" is `D^b_coh` (on a Noetherian space).  `Y₁`, `Y₂`, `T` Noetherian
follow from `S'`, `T` Noetherian and `f_i` proper.

## Inputs

Tagged AxiomMath inputs (Stacks 0GFI through Lemma 5.3 (2), among others).  Lemma 9.2
(`isIso_relativeDualBaseChange`), Proposition 6.2
(`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Lemma 4.4
(`RelPerfect.pushReflectsBounded_of_isQuasiAffineHom`), Lemma 5.15
(`SpacesVerified.Duality.dplusCoh_upperShriek_obj`) and Lemma 5.3 (3)
(`SpacesVerified.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`) are used by name.

## Non-vacuity

The hypotheses hold over an affine, locally Noetherian base with `S' = T = Y₁ = Y₂` the base space,
`t = f₁ = f₂ = 𝟙` and `K = 0` (`Statements.setup_hypotheses_satisfiable`); the functors `F`, `G`
exist (`transform`, and its analogue for the reverse span, lift the integral transforms to `D_qc`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The object of `Sp` (quasi-compact quasi-separated algebraic spaces) underlying a Noetherian
algebraic space. -/
abbrev spOfNoetherian {hZ : B.Contains (⊤_ Scheme.{u})} {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) : Mates.Sp B S hS hZ :=
  ⟨X, hX.1, hX.2.1⟩

/-! ### The adjoint kernels -/

/-- **The right-adjoint kernel** `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of GL26 Proposition 9.3 (1)
(`eq:right_adj_kernel`), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, `p₂ = pullback.snd f₁ f₂`, `p₂^× ≅ p₂^!`
(Lemma 2.22) and `𝐑𝓗om` computed with the coherator `adjZ` (Lemma 2.11). -/
abbrev rightAdjointKernel
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.snd f₁ f₂) hp).obj
    (QuasiPerfectRest.structureQcObj Y₂))

/-- **The left-adjoint kernel** `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` of GL26 Lemma 9.5
(`eq:left_adj_kernel`), for `p₁ = pullback.fst f₁ f₂` (as for `rightAdjointKernel`). -/
abbrev leftAdjointKernel
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.fst f₁ f₂) hp).obj
    (QuasiPerfectRest.structureQcObj Y₁))

/-- An adjunction `F₀ ⊣ G₀` between full subcategories transfers to any `F`, `G` that agree with
`F₀`, `G₀` after the (fully faithful) inclusions. -/
theorem nonempty_adjunction_of_isos {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {ι₁ : C₁ ⥤ D₁} {ι₂ : C₂ ⥤ D₂} (h₁ : ι₁.FullyFaithful)
    (h₂ : ι₂.FullyFaithful) {F F₀ : C₁ ⥤ C₂} {G G₀ : C₂ ⥤ C₁} (adj₀ : F₀ ⊣ G₀)
    (eF : F ⋙ ι₂ ≅ F₀ ⋙ ι₂) (eG : G ⋙ ι₁ ≅ G₀ ⋙ ι₁) : Nonempty (F ⊣ G) :=
  ⟨(adj₀.ofNatIsoLeft ((h₂.whiskeringRight _).preimageIso eF).symm).ofNatIsoRight
    ((h₁.whiskeringRight _).preimageIso eG).symm⟩

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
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
bounded pseudocoherent."  Holds without flatness of the `f_i`; implies the printed statement.  The
Noetherian sources are a consequence (Stacks 04ZK, 03ZM). -/
@[paper GL26 "prop:right_adjoint_pullback1"]
theorem exists_adjunction_rightAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    (∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
      (G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (rightAdjointKernel f₁ f₂ hp adjZ K).obj) →
      Nonempty (F ⊣ G)) ∧
    DbCoh _ (rightAdjointKernel f₁ f₂ hp adjZ K).obj := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  -- `K` is `p₂`-quasi-perfect (Proposition 6.2)
  have hKq : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj :=
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ (pullback.snd f₁ f₂) hY₂
        hW (isProperHom_snd hf₁) K.obj
      (dminusCoh_of_isPseudoCoherent hZ hW K.property hKpc)).1.1 hKrp
  let adjY₂ := coheratorAdj hZ Y₂ hY₂.1 hY₂.2.1
  refine ⟨fun F G eF eG => ?_, dbCoh_qcHom_upperTimes_structure
      (pullback.snd f₁ f₂) hY₂ hW
      (isProperHom_snd hf₁) hp adjZ K hKpc hKrp⟩
  -- Proposition 5.12 at `G = 𝒪`
  have h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (QuasiPerfectRest.tensorComparisonQc
      (pullback.snd f₁ f₂) hp adjZ K
      (QuasiPerfectRest.structureQcObj Y₂) A) := fun A => by
    have := QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
      (pullback.snd f₁ f₂) hp
      hY₂.1 adjZ adjY₂ K hKq (QuasiPerfectRest.structureQcObj Y₂)
    exact NatIso.isIso_app_of_isIso (QuasiPerfectRest.tensorComparisonQcNatTrans
      (pullback.snd f₁ f₂) hp adjZ K
      (QuasiPerfectRest.structureQcObj Y₂)) A
  let adj₀ := transformAdjOfIso (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) (hp₂ := hp) adjZ K hp₁.qc hp₁.qs h512 _ (Iso.refl _)
  -- identify `F`, `G` with the functors of `adj₀`; `Φ_{K^r}` up to the symmetry of `⊗^L`
  exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
    (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull (pullback.snd f₁ f₂))
      (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push (pullback.fst f₁ f₂))))

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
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
pseudocoherent."  Holds without flatness of the `f_i`; implies the printed statement. -/
@[paper GL26 "lem:left_adjoint"]
theorem exists_adjunction_leftAdjointKernel (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverFst f₁ f₂ K.obj) (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    (∀ (F : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory)
      (G : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory),
      (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (leftAdjointKernel f₁ f₂ hp adjZ K).obj) →
      (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ K.obj) →
      Nonempty (F ⊣ G)) ∧
    DbCoh _ (leftAdjointKernel f₁ f₂ hp adjZ K).obj := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  -- `K` is `p₁`-quasi-perfect (Proposition 6.2)
  have hKq : IsQuasiPerfect (pullback.fst f₁ f₂) K.obj :=
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ (pullback.fst f₁ f₂) hY₁
        hW (isProperHom_fst hf₂) K.obj
      (dminusCoh_of_isPseudoCoherent hZ hW K.property hKpc)).1.1 hKrp
  refine ⟨fun F G eF eG => ?_, dbCoh_qcHom_upperTimes_structure
      (pullback.fst f₁ f₂) hY₁ hW
      (isProperHom_fst hf₂) hp adjZ K hKpc hKrp⟩
  let adj₀ := transformLeftAdj
    (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) adjZ K hp hY₁.1
    hp₂.qc hp₂.qs hKq hKpc
  -- identify `F`, `G` with the functors of `adj₀`; `Φ_K` up to the symmetry of `⊗^L`
  exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
    (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull (pullback.fst f₁ f₂))
      (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push (pullback.snd f₁ f₂))))

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
/-- **Proposition 9.3 (2)** (`prop:right_adjoint_pullback2`).  In Setup 2.20 with `S'`, `T`
Noetherian, `t : T ⟶ S'` quasi-affine, `f_i` proper and `f₁` flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₂`.  Then `(K^r)_T ≅ (K_T)^r`, this complex is
bounded pseudo-coherent, and `Φ_{K_T} ⊣ Φ_{K_T^r}` on `D_qc` (as in Proposition 9.3 (1)).

Source statement: "The formation of the right-adjoint kernel \eqref{eq:right_adj_kernel} commutes
with quasi-affine base change.  Precisely: Consider \Cref{setup:fm_cube_pullback} with $t$
quasi-affine.  Then $(K^r)_T\cong (K_T)^r$, and this is a bounded pseudocoherent complex; let us
denote it by $K_T^r$.  Therefore, we have $\Phi_{K_T}\dashv \Phi_{K_T^r}$ on
$D_{\operatorname{qc}}$."  Holds without flatness of `f₂`; implies the printed statement. -/
@[paper GL26 "prop:right_adjoint_pullback2"]
theorem rightAdjointKernel_baseChange (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hTN : IsNoetherianSpace hZ T) (ht : IsQuasiAffineHom t)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (hpT : IsQcqsHom hZ (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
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
      Nonempty (F ⊣ G) := by
  -- the spaces of the cube are Noetherian
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hU₂ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hTN (isProperHom_snd hf₂)
  have hq₂ : IsProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_snd (isProperHom_snd hf₁)
  have hY' := isNoetherianSpace_of_isProperHom hZ _ hU₂ hq₂
  -- the face `(t', q₂, p₂, t₂)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let g : spOfNoetherian hU₂ ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.fst f₂ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₂ :=
    ObjectProperty.homMk (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hfl : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hg : IsQuasiAffineHom (pullback.fst f₂ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ
      (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) K.obj
    (dminusCoh_of_isPseudoCoherent hZ hW K.property hKpc)).2 hKrp
  -- `K_T` is relatively perfect over `Y₂ ×_{S'} T` (Theorem 6.16) and pseudo-coherent (08H4)
  have hKt : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverSnd_baseChangeKernel hZ
      f₁ f₂ t hS' hTN hf₁ hfl₁ hf₂ ht hKrp
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) :=
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K.obj hKpc
  have h1 := exists_adjunction_rightAdjointKernel hZ
    (pullback.snd f₁ t) (pullback.snd f₂ t) hTN (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    ((pullQc (cubeMap f₁ f₂ t)).obj K) hKtpc hKt hpT adjZT
  -- `(K^r)_T ≅ (K_T)^r`: Lemma 9.2
  have h92K := isIso_relativeDualBaseChange_of_isFlat sq adjZ adjZT hY₂ hW
    (isProperHom_snd hf₁) hfl hg K hK hKrp
  exact ⟨⟨@asIso _ _ _ _ _ h92K⟩, h1.2, h1.1⟩

set_option maxHeartbeats 1000000 in
-- the statements unfold to large terms; their elaboration needs more heartbeats
/-- **Proposition 9.6** (`prop:left_adjoint_pullback`).  In Setup 2.20 with `S'`, `T` Noetherian,
`t : T ⟶ S'` quasi-affine, `f_i` proper and `f₂` flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudo-coherent and relatively perfect over `Y₁`.  Then `(K^ℓ)_T ≅ (K_T)^ℓ`, this complex is
bounded pseudo-coherent, and `Φ_{K_T^ℓ} ⊣ Φ_{K_T}` on `D_qc` (as in Lemma 9.5).

Source statement: "The formation of the left-adjoint kernel \eqref{eq:left_adj_kernel} commutes
with quasi-affine base change.  Precisely: Consider \Cref{setup:fm_cube_pullback} with $t$
quasi-affine.  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ be pseudocoherent and
relatively perfect over $Y_1$.  Then $(K^\ell)_T\cong (K_T)^\ell$, and this is a bounded
pseudocoherent complex; let us denote it by $K_T^\ell$.  Therefore, we have
$\Phi_{K_T^\ell}\dashv \Phi_{K_T}$ on $D_{\operatorname{qc}}$."  Holds without flatness of `f₁`;
implies the printed statement. -/
@[paper GL26 "prop:left_adjoint_pullback"]
theorem leftAdjointKernel_baseChange (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hTN : IsNoetherianSpace hZ T) (ht : IsQuasiAffineHom t)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : IsPseudoCoherent _ K.obj)
    (hKrp : IsRelPerfOverFst f₁ f₂ K.obj) (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (hpT : IsQcqsHom hZ (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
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
      Nonempty (F ⊣ G) := by
  -- the spaces of the cube are Noetherian
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hU₁ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ t) hTN (isProperHom_snd hf₁)
  have hq₁ : IsProperHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_fst (isProperHom_snd hf₂)
  have hY' := isNoetherianSpace_of_isProperHom hZ _ hU₁ hq₁
  -- the face `(t', q₁, p₁, t₁)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ f₂)
  let g : spOfNoetherian hU₁ ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₁ :=
    ObjectProperty.homMk (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_fst f₁ f₂ t
  have hfl : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  have hg : IsQuasiAffineHom (pullback.fst f₁ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ
      (pullback.fst f₁ f₂) hY₁ hW (isProperHom_fst hf₂) K.obj
    (dminusCoh_of_isPseudoCoherent hZ hW K.property hKpc)).2 hKrp
  -- `K_T` is relatively perfect over `Y₁ ×_{S'} T` (Theorem 6.16) and pseudo-coherent (08H4)
  have hKt : IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverFst_baseChangeKernel hZ
      f₁ f₂ t hS' hTN hf₁ hf₂ hfl₂ ht hKrp
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) :=
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K.obj hKpc
  have h1 := exists_adjunction_leftAdjointKernel hZ
    (pullback.snd f₁ t) (pullback.snd f₂ t) hTN (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    ((pullQc (cubeMap f₁ f₂ t)).obj K) hKtpc hKt hpT adjZT
  -- `(K^ℓ)_T ≅ (K_T)^ℓ`: Lemma 9.2
  have h92K := isIso_relativeDualBaseChange_of_isFlat sq adjZ adjZT hY₁ hW
    (isProperHom_fst hf₂) hfl hg K hK hKrp
  exact ⟨⟨@asIso _ _ _ _ _ h92K⟩, h1.2, h1.1⟩

/-! ### Corollary 9.4 -/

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
$D^b_{\operatorname{coh}}$."  Holds without flatness of the `f_i` and without relative perfectness
of `K` over `Y₁`; implies the printed restriction. -/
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
  exact dbCoh_obj_of_adjunction_transformOver hZ f₁ f₂ hS' hf₁ hf₂ K.obj K.property hKpc hK₂ _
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
given; `Φ_K` restricts to `D^b_coh` for `K` relatively perfect over `Y₁`, by Proposition 6.8 /
Corollary 1.4 (`Spaces.Dbcoh.transformOver_preserves_dbCoh_of_isRelativelyPerfect`).  Holds
without flatness of the `f_i`; implies the printed statement. -/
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

end RelativeFM.Spaces.BaseChangeAdjoints
