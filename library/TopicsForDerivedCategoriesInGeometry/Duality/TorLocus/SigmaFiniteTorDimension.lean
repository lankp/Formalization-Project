/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.TensorCoproducts
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.Localizing
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.TorDimensionLocus

/-!
# The map `σ(f,E,G)` where `f` has finite Tor-dimension

For a 1-morphism `f : Y ⟶ X` of `(Sp/S)_{Noeth,sep,fp}`, the map
`σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` restricts to an isomorphism on every open subspace of `Y`
on which `f` has finite Tor-dimension ([Nee23, Proposition 13.11]).  For `f` of finite Tor-dimension
it is an isomorphism, the last sentence of [GL26, Lemma 2.24].

Fix `G` and a compactification `f = p ∘ j`.  Both sides, restricted to the open subspace, are exact
functors of `E` which respect coproducts, the second by [Nee23, Theorem 6.10] for the trivial square
of `p`.  They agree on perfect `E`, and the perfect complexes are the compact objects of `D_qc(X)`.

## Main definitions

* `DCAG.Duality.upperShriekQuasicoherent`: `f^! = Lj^* ∘ p^×`, with AxiomMath's functors.
* `DCAG.Duality.sigmaLeft`: `σ(f,-,G)` as a natural transformation.

## Main results

* `DCAG.Duality.preservesCoproducts_tensorQcBi_upperShriek_pullQc`
* `DCAG.Duality.isIso_pullQc_map_sigma_of_hasFiniteTorDimension`
* `DCAG.Duality.isIso_sigma_of_hasFiniteTorDimension`

## References

* [GL26, Lemma 2.24]
* [Nee23, Theorem 6.10, Proposition 13.11]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `f^! = Lj^* ∘ p^×` for a compactification `c : f = p ∘ j`, spelled with AxiomMath's functors
(definitionally `upperShriek c`).  An abbreviation, so that the shift and the exactness of the
composite of AxiomMath's functors apply. -/
abbrev upperShriekQuasicoherent {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  quasicoherentDerivedRightAdjoint B.contains_terminal c.p (c.isQcqsHom_p hXqc hXqs).srcQc
    (c.isQcqsHom_p hXqc hXqs).srcQs (c.isQcqsHom_p hXqc hXqs).tgtQs ⋙
    quasicoherentDerivedModulePullback c.j

/-- `σ(f,-,G)` as a natural transformation `Lf^*(-) ⊗^L f^!G ⟶ f^!(- ⊗^L G)` of functors
`D_qc(X) ⥤ D_qc(Y)`. -/
def sigmaLeft {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (G : (AlgebraicSpace.Dqc X).FullSubcategory) :
    quasicoherentDerivedModulePullback f ⋙
        (quasicoherentDerivedTensor B S hS Y).flip.obj
          ((upperShriekQuasicoherent c hXqc hXqs).obj G) ⟶
      (quasicoherentDerivedTensor B S hS X).flip.obj
          ((𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)).obj G) ⋙
        upperShriekQuasicoherent c hXqc hXqs where
  app E := sigma c hXqc hXqs E G
  naturality {E E'} h := by
    have := sigma_naturality c hXqc hXqs h (𝟙 G)
    simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] at this
    exact this

/-- Let `f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`, `c : f = p ∘ j` a compactification
defining `f^!`, and `ι : W₀ ⟶ Y` an open subspace on which `f` has finite Tor-dimension.  Then
`Lι^*f^!(- ⊗^L G) : D_qc(X) ⥤ D_qc(W₀)` respects coproducts, by [Nee23, Theorem 6.10] for the
trivial square of `p`. -/
theorem preservesCoproducts_tensorQcBi_upperShriek_pullQc {W₀ Y X : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hf : IsNoethSepFpHom f) (c : Compactification f) (ι : W₀ ⟶ Y)
    (hι : Space.IsOpenImmersion B S hS ι.hom) (hιf : HasFiniteTorDimension (ι ≫ f))
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (((quasicoherentDerivedTensor B S hS X).flip.obj G ⋙
        upperShriekQuasicoherent c hf.noetherian_target.1 hf.noetherian_target.2.1) ⋙
          quasicoherentDerivedModulePullback ι) := by
  have hXN := hf.noetherian_target
  have hP := c.isQcqsHom_p hXN.1 hXN.2.1
  have h := preservesCoproducts_upperTimes_comp_pullQc_of_isOpenImmersion hP c.isProper_p hXN
    (ι ≫ c.j) (isOpenImmersion_comp B S hS _ _ hι c.isOpenImmersion_j)
    (by rwa [Category.assoc, c.fac]) J
  have : PreservesColimitsOfShape (Discrete J) (upperShriekQuasicoherent c hXN.1 hXN.2.1 ⋙
      quasicoherentDerivedModulePullback ι) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ (Functor.isoWhiskerLeft
      (quasicoherentDerivedRightAdjoint B.contains_terminal c.p hP.srcQc hP.srcQs hP.tgtQs)
        (quasicoherentDerivedModulePullbackCompIso ι c.j).symm ≪≫
          (Functor.associator _ _ _).symm) h
  have := preservesCoproducts_tensorQcBi_flip_obj X G J
  exact preservesColimitsOfShape_of_natIso (Functor.associator _ _ _).symm

/-- **[Nee23, Proposition 13.11]** for Noetherian algebraic spaces: let `f : Y ⟶ X` be a 1-morphism
of `(Sp/S)_{Noeth,sep,fp}`, `c : f = p ∘ j` a compactification defining `f^!`, and `ι : W₀ ⟶ Y` an
open subspace on which `f` has finite Tor-dimension.  Then `Lι^*` sends `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶
f^!(E ⊗^L G)` to an isomorphism, for all `E, G ∈ D_qc(X)`.

Source statement: Let `X ⟶ Y ⟶ Z` be composable 1-morphisms in `S_e`, and assume `f` is flat and
`gf` is of finite Tor-dimension.  Then `f^*σ(g) : f^*μ_Y(g^* × g^!) ⟶ f^*g^!μ_Z` is an isomorphism.

The flat morphism of the source is the inclusion of the open subspace here. -/
@[paper Nee23 "13.11" "Noetherian algebraic spaces, on an open subspace"]
theorem isIso_pullQc_map_sigma_of_hasFiniteTorDimension {W₀ Y X : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hf : IsNoethSepFpHom f) (c : Compactification f) (ι : W₀ ⟶ Y)
    (hι : Space.IsOpenImmersion B S hS ι.hom) (hιf : HasFiniteTorDimension (ι ≫ f))
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) :
    IsIso ((pullQc ι).map (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G)) := by
  have hXN := hf.noetherian_target
  have hP := c.isQcqsHom_p hXN.1 hXN.2.1
  have hPN := BaseChange.isNoetherianSpace_of_isProperHom c.p hXN c.isProper_p
  have hιj := isOpenImmersion_comp B S hS _ _ hι c.isOpenImmersion_j
  have hW₀N := isNoetherian_of_isOpenImmersion_of_isPullback
    (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) c.p c.p (𝟙 X)) c.isProper_p hXN hιj
  have hιq := isQcqsHom_of_qcqs ι hW₀N.1 hW₀N.2.1 hf.noetherian_source.2.1
  have hjq := isQcqsHom_of_qcqs c.j hf.noetherian_source.1 hf.noetherian_source.2.1 hPN.2.1
  have hfqcqs := hf.isQcqsHom
  -- exactness
  have : (quasicoherentDerivedRightAdjoint B.contains_terminal c.p hP.srcQc hP.srcQs
    hP.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal c.p hP.srcQc hP.srcQs
      hP.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS c.j hjq.qc hjq.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS ι hιq.qc hιq.qs).isTriangulated_leftAdjoint
  have :=
    (quasicoherentDerivedModuleAdjunction B S hS f hfqcqs.qc hfqcqs.qs).isTriangulated_leftAdjoint
  let G' := (𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)).obj G
  let M := (upperShriekQuasicoherent c hXN.1 hXN.2.1).obj G
  have := isTriangulated_tensorQcBi_flip_obj X G'
  have := isTriangulated_tensorQcBi_flip_obj Y M
  -- the functors respect coproducts
  have h₁ := preservesCoproducts_pullQc_tensorQcBi_pullQc f hfqcqs.qc hfqcqs.qs ι hιq.qc hιq.qs M
  have h₂ := preservesCoproducts_tensorQcBi_upperShriek_pullQc hf c ι hι hιf G'
  have : IsIso (Functor.whiskerRight (sigmaLeft c hXN.1 hXN.2.1 G)
      (quasicoherentDerivedModulePullback ι)) :=
    isIso_of_isIso_app_of_isCompactObject hXN.1 hXN.2.1 _ fun E hE ↦ by
      have := isIso_sigma_of_perf c hXN.1 hXN.2.1 E G
        ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXN.1 hXN.2.1 E).1 hE)
      exact @Functor.map_isIso _ _ _ _ _ _ (quasicoherentDerivedModulePullback ι) _ this
  exact NatIso.isIso_app_of_isIso (Functor.whiskerRight (sigmaLeft c hXN.1 hXN.2.1 G)
    (quasicoherentDerivedModulePullback ι)) E

/-- **Lemma 2.24, last sentence** (`lem:neeman189`; [Nee23, Proposition 13.11]): let `f : Y ⟶ X` be
a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` of finite tor-dimension, `c : f = p ∘ j` a compactification
defining `f^!`, and `E, G ∈ D_qc(X)`.  Then `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` is an
isomorphism.

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact
quasi-separated and $X$ quasi-separated. Denote by $f^\times$ the right adjoint of
$\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ [Stacks, Tag 0E55].
Choose $E,G\in D_{\operatorname{qc}}(X)$. [...] If moreover `f` is a 1-morphism in
`(Sp/S)_{Noeth,sep,fp}`, there exists a bifunctorial morphism `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L
G)`. […] If `f` is of finite tor-dimension (e.g. flat), then `σ(f,E,G)` is an isomorphism. -/
@[paper GL26 "lem:neeman189" "(σ, f of finite tor-dimension)"]
theorem isIso_sigma_of_hasFiniteTorDimension {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom f) (hftd : HasFiniteTorDimension f) (c : Compactification f)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) :
    IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G) :=
  (NatIso.isIso_map_iff (pullQcIdIso Y) _).1 (isIso_pullQc_map_sigma_of_hasFiniteTorDimension hf c
    (𝟙 Y) (isOpenImmersion_of_isIso B S hS _) (by rwa [Category.id_comp]) E G)

end DCAG.Duality
