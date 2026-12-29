/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineFinitePresentationFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DbCoh
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Subcomplex
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.Counit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Essential surjectivity of the pullback to a localization

Let `f : Y ⟶ X` be a finitely presented morphism from an algebraic space to an affine Noetherian
scheme, `p` a point of `X`, and `g_p : Y ×_X Spec 𝒪_{X,p} ⟶ Y` the projection.  Then
`Lg_p^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(Y ×_X Spec 𝒪_{X,p})` is essentially surjective.

## Main definitions

* `DCAG.AlgebraicSpace.pullDbCoh`: the functor `Lg^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(Y')` for `g` flat.

## Main results

* `DCAG.AlgebraicSpace.dbCoh_Q_obj_of_isCoherent`: a bounded complex of coherent modules on
  a Noetherian algebraic space is an object of `Dᵇ_coh`.
* `DCAG.AlgebraicSpace.exists_isCoherent_iso_Q_obj_of_dbCoh`: every object of `Dᵇ_coh` of a
  Noetherian algebraic space is a bounded complex of coherent modules.
* `DCAG.AlgebraicSpace.essSurj_pullDbCoh_of_isIso_counit`: `pullDbCoh g` is essentially
  surjective for a flat affine morphism `g` of Noetherian algebraic spaces whose counit
  `Lg^*Rg_* ⟶ 1` is an isomorphism on `D_qc`.
* `DCAG.AlgebraicSpace.essSurj_pullDbCoh_of_isPullback_stalkHom`: the statement above.
* `DCAG.AlgebraicSpace.essSurj_pullDbCoh_stalkHom`: the case `Y = X`.

## References

* [Lan26g]
* [Stacks Project, Tag 0735](https://stacks.math.columbia.edu/tag/0735)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y Y' : AlgebraicSpaces B S hS}

/-- A bounded complex of coherent modules on a Noetherian algebraic space `Y` is an object of
`Dᵇ_coh(Y)`. -/
theorem dbCoh_Q_obj_of_isCoherent (hY : Space.IsNoetherian B S hS B.contains_terminal Y.1)
    (K : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] (hK : ∀ n, isCoherent.{u, u} B S hS Y.1 Y.2 (K.X n)) :
    DbCoh Y ((DerivedCategory.Q (C := Space.Modules.{u, u} B S hS Y.1 Y.2)).obj K) := by
  let P := isCoherent.{u, u} B S hS Y.1 Y.2
  let K' : CochainComplex (CoherentModules.{u, u} B S hS Y.1 Y.2) ℤ :=
    { X := fun n ↦ ⟨K.X n, hK n⟩
      d := fun i j ↦ P.homMk (K.d i j)
      shape := fun i j h ↦ ObjectProperty.hom_ext _ (K.shape i j h)
      d_comp_d' := fun i j k _ _ ↦ ObjectProperty.hom_ext _ (K.d_comp_d i j k) }
  let e : (P.ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ≅ K :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by simp [K'])
  let e' : P.ι.mapDerivedCategory.obj (DerivedCategory.Q.obj K') ≅ DerivedCategory.Q.obj K :=
    P.ι.mapDerivedCategoryFactors.app K' ≪≫ DerivedCategory.Q.mapIso e
  refine (dbCoh_iff_of_isNoetherian hY _).2 ⟨⟨?_, ?_⟩, fun n ↦ ?_⟩
  · exact (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
      ⟨a, (DerivedCategory.isGE_Q_obj_iff K a).2 inferInstance⟩
  · exact (DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).2
      ⟨b, (DerivedCategory.isLE_Q_obj_iff K b).2 inferInstance⟩
  · exact P.prop_of_iso ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS Y.1 Y.2) n).mapIso e')
      (coherentDerivedComparison_mem B S hS Y.1 Y.2 (DerivedCategory.Q.obj K') n)

/-- Every object of `Dᵇ_coh(Y)`, for a Noetherian algebraic space `Y`, is a bounded complex of
coherent modules ([Lan26g, Lemma 4.7]). -/
theorem exists_isCoherent_iso_Q_obj_of_dbCoh (hY : Space.IsNoetherian B S hS B.contains_terminal
    Y.1)
    {E : D B S hS Y} (hE : DbCoh Y E) :
    ∃ (K : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) (a b : ℤ),
      K.IsStrictlyGE a ∧ K.IsStrictlyLE b ∧ (∀ n, isCoherent.{u, u} B S hS Y.1 Y.2 (K.X n)) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  have := isEquivalence_cohDerivedBoundedToDbCoh hY
  obtain ⟨E₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := cohDerivedBoundedToDbCoh hY) ⟨E, hE⟩
  obtain ⟨a, ha⟩ := E₀.property.1
  obtain ⟨b, hb⟩ := E₀.property.2
  obtain ⟨K, _, _, ⟨i⟩⟩ := E₀.obj.exists_iso_Q_obj_of_isGE_of_isLE a b
  let P := isCoherent.{u, u} B S hS Y.1 Y.2
  exact ⟨(P.ι.mapHomologicalComplex _).obj K, a, b, inferInstance, inferInstance,
    fun n ↦ (K.X n).property, ⟨(P.ι.mapDerivedCategoryFactors.app K).symm ≪≫
      P.ι.mapDerivedCategory.mapIso i.symm ≪≫ (ObjectProperty.ι _).mapIso e⟩⟩

/-- For a flat morphism `g` and a complex `K` of modules, `Lg^*K` is the complex `g^*K`
([Stacks, Tag 0735]). -/
theorem nonempty_pull_Q_obj_iso_of_isFlat (g : Y' ⟶ Y) (hg : IsFlat B S hS g.hom)
    [(modulePullback B S hS g).Additive]
    (K : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ) :
    Nonempty ((pull g).obj ((DerivedCategory.Q (C := Space.Modules.{u, u} B S hS Y.1 Y.2)).obj K) ≅
      (DerivedCategory.Q (C := Space.Modules.{u, u} B S hS Y'.1 Y'.2)).obj
        (((modulePullback B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  have := isIso_smallEtaleDerivedPullbackQComparison_of_isFlat g hg K
  let α := pullbackModulesIsoModulePullback B S hS g
  ⟨@asIso _ _ _ _ (smallEtaleDerivedPullbackQComparison g K) this ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.Hom.isoOfComponents (fun n ↦ α.app (K.X n))
      fun i j _ ↦ (α.hom.naturality (K.d i j)).symm)⟩

/-- For a flat morphism `g : Y' ⟶ Y`, the functor `Lg^*` maps `Dᵇ_coh(Y)` into `Dᵇ_coh(Y')`. -/
theorem dbCoh_pull_of_isFlat (g : Y' ⟶ Y) (hg : IsFlat B S hS g.hom) {A : D B S hS Y}
    (hA : DbCoh Y A) : DbCoh Y' ((pull g).obj A) :=
  ⟨⟨Reflexivity.isBounded_pull_of_isFlat g hg hA.1.1,
    derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g A hA.1.2⟩,
    Perfectness.isPseudoCoherent_pull g hA.2⟩

/-- The functor `Lg^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(Y')` of a flat morphism `g : Y' ⟶ Y`. -/
def pullDbCoh (g : Y' ⟶ Y) (hg : IsFlat B S hS g.hom) :
    (DbCoh Y).FullSubcategory ⥤ (DbCoh Y').FullSubcategory :=
  (DbCoh Y').lift ((DbCoh Y).ι ⋙ pull g) fun A ↦ dbCoh_pull_of_isFlat g hg A.property

/-- Let `E` be a complex of modules on `Y'` such that `g^*g_*Eⁿ ⟶ Eⁿ` is an isomorphism for every
`n`, and `i : A ⟶ g_*E` a morphism of complexes such that every `g^*(iⁿ)` is an isomorphism.  Then
the complex `g^*A` is isomorphic to `E`. -/
private lemma nonempty_mapHomologicalComplex_modulePullback_iso (g : Y' ⟶ Y)
    [(modulePushforward B S hS g).Additive] [(modulePullback B S hS g).Additive]
    {A : CochainComplex (Space.Modules.{u, u} B S hS Y.1 Y.2) ℤ}
    {E₀ : CochainComplex (Space.Modules.{u, u} B S hS Y'.1 Y'.2) ℤ}
    (hc : ∀ n, IsIso ((modulePullbackAdjunction B S hS g).counit.app (E₀.X n)))
    (i : A ⟶ ((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj E₀)
    (hi : ∀ n, IsIso ((modulePullback B S hS g).map (i.f n))) :
    Nonempty (((modulePullback B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ≅ E₀) :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun n ↦
      asIso ((modulePullback B S hS g).map (i.f n)) ≪≫
        asIso ((modulePullbackAdjunction B S hS g).counit.app (E₀.X n))) fun m n _ ↦ by
      have h₁ := (modulePullbackAdjunction B S hS g).counit.naturality (E₀.d m n)
      have h₂ : i.f m ≫ (modulePushforward B S hS g).map (E₀.d m n) = A.d m n ≫ i.f n := i.comm m n
      simp only [Iso.trans_hom, asIso_hom, Functor.mapHomologicalComplex_obj_d, Category.assoc]
      rw [← Functor.map_comp_assoc, ← h₂, Functor.map_comp_assoc]
      exact congrArg ((modulePullback B S hS g).map (i.f m) ≫ ·) h₁.symm⟩

/-- Let `g : Y' ⟶ Y` be a flat affine morphism of Noetherian algebraic spaces such that the counit
`Lg^*Rg_* ⟶ 1` is an isomorphism on `D_qc(Y')`.  Then `Lg^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(Y')` is
essentially surjective.

An object of `Dᵇ_coh(Y')` is a bounded complex `E₀` of coherent modules, `g_*E₀` is a bounded
complex of quasi-coherent modules representing `Rg_*E₀`, with `g^*g_*E₀ = E₀` by the hypothesis on
the counit (`isIso_modulePullbackAdjunction_counit_app_of_isIso_derived`), and a coherent subcomplex
`A ⊆ g_*E₀` with `g^*A = g^*g_*E₀` (`exists_mono_isCoherent_isIso_modulePullback_map`) is the
required object. -/
theorem essSurj_pullDbCoh_of_isIso_counit
    (hY : Space.IsNoetherian B S hS B.contains_terminal Y.1)
    (hY' : Space.IsNoetherian B S hS B.contains_terminal Y'.1)
    (g : Y' ⟶ Y) (hfl : IsFlat B S hS g.hom) (haff : IsAffineHom B S hS g.hom)
    (hε : ∀ E : D B S hS Y', Dqc Y' E → IsIso ((pullPushAdj g).counit.app E)) :
    (pullDbCoh g hfl).EssSurj := by
  refine ⟨fun ⟨E, hE⟩ ↦ ?_⟩
  obtain ⟨E₀, a, b, _, _, hE₀, ⟨e⟩⟩ := exists_isCoherent_iso_Q_obj_of_dbCoh hY' hE
  have hc (n : ℤ) : IsIso ((modulePullbackAdjunction B S hS g).counit.app (E₀.X n)) :=
    isIso_modulePullbackAdjunction_counit_app_of_isIso_derived g hfl haff _
      (hE₀ n).toIsQuasicoherentOnSite
      (hε _ (derivedCategoryB_singleFunctor_obj B S hS Y'.1 Y'.2 _
        (hE₀ n).toIsQuasicoherentOnSite))
  have : (modulePushforward B S hS g).Additive :=
    modulePushforward_additive B S hS g
  have : (modulePullback B S hS g).Additive :=
    modulePullback_additive g
  let M := ((modulePushforward B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj E₀
  obtain ⟨A, i, hmono, hA, hi⟩ := exists_mono_isCoherent_isIso_modulePullback_map g hY hY'.1 hfl M
    a b (fun n ↦ pushforwardPreservesQuasicoherence_of_isAffineHom B S hS g haff _
      (hE₀ n).toIsQuasicoherentOnSite)
    fun n ↦ (isCoherent.{u, u} B S hS Y'.1 Y'.2).prop_of_iso
      (asIso ((modulePullbackAdjunction B S hS g).counit.app (E₀.X n))).symm (hE₀ n)
  have hz (n : ℤ) (hn : IsZero (E₀.X n)) : IsZero (A.X n) :=
    have := hmono n
    (Functor.map_isZero (modulePushforward B S hS g) hn).of_mono (i.f n)
  have : A.IsStrictlyGE a := (A.isStrictlyGE_iff a).2 fun n hn ↦
    hz n (E₀.isZero_of_isStrictlyGE a n hn)
  have : A.IsStrictlyLE b := (A.isStrictlyLE_iff b).2 fun n hn ↦
    hz n (E₀.isZero_of_isStrictlyLE b n hn)
  obtain ⟨j⟩ := nonempty_mapHomologicalComplex_modulePullback_iso g hc i hi
  obtain ⟨k⟩ := nonempty_pull_Q_obj_iso_of_isFlat g hfl A
  exact ⟨⟨_, dbCoh_Q_obj_of_isCoherent hY A a b hA⟩,
    ⟨ObjectProperty.isoMk _ (k ≪≫ DerivedCategory.Q.mapIso j ≪≫ e)⟩⟩

/-- **Lemma 4.8** (`lem:counit_isomorphism_for_localization`), second assertion.  Let `T` be an
affine Noetherian scheme, `p` a point of `T`, `f : Y ⟶ T` a finitely presented morphism from an
algebraic space, and `g : Y' ⟶ Y` its base change along `l_p : Spec 𝒪_{T,p} ⟶ T`.  Then
`Lg^* : Dᵇ_coh(Y) ⥤ Dᵇ_coh(Y')` is essentially surjective.

Source statement: Let $f\colon Y \to X$ be a finitely presented morphism to an affine Noetherian
scheme from an algebraic space.  Denote by $l_p \colon \operatorname{Spec}(\mathcal{O}_{X,p}) \to X$
the canonical morphism induced by some $p\in |X|$.  Form the fibered square [...].  Moreover,
$\mathbf{L}g_p^\ast \colon D^b_{\operatorname{coh}}(Y) \to
D^b_{\operatorname{coh}}(Y\times_X\operatorname{Spec}(\mathcal{O}_{X,p}))$ is essentially
surjective.

The counit `Lg^*Rg_* ⟶ 1` is an isomorphism on `D_qc` by the first assertion
(`isIso_pullPushAdj_counit_app_of_isPullback_stalkHom`). -/
@[paper Lan26g "lem:counit_isomorphism_for_localization" "(essentially surjective)"]
theorem essSurj_pullDbCoh_of_isPullback_stalkHom
    (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T)
    {f : Y ⟶ Space.yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ Space.yonedaSpace B S hS (stalkObject T p)}
    (sq : IsPullback g f' f (stalkHom T p)) (hf : IsFinitePresentation B S hS f.hom) :
    (pullDbCoh g ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip
      (isFlat_stalkHom T p))).EssSurj := by
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (stalkObject T p)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian
      (Spec (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)))
  have hY := isNoetherian_of_isFinitePresentation B S hS B.contains_terminal f.hom Y.2
    (isAlgebraicSpace_yoneda B S hS T) hf
    (isNoetherian_yoneda_of_isNoetherian T)
  have hY' := isNoetherian_of_isFinitePresentation B S hS B.contains_terminal f'.hom Y'.2
    (isAlgebraicSpace_yoneda B S hS _)
    ((isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hf)
    (isNoetherian_yoneda_of_isNoetherian _)
  exact essSurj_pullDbCoh_of_isIso_counit hY hY' g _
    (IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq.flip)
      (isAffineHom_stalkHom T p))
    (isIso_pullPushAdj_counit_app_of_isPullback_stalkHom T p sq hf.2.1)

/-- **Localization at a prime** (`Y = X` in `essSurj_pullDbCoh_of_isPullback_stalkHom`): for an
affine Noetherian scheme `T` and a point `p`, every bounded coherent object over `𝒪_{T,p}` is the
pullback of a bounded coherent object over `T`. -/
theorem essSurj_pullDbCoh_stalkHom (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    (pullDbCoh (stalkHom T p) (isFlat_stalkHom T p)).EssSurj :=
  essSurj_pullDbCoh_of_isPullback_stalkHom T p (f := 𝟙 _) (f' := 𝟙 _)
    (IsPullback.of_vert_isIso ⟨by simp⟩)
    (isFinitePresentation_id B S hS (isAlgebraicSpace_yoneda B S hS T))

end DCAG.AlgebraicSpace
