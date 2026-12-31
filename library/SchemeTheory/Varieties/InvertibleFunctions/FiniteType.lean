/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleFunctions/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.InvertibleFunctions.NormalModel
public import SchemeTheory.Varieties.NormalizationMono.Basic

/-!
# Invertible functions on an integral scheme locally of finite type over a field

Let `k` be an algebraically closed field and let `X` be an integral scheme locally of finite type
over `k`.  The group of invertible global functions on `X` modulo `k^*` is finitely generated.

## Main results

* `AlgebraicGeometry.fg_units_quotient_of_injective_appTop`: finite generation passes from `V` to
  `W` along a morphism `V ⟶ W` that is injective on global sections.
* `AlgebraicGeometry.exists_properVariety_model_of_isAffine`: an affine integral scheme locally of
  finite type over a field is an open subscheme of a proper variety over that field.
* `AlgebraicGeometry.fg_units_quotient_of_isNormal`: finite generation for a normal scheme.
* `AlgebraicGeometry.fg_units_quotient_of_locallyOfFiniteType`: finite generation in general.

## References

* [Stacks Project, Tag 04L5](https://stacks.math.columbia.edu/tag/04L5)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `W` be a scheme over a field `k` and let `h : V ⟶ W` be a morphism that is injective on
global sections.  If the group of invertible functions on `V` modulo `k^*` is finitely generated,
then so is the group of invertible functions on `W` modulo `k^*`. -/
theorem fg_units_quotient_of_injective_appTop (k : Type u) [Field k] {V W : Scheme.{u}}
    (g : W ⟶ Spec (.of k)) (h : V ⟶ W) (hinj : Function.Injective h.appTop.hom)
    (hFG : Group.FG (Γ(V, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (h ≫ g).appTop).hom).toMonoidHom).range)) :
    Group.FG (Γ(W, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toMonoidHom).range) := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc] at hFG
  exact Group.fg_units_quotient_of_injective _ h.appTop.hom hinj

/-- An affine integral scheme locally of finite type over a field is an open subscheme of a proper
variety over that field, compatibly with the structure morphisms. -/
theorem exists_properVariety_model_of_isAffine (k : Type u) [Field k] {Y : Scheme.{u}}
    [IsAffine Y] [IsIntegral Y] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    ∃ (Ybar : Scheme.{u}) (p : Ybar ⟶ Spec (.of k)) (_ : IsProperVariety k p) (j : Y ⟶ Ybar)
      (_ : IsOpenImmersion j), j ≫ p = g := by
  obtain ⟨n, i, _, hig⟩ := exists_immersion_projectiveSpace g
  have : QuasiSeparatedSpace (ProjectiveSpace n (Spec (.of k))) :=
    quasiSeparatedSpace_of_quasiSeparated (ProjectiveSpace n (Spec (.of k)) ↘ Spec (.of k))
  have : IsOpenImmersion i.toImage := isOpenImmersion_toImage i (.inr inferInstance)
  have : IrreducibleSpace i.image := by
    refine (irreducibleSpace_def _).mpr ?_
    rw [Set.top_eq_univ, ← i.toImage.denseRange.closure_range]
    have himg := ((IrreducibleSpace.isIrreducible_univ Y).image _
      i.toImage.continuous.continuousOn).closure
    rwa [Set.image_univ] at himg
  have : IsIntegral i.image := isIntegral_of_irreducibleSpace_of_isReduced _
  set q : i.image ⟶ Spec (.of k) :=
    i.imageι ≫ (ProjectiveSpace n (Spec (.of k)) ↘ Spec (.of k)) with hq
  have : IsProper q := by rw [hq]; infer_instance
  have : IsVariety k q := IsVariety.mk
  refine ⟨i.image, q, IsProperVariety.mk, i.toImage, inferInstance, ?_⟩
  rw [hq, ← Category.assoc, Scheme.Hom.toImage_imageι]
  exact hig

/-- **Stacks Project, Tag 04L5** for an affine normal scheme.  Let `k` be an algebraically closed
field and let `Y` be an affine normal integral scheme locally of finite type over `k`.  The group of
invertible global functions on `Y` modulo `k^*` is finitely generated. -/
theorem fg_units_quotient_of_isAffine_isNormal (k : Type u) [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsAffine Y] [IsIntegral Y] [IsNormal Y] (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] :
    Group.FG (Γ(Y, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toMonoidHom).range) := by
  obtain ⟨Ybar, p, _, j, _, rfl⟩ := exists_properVariety_model_of_isAffine k g
  exact fg_units_quotient_of_isOpenImmersion_into_properVariety k p j

/-- **Stacks Project, Tag 04L5** for a normal scheme.  Let `k` be an algebraically closed field and
let `X` be a normal integral scheme locally of finite type over `k`.  The group of invertible global
functions on `X` modulo `k^*` is finitely generated. -/
theorem fg_units_quotient_of_isNormal (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [IsIntegral X] [IsNormal X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).toMonoidHom).range) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let U := X.affineCover.X (X.affineCover.idx x)
  let ι : U ⟶ X := X.affineCover.f (X.affineCover.idx x)
  have : IsOpenImmersion ι := X.affineCover.map_prop _
  have : Nonempty U := (X.affineCover.covers x).nonempty
  have : IsIntegral U := isIntegral_of_isOpenImmersion ι
  have : IsNormal U := isNormal_of_iso ι.isoOpensRange
  have : IsDominant ι := ⟨ι.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant ι
  exact fg_units_quotient_of_injective_appTop k f ι (fun a b hab ↦ ι.app_injective ⊤ hab)
    (fg_units_quotient_of_isAffine_isNormal k (ι ≫ f))

/-- **Stacks Project, Tag 04L5.** Let `k` be an algebraically closed field and let `X` be an
integral scheme locally of finite type over `k`.  The group of invertible global functions on `X`
modulo `k^*` is finitely generated. -/
@[stacks 04L5]
theorem fg_units_quotient_of_locallyOfFiniteType (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
    Group.FG (Γ(X, ⊤)ˣ ⧸ (Units.map φ.toMonoidHom).range) := by
  intro φ
  have hfin := finite_irreducibleComponents_of_isIntegral X
  have := Scheme.quasiCompactFromGenericPointResidueFields X hfin
  have := Scheme.quasiSeparatedFromGenericPointResidueFields X
  have : IsFinite (X.normalization hfin) :=
    normalization_isFinite X (isJapaneseScheme_of_isNagataScheme X
      (isNagataScheme_of_locallyOfFiniteType_over_field k f))
  have : IsNormal (X.normalizationScheme hfin) := Scheme.isNormal_normalizationScheme X hfin
  refine fg_units_quotient_of_injective_appTop k f (X.normalization hfin)
    (fun a b hab ↦ DCAG.AlgebraicGeometry.Normalization.injective_fromNormalization_app
      (Scheme.fromGenericPointResidueFields X) ⊤ hab) ?_
  exact fg_units_quotient_of_isNormal k (X.normalization hfin ≫ f)

end AlgebraicGeometry

end
