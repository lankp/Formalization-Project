/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSeparated
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.CanonicalMorphism
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.Counit
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.StrictHenselizationStalk
import SchemeTheory.PropertiesOfSchemes.LocalGlobalSections
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AffineBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange

/-!
# Permanence of the condition on the unit

A morphism `f : Y ⟶ X` of algebraic spaces satisfies `𝒪_X ≅ Rf_*𝒪_Y` if the unit `𝒪_X ⟶ Rf_*𝒪_Y` is
an isomorphism.  The condition can be tested on `f ∘ b` when `b` satisfies it.  It is stable under
flat base change, it descends along faithfully flat morphisms, and over a scheme it can be tested on
the spectra of the local rings.  If a normal scheme satisfies it over the spectrum of a local ring,
then both are integral and normal.

## Main results

* `DCAG.DirectImageLocalization.structureUnit_comp`: the unit of a composite.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.comp_iff`: composites.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.of_isPullback`,
  `DCAG.DirectImageLocalization.isStructureUnitIso_iff_of_isPullback_of_isSurjective`: flat
  base change and faithfully flat descent.
* `DCAG.DirectImageLocalization.isStructureUnitIso_iff_forall_stalkHom`: the local rings.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.isIntegral_and_isIntegrallyClosed`:
  normal schemes over the spectrum of a local ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 033N, 0358 and 0D6E.

## Tags

derived direct image, unit, flat base change, faithfully flat descent, normal scheme
-/

public section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.Examples.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Z X' Y' : AlgebraicSpaces B S hS}

/-! ### Composites -/

/-- Let `L₁ ⊣ R₁`, `L₂ ⊣ R₂` and `L ⊣ R` be adjunctions with a morphism `d : L ⟶ L₂ L₁`, and let
`c : R₁ R₂ ⟶ R` be conjugate to it.  For morphisms `φ₁ : L₁ x ⟶ y` and `φ₂ : L₂ y ⟶ z`, the morphism
adjoint to `L x ⟶ L₂ L₁ x ⟶ L₂ y ⟶ z` is the composite of those adjoint to `φ₁` and `φ₂`, and
`c`. -/
private theorem unit_comp_map_eq_of_conjugateEquiv {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {L : C ⥤ E} {R : E ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj : L ⊣ R) (d : L ⟶ L₁ ⋙ L₂) {x : C} {y : D} {z : E}
    (φ₁ : L₁.obj x ⟶ y) (φ₂ : L₂.obj y ⟶ z) :
    adj.unit.app x ≫ R.map (d.app x ≫ L₂.map φ₁ ≫ φ₂) =
      (adj₁.unit.app x ≫ R₁.map φ₁) ≫ R₁.map (adj₂.unit.app y ≫ R₂.map φ₂) ≫
        (conjugateEquiv (adj₁.comp adj₂) adj d).app z := by
  have h := unit_conjugateEquiv (adj₁.comp adj₂) adj d x
  have hn := (conjugateEquiv (adj₁.comp adj₂) adj d).naturality (L₂.map φ₁ ≫ φ₂)
  have hu := congrArg R₁.map (adj₂.unit.naturality φ₁)
  rw [R.map_comp, ← Category.assoc, ← h]
  simp only [Functor.id_map, Functor.map_comp, Functor.comp_map, Functor.comp_obj] at hu
  simp only [Adjunction.comp_unit_app, Category.assoc, Functor.comp_map, Functor.comp_obj] at hn ⊢
  rw [← hn]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hu]

/-- The unit of a composite: `𝒪_X ⟶ R(f ∘ b)_*𝒪_Z` is the composite of `𝒪_X ⟶ Rf_*𝒪_Y`, of `Rf_*`
of `𝒪_Y ⟶ Rb_*𝒪_Z`, and of the canonical isomorphism `Rf_* Rb_* ≅ R(f ∘ b)_*`. -/
theorem structureUnit_comp (b : Z ⟶ Y) (f : Y ⟶ X) :
    structureUnit (b ≫ f) = structureUnit f ≫ (push f).map (structureUnit b) ≫
      (BaseChange.canonicalPushComp b f).inv.app (structureObj Z) := by
  have h : (BaseChange.pullComp B S hS b f).hom.app (structureObj X) ≫
      (pull b).map (pullStructureIso f).hom ≫ (pullStructureIso b).hom =
        (pullStructureIso (b ≫ f)).hom := by
    rw [BaseChange.pullComp_hom]
    exact (congrArg _ (smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp b f).symm).trans
      (Iso.inv_hom_id_app_assoc _ _ _)
  rw [← BaseChange.conjugateEquiv_pullComp_hom, structureUnit, ← h]
  exact unit_comp_map_eq_of_conjugateEquiv (pullPushAdj f) (pullPushAdj b) (pullPushAdj (b ≫ f))
    (BaseChange.pullComp B S hS b f).hom (pullStructureIso f).hom (pullStructureIso b).hom

/-- **Lemma 8.9** (`lem:unit-permanence`), (1): if `b : Z ⟶ Y` satisfies `𝒪_Y ≅ Rb_*𝒪_Z`, then
`f : Y ⟶ X` satisfies `𝒪_X ≅ Rf_*𝒪_Y` if and only if `f ∘ b` satisfies `𝒪_X ≅ R(f ∘ b)_*𝒪_Z`.

Source statement: "Let $b\colon Z \to Y$ be a proper morphism of Noetherian algebraic spaces such
that $\mathcal{O}_Y \cong \mathbf{R}b_\ast\mathcal{O}_Z$. Then $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ if, and only if, $f \circ b$ satisfies
$\mathcal{O}_X \cong \mathbf{R}(f \circ b)_\ast\mathcal{O}_Z$."

It is not needed that `f` and `b` are proper and that the algebraic spaces are Noetherian. -/
@[paper Lan26m "lem:unit-permanence-composite"]
theorem IsStructureUnitIso.comp_iff {b : Z ⟶ Y} (hb : IsStructureUnitIso b) (f : Y ⟶ X) :
    IsStructureUnitIso (b ≫ f) ↔ IsStructureUnitIso f := by
  have : IsIso (structureUnit b) := hb
  rw [IsStructureUnitIso, structureUnit_comp]
  exact isIso_comp_right_iff _ _

/-! ### Flat base change and descent -/

/-- The condition on the unit in terms of its cone. -/
private theorem isStructureUnitIso_iff_isZero_structureCone (f : Y ⟶ X) :
    IsStructureUnitIso f ↔ IsZero (structureCone f) :=
  (Triangle.isZero₃_iff_isIso₁ _ (structureConeTriangle_distinguished f)).symm

/-- The cone of the unit of a quasi-compact and quasi-separated morphism has quasi-coherent
cohomology sheaves. -/
private theorem dqc_structureCone {f : Y ⟶ X} (hf : IsProperHom f) : Dqc X (structureCone f) :=
  have : (Dqc X).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_dqc X
  (Dqc X).ext_of_isTriangulatedClosed₃ _ (structureConeTriangle_distinguished f)
    (Dqc_structureObj X) (BaseChange.dqc_push f (isQuasiCompact_of_isProper hf)
      (isQuasiSeparated_of_isProper hf) _ (Dqc_structureObj Y))

variable {f : Y ⟶ X} {c : X' ⟶ X} {f' : Y' ⟶ X'} {c' : Y' ⟶ Y}

/-- For a cartesian square with `f` proper and `c : X' ⟶ X` flat, `Lc^*` of a cone of the unit of
`f` is a cone of the unit of the base change `f'`. -/
private theorem nonempty_pull_structureCone_iso_of_isFlatHom (sq : IsPullback c' f' f c)
    (hf : IsProperHom f) (hc : IsFlatHom c) :
    Nonempty ((pull c).obj (structureCone f) ≅ structureCone f') :=
  nonempty_pull_structureCone_iso sq (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf) (torIndependent_of_isFlat_left c f hc).symm

/-- **Lemma 8.9** (`lem:unit-permanence`), (2), the first assertion: for a cartesian square with `f`
proper and `c : X' ⟶ X` flat, if `f` satisfies `𝒪_X ≅ Rf_*𝒪_Y`, then the base change `f'` satisfies
`𝒪_{X'} ≅ Rf'_*𝒪_{Y'}`.

Source statement: "Let $c\colon X^\prime \to X$ be a flat morphism of Noetherian algebraic spaces.
Denote by $f^\prime\colon Y \times_X X^\prime \to X^\prime$ the base change of $f$ along $c$. If $f$
satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$, then $f^\prime$ satisfies
$\mathcal{O}_{X^\prime} \cong \mathbf{R}(f^\prime)_\ast\mathcal{O}_{Y \times_X X^\prime}$."

It is not needed that the algebraic spaces are Noetherian. -/
@[paper Lan26m "lem:unit-permanence-flat" "(base change)"]
theorem IsStructureUnitIso.of_isPullback (sq : IsPullback c' f' f c) (hf : IsProperHom f)
    (hc : IsFlatHom c) (h : IsStructureUnitIso f) : IsStructureUnitIso f' := by
  obtain ⟨e⟩ := nonempty_pull_structureCone_iso_of_isFlatHom sq hf hc
  rw [isStructureUnitIso_iff_isZero_structureCone] at h ⊢
  exact ((pull c).map_isZero h).of_iso e.symm

/-- **Lemma 8.9** (`lem:unit-permanence`), (2), the converses: for a cartesian square with `f`
proper and `c : X' ⟶ X` flat and surjective, `f` satisfies `𝒪_X ≅ Rf_*𝒪_Y` if and only if the base
change `f'` satisfies `𝒪_{X'} ≅ Rf'_*𝒪_{Y'}`.

Source statement: "If $c$ is surjective and \'{e}tale, then the converse holds. If $c$ is the
morphism $\operatorname{Spec}(B^\prime) \to \operatorname{Spec}(B)$ induced by a faithfully flat
ring homomorphism $B \to B^\prime$, then the converse also holds."

Both are flat and surjective morphisms.  It is not needed that the algebraic spaces are
Noetherian. -/
@[paper Lan26m "lem:unit-permanence-flat" "(converses)"]
theorem isStructureUnitIso_iff_of_isPullback_of_isSurjective (sq : IsPullback c' f' f c)
    (hf : IsProperHom f) (hc : IsFlatHom c) (hs : Space.IsSurjective B S hS c.hom) :
    IsStructureUnitIso f' ↔ IsStructureUnitIso f := by
  refine ⟨fun h ↦ ?_, .of_isPullback sq hf hc⟩
  obtain ⟨e⟩ := nonempty_pull_structureCone_iso_of_isFlatHom sq hf hc
  rw [isStructureUnitIso_iff_isZero_structureCone] at h ⊢
  exact isZero_of_isZero_pull_of_isFlat_of_isSurjective c hc hs _ (dqc_structureCone hf)
    (h.of_iso e)

/-! ### The local rings of a scheme -/

/-- For a geometric point `x` of a scheme `T` over the point `p`, the canonical morphism
`Spec 𝒪_{T,x} ⟶ T` from the spectrum of the étale local ring factors through the spectrum of the
local ring of `T` at `p`. -/
private theorem exists_strictHenselizationSpaceHom_eq_comp_stalkHom {T : BigFppfOver B S hS}
    (x : GeometricPoint B S hS (yonedaSpace B S hS T).1) :
    ∃ g : strictHenselizationSpace (yonedaSpace B S hS T) x ⟶ _,
      strictHenselizationSpaceHom _ x = g ≫ stalkHom T (pointsEquivScheme B S hS T x.image) := by
  let p := pointsEquivScheme B S hS T x.image
  obtain ⟨φ, e, j, -, -, hj, h⟩ := exists_isHenselization_strictHenselizationSpaceHom_eq
    (a := 𝟙 (yonedaSpace B S hS T)) (isEtale_id B S hS _) (u := p) x (by simp [p])
    (SeparableClosure (IsLocalRing.ResidueField
      (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk p)))
  let t := Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ))
  let j' : strictHenselizationObj (yonedaSpace B S hS T).2 x ⟶ stalkObject T p :=
    siteHomMk B S hS t (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ B.inclusion.map T.hom) hj.symm)).trans (congrArg B.inclusion.map (Over.w j)))
  have hj' : j' ≫ stalkObjectHom T p = j :=
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ hj.symm)
  refine ⟨ObjectProperty.homMk (yoneda.map j'), h.trans ?_⟩
  rw [← hj', Category.comp_id]
  exact ObjectProperty.hom_ext _ (yoneda.map_comp _ _)

/-- An object of `D_qc` of a scheme is zero if its pullbacks to the spectra of the local rings are:
the canonical morphisms from the spectra of the étale local rings factor through them. -/
private theorem isZero_of_forall_isZero_pull_stalkHom {T : BigFppfOver B S hS}
    {E : D B S hS (yonedaSpace B S hS T)} (hE : Dqc _ E)
    (h : ∀ p, IsZero ((pull (stalkHom T p)).obj E)) : IsZero E := by
  refine Openness.isZero_of_supp_eq_empty (Set.subset_empty_iff.1 ?_)
  refine ((supp_subset_tfae hE ∅).out 1 4).2 fun x _ ↦ ?_
  obtain ⟨g, hg⟩ := exists_strictHenselizationSpaceHom_eq_comp_stalkHom x
  rw [hg]
  exact (isZero_pull_obj g (h _)).of_iso ((BaseChange.pullComp B S hS g _).app E)

/-- **Lemma 8.9** (`lem:unit-permanence`), (3): a proper morphism `f : Y ⟶ X` to a scheme satisfies
`𝒪_X ≅ Rf_*𝒪_Y` if and only if for every point `p` of `X` the projection
`Y ×_X Spec 𝒪_{X,p} ⟶ Spec 𝒪_{X,p}` satisfies the same condition.

Source statement: "Suppose that $X$ is a scheme. Then $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ if, and only if, for every $x \in X$, the unit
of the projection
$Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$ is an
isomorphism."

It is not needed that `X` and `Y` are Noetherian. -/
@[paper Lan26m "lem:unit-permanence-points"]
theorem isStructureUnitIso_iff_forall_stalkHom {T : BigFppfOver B S hS}
    (f : Y ⟶ yonedaSpace B S hS T) (hf : IsProperHom f) :
    IsStructureUnitIso f ↔ ∀ p : (BigFppfOver.toScheme B S hS).obj T,
      IsStructureUnitIso (pullback.snd f (stalkHom T p)) := by
  refine ⟨fun h p ↦ h.of_isPullback (.of_hasPullback _ _) hf (isFlat_stalkHom T p), fun h ↦ ?_⟩
  rw [isStructureUnitIso_iff_isZero_structureCone]
  refine isZero_of_forall_isZero_pull_stalkHom (dqc_structureCone hf) fun p ↦ ?_
  obtain ⟨e⟩ := nonempty_pull_structureCone_iso_of_isFlatHom
    (.of_hasPullback f (stalkHom T p)) hf (isFlat_stalkHom T p)
  exact ((isStructureUnitIso_iff_isZero_structureCone _).1 (h p)).of_iso e

/-! ### Normal schemes over a local ring -/

variable {T V : BigFppfOver B S hS}

/-- Let `h : V ⟶ T` be a morphism from a Noetherian to an affine scheme that satisfies
`𝒪_T ≅ Rh_*𝒪_V`.  Then `Γ(T, 𝒪_T) ⟶ Γ(V, 𝒪_V)` is bijective. -/
theorem IsStructureUnitIso.bijective_appTop (h : V ⟶ T)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V)]
    (hu : IsStructureUnitIso (schemeSpaceMap h)) :
    Function.Bijective ((BigFppfOver.toScheme B S hS).map h).appTop.hom := by
  have hb := (isIso_structureMap_iff_bijective_globalFunctionsOfMap (schemeSpaceMap h)
    (isQuasiCompact_yoneda_map_of_compactSpace B S hS h inferInstance inferInstance)
    ((isQuasiSeparated_yoneda_map_iff B S hS h).2 inferInstance)).1
      ((isStructureUnitIso_iff _).1 hu).1
  have e (r) : ((BigFppfOver.toScheme B S hS).map h).appTop.hom r =
      reprGlobalFunctionsEquiv B S hS V (globalFunctionsOfMap (schemeSpaceMap h) r) := by
    have h₁ := reprGlobalFunctionsRestriction_naturality B S hS h
      ((reprGlobalFunctionsEquiv B S hS T).symm r)
    have h₂ := congrArg (fun k ↦ k r)
      (pullbackToGlobalFunctions_eq B S hS (schemeSpace V) T (schemeSpaceMap h))
    exact ((congrArg _ ((reprGlobalFunctionsEquiv B S hS T).apply_symm_apply r)).symm.trans
      h₁.symm).trans (congrArg (reprGlobalFunctionsEquiv B S hS V) h₂).symm
  exact (funext e : ⇑((BigFppfOver.toScheme B S hS).map h).appTop.hom = _) ▸
    (reprGlobalFunctionsEquiv B S hS V).bijective.comp hb

/-- **Lemma 8.9** (`lem:unit-permanence`), (4): let `h : V ⟶ T` be a morphism from a Noetherian
normal scheme to the spectrum of a local ring `R = Γ(T, 𝒪_T)` that satisfies `𝒪_T ≅ Rh_*𝒪_V`.  Then
`V` is integral and `R` is a normal domain.

Source statement: "Suppose that $X = \operatorname{Spec}(R)$ for a local ring $R$. Moreover, suppose
that $Y$ is a normal scheme and that $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Then $Y$ is integral and $R$ is a normal
domain."

It is not needed that `f` is proper and that `X` is Noetherian. -/
@[paper Lan26m "lem:unit-permanence-normal"]
theorem IsStructureUnitIso.isIntegral_and_isIntegrallyClosed (h : V ⟶ T)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj V)]
    (hu : IsStructureUnitIso (schemeSpaceMap h)) :
    IsIntegral ((BigFppfOver.toScheme B S hS).obj V) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsIntegrallyClosed Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) := by
  let e := RingEquiv.ofBijective _ (hu.bijective_appTop h)
  have : IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) := e.isLocalRing
  have := Scheme.isIntegral_of_isNormal_of_isLocalRing_globalSections
    ((BigFppfOver.toScheme B S hS).obj V)
  have hn := normal_globalSections ((BigFppfOver.toScheme B S hS).obj V)
  exact ⟨this, e.toMulEquiv.isDomain _, hn.of_equiv e.symm⟩

end DCAG.DirectImageLocalization
