/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraFunctorial
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.ScalarMultiplication
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AdicFiniteAlgebraization.ClosedImmersionBaseChangeIdentification
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionBaseChangeIdealQuotient
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre

/-!
# Factorization through a closed subscheme of an affine base

Let `q : W ⟶ Spec A` be a morphism from an algebraic space to an affine scheme, let `J ⊆ A` be an
ideal, and let `ι : Spec (A / J) ⟶ Spec A` be the closed immersion.  The morphism `q` factors
through `ι` if and only if `J 𝒪_W = 0`, and the closed subspace `W ×_{Spec A} Spec (A / J)` of `W`
is defined by the ideal `J 𝒪_W`.

For a morphism `h : V ⟶ W` the ideal `J 𝒪_W` lies in the kernel of `h♯ : 𝒪_W ⟶ h_*𝒪_V` if and only
if `A ⟶ Γ(V, 𝒪_V)` maps `J` to zero.

## Main results

* `DCAG.DirectImageLocalization.baseIdealSheaf_eq_bot_iff`: `J 𝒪_W = 0` if and only if the
  ring map `A ⟶ Γ(W, 𝒪_W)` maps `J` to zero.
* `DCAG.DirectImageLocalization.exists_comp_specQuotientHom_iff`: `q` factors through `ι` if
  and only if `A ⟶ Γ(W, 𝒪_W)` maps `J` to zero.
* `DCAG.DirectImageLocalization.existsUnique_comp_specQuotientHom_eq`: the induced morphism,
  its properness and its map on points.
* `DCAG.DirectImageLocalization.isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq`: the
  closed subspace `W ×_{Spec A} Spec (A / J)` of `W`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 6.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MB, 042R, 04CH, 04NX, 04CD and 03H4.

## Tags

closed immersion, ideal sheaf, affine scheme, proper morphism, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS}

/-! ### The ideal `J 𝒪_W` -/

/-- A section of the zero submodule is zero. -/
private theorem eq_zero_of_mem_bot {C : Type*} [Category* C] {K : GrothendieckTopology C}
    {R : Sheaf K RingCat.{u}} (M : SheafOfModules.{u} R) (V : Cᵒᵖ) {s : M.val.obj V}
    (hs : s ∈ (⊥ : M.Submodule).obj V) : s = 0 :=
  (SheafOfModules.Submodule.mem_ker (𝟙 M) V s).1
    ((bot_le : (⊥ : M.Submodule) ≤ SheafOfModules.Submodule.ker (𝟙 M)) V hs)

/-- The ideal `J 𝒪_W` vanishes if and only if the ring map `A ⟶ Γ(W, 𝒪_W)` maps `J` to zero. -/
theorem baseIdealSheaf_eq_bot_iff (q : W ⟶ schemeSpace U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf q J = ⊥ ↔ J ≤ RingHom.ker (globalFunctionsOfMap q) := by
  refine ⟨fun h a ha ↦ Subtype.ext (funext fun A ↦ ?_), fun h ↦ ?_⟩
  · have h1 := map_le_ringHomIdealSheaf_obj (hX := W.2) (φ := globalFunctionsOfMap q) J A.unop
      (Ideal.mem_map_of_mem _ ha)
    exact eq_zero_of_mem_bot _ A ((congrArg (fun N ↦ _ ∈ N.obj A) h).mp h1)
  · refine structureSubmodule_ext_of_forall_isAffine B S hS W _ _ fun A hA ↦ ?_
    refine (ringHomIdealSheaf_obj_of_isAffine (φ := globalFunctionsOfMap q) J A hA).trans
      (le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_) fun x hx ↦ ?_)
    · exact (congrArg (· ∈ _) (congrArg (fun s ↦ s.val (op A)) (h ha))).mpr
        (zero_mem ((⊥ : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule).obj (op A)))
    · exact (congrArg (· ∈ _) (eq_zero_of_mem_bot _ (op A) hx)).mpr (Submodule.zero_mem _)

/-- If `A ⟶ Γ(V, 𝒪_V)` maps `J` to zero, then `J 𝒪_W` lies in the kernel of
`h♯ : 𝒪_W ⟶ h_*𝒪_V`. -/
private theorem baseIdealSheaf_le_of_le_ker (q : W ⟶ schemeSpace U) (h : V ⟶ W)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hJ : J ≤ RingHom.ker (globalFunctionsOfMap (h ≫ q))) :
    baseIdealSheaf q J ≤ kernelIdealSheaf B S hS h := by
  refine structureSubmodule_le_of_forall_isAffine B S hS W _ _ fun A hA ↦ ?_
  refine (ringHomIdealSheaf_obj_of_isAffine (φ := globalFunctionsOfMap q) J A hA).le.trans
    (Ideal.map_le_iff_le_comap.2 fun a ha ↦ (mem_ker_structureSharp_iff B S hS h A _).2 fun j ↦ ?_)
  have e : chartBaseChangeMap B S hS h A j ≫ chartToBaseOfMap q A =
      chartToBaseOfMap (h ≫ q) j.right.unop := by
    refine yoneda.map_injective ?_
    rw [Functor.map_comp, yoneda_map_chartToBaseOfMap, yoneda_map_chartToBaseOfMap]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.hom)
      (chartDiagramOfIndex B S hS h A j).comm.symm).trans (Category.assoc _ _ _)))
  have h0 := congrArg (fun s ↦ s.val j.right) (hJ ha)
  change (Scheme.Γ.map ((toScheme B S hS).map (chartToBaseOfMap (h ≫ q) j.right.unop)).op).hom a =
    0 at h0
  rw [← e, Functor.map_comp, op_comp, Functor.map_comp] at h0
  exact h0

/-- If `J 𝒪_W` lies in the kernel of `h♯`, then the elements of `J` restrict to zero on every
scheme over `V`. -/
private theorem appTop_eq_zero_of_baseIdealSheaf_le (q : W ⟶ schemeSpace U) (h : V ⟶ W)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (hJ : baseIdealSheaf q J ≤ kernelIdealSheaf B S hS h)
    {T : BigFppfOver B S hS} (y : yoneda.obj T ⟶ V.1) (g : T ⟶ U)
    (hg : yoneda.map g = y ≫ h.hom ≫ q.hom) {a : Γ((toScheme B S hS).obj U, ⊤)} (ha : a ∈ J) :
    ((toScheme B S hS).map g).appTop.hom a = 0 := by
  obtain ⟨T', P, t, p, r, ht, sq, _, _⟩ := exists_isPullback_etale_surjective_atlas B S hS W
    (y ≫ h.hom)
  let C : SmallEtale B S hS W.1 := ⟨CostructuredArrow.mk t, ht⟩
  have h1 := kernelIdealSheaf_le_ker_of_lift B S hS h C r (yoneda.map p ≫ y)
    (sq.w.trans (Category.assoc _ _ _).symm) (hJ _ (map_le_ringHomIdealSheaf_obj (hX := W.2)
      (φ := globalFunctionsOfMap q) J C (Ideal.mem_map_of_mem _ ha)))
  have e : r ≫ chartToBaseOfMap q C = p ≫ g := by
    refine yoneda.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, yoneda_map_chartToBaseOfMap, hg]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.hom) sq.w).trans
      ((Category.assoc _ _ _).trans (congrArg (yoneda.map p ≫ ·) (Category.assoc _ _ _))))
  refine Scheme.Hom.appTop_injective_of_flat_of_surjective ((toScheme B S hS).map p) ?_
  refine Eq.trans ?_ (h1.trans (map_zero _).symm)
  change (((toScheme B S hS).map g).appTop ≫ ((toScheme B S hS).map p).appTop).hom a =
    (((toScheme B S hS).map (chartToBaseOfMap q C)).appTop ≫ ((toScheme B S hS).map r).appTop).hom a
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Functor.map_comp, ← Functor.map_comp, e]

/-- If `J 𝒪_W` lies in the kernel of `h♯`, then `A ⟶ Γ(V, 𝒪_V)` maps `J` to zero. -/
private theorem le_ker_of_baseIdealSheaf_le (q : W ⟶ schemeSpace U) (h : V ⟶ W)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hJ : baseIdealSheaf q J ≤ kernelIdealSheaf B S hS h) :
    J ≤ RingHom.ker (globalFunctionsOfMap (h ≫ q)) :=
  fun _ ha ↦ Subtype.ext (funext fun A ↦ appTop_eq_zero_of_baseIdealSheaf_le q h J hJ
    A.unop.1.hom (chartToBaseOfMap (h ≫ q) A.unop) (yoneda_map_chartToBaseOfMap (h ≫ q) A.unop) ha)

/-- For morphisms `h : V ⟶ W` and `q : W ⟶ Spec A` with composite `r`, the ideal `J 𝒪_W` lies in the
kernel of `h♯ : 𝒪_W ⟶ h_*𝒪_V` if and only if the ring map `A ⟶ Γ(V, 𝒪_V)` of `r` maps `J` to
zero. -/
theorem baseIdealSheaf_le_kernelIdealSheaf_iff (q : W ⟶ schemeSpace U) (h : V ⟶ W)
    {r : V ⟶ schemeSpace U} (hr : h ≫ q = r) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf q J ≤ kernelIdealSheaf B S hS h ↔ J ≤ RingHom.ker (globalFunctionsOfMap r) := by
  subst hr
  exact ⟨le_ker_of_baseIdealSheaf_le q h J, baseIdealSheaf_le_of_le_ker q h J⟩

/-- A morphism `q : W ⟶ Spec A` factors through a closed immersion `i` with ideal `J 𝒪_{Spec A}` if
and only if `A ⟶ Γ(W, 𝒪_W)` maps `J` to zero (Stacks 03MB, AxiomMath's
`exists_comp_eq_of_kernelIdealSheaf_le`). -/
theorem exists_comp_eq_iff_of_kernelIdealSheaf_eq {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    (i : V ⟶ schemeSpace U) (hi : IsClosedImmersion B S hS i.hom)
    (hJ : kernelIdealSheaf B S hS i = baseIdealSheaf (𝟙 (schemeSpace U)) J)
    (q : W ⟶ schemeSpace U) :
    (∃ q' : W ⟶ V, q' ≫ i = q) ↔ J ≤ RingHom.ker (globalFunctionsOfMap q) := by
  refine Iff.trans ⟨?_, fun h ↦ exists_comp_eq_of_kernelIdealSheaf_le B S hS i hi q (hJ.le.trans h)⟩
    (baseIdealSheaf_le_kernelIdealSheaf_iff (𝟙 (schemeSpace U)) q (Category.comp_id q) J)
  rintro ⟨q', rfl⟩
  exact hJ.ge.trans (kernelIdealSheaf_le_comp B S hS q' i q' i rfl)

/-- The base change along `q : W ⟶ Spec A` of a closed immersion with ideal `J 𝒪_{Spec A}` has the
ideal `J 𝒪_W`: a morphism to `W` factors through this base change if and only if it factors through
the closed subspace defined by `J 𝒪_W`. -/
theorem kernelIdealSheaf_eq_baseIdealSheaf_of_isPullback {X Y : AlgebraicSpaces B S hS}
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)} {i : X ⟶ schemeSpace U}
    (hi : IsClosedImmersion B S hS i.hom)
    (hJ : kernelIdealSheaf B S hS i = baseIdealSheaf (𝟙 (schemeSpace U)) J) {q : W ⟶ schemeSpace U}
    {j : Y ⟶ W} {p : Y ⟶ X} (sq : IsPullback j p q i) :
    kernelIdealSheaf B S hS j = baseIdealSheaf q J := by
  obtain ⟨C, hC⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS W
    (baseIdealSheaf q J) (isQuasicoherentOnSite_ringHomIdealSheaf J)
  let c : (⟨C.1.toFunctor, C.2.1⟩ : AlgebraicSpaces B S hS) ⟶ W := ObjectProperty.homMk C.1.ι
  have hc : kernelIdealSheaf B S hS c = baseIdealSheaf q J := hC
  refine le_antisymm ?_ ((baseIdealSheaf_le_kernelIdealSheaf_iff q j rfl J).2
    ((exists_comp_eq_iff_of_kernelIdealSheaf_eq i hi hJ _).1 ⟨p, sq.w.symm⟩))
  obtain ⟨g, hg⟩ := (exists_comp_eq_iff_of_kernelIdealSheaf_eq i hi hJ (c ≫ q)).2
    ((baseIdealSheaf_le_kernelIdealSheaf_iff q c rfl J).1 hc.ge)
  rw [← hc, ← sq.lift_fst c g hg.symm]
  exact kernelIdealSheaf_le_comp B S hS _ j _ j rfl

/-! ### The closed immersion `Spec (A / J) ⟶ Spec A` -/

variable [IsAffine ((toScheme B S hS).obj U)]

/-- The morphism `Spec (A / J) ⟶ Spec A` is a closed immersion. -/
theorem isClosedImmersion_specQuotientHom (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosedImmersion B S hS (specQuotientHom J).hom :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsClosedImmersion.{u}) (specQuotientSiteHom B S hS U J)).2 inferInstance

/-- The ideal of the closed immersion `Spec (A / J) ⟶ Spec A` is `J 𝒪_{Spec A}`. -/
theorem kernelIdealSheaf_specQuotientHom (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    kernelIdealSheaf B S hS (specQuotientHom J) = baseIdealSheaf (𝟙 (schemeSpace U)) J := by
  have : IsAffine ((toScheme B S hS).obj (specQuotientOverSite B S hS U J)) :=
    inferInstanceAs (IsAffine (Spec _))
  refine structureSubmodule_ext_of_forall_isAffine B S hS _ _ _ fun A hA ↦ ?_
  have : IsAffine ((toScheme B S hS).obj A.1.left) := hA
  refine (ker_structureSharp_obj_of_isAffine_of_isPullback B S hS (𝟙 _) _ _ (𝟙 _)
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩)
    (IsClosedImmersion.isAffine_surjective_of_isAffine _).2 A).trans (Eq.trans ?_
      (ringHomIdealSheaf_obj_of_isAffine (φ := globalFunctionsOfMap (𝟙 _)) J A hA).symm)
  rw [siteMapKer, ker_appTop_specQuotientSiteHom]
  rfl

attribute [local instance] pointTopology in
/-- The image of `Spec (A / J) ⟶ Spec A` on points is `V(J)`. -/
theorem range_ptsMap_specQuotientHom (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    Set.range (ptsMap (specQuotientHom J)) = Affine.zeroLocusPoints U J := by
  let e := (toScheme B S hS).obj U |>.isoSpec
  have hr : Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) =
      PrimeSpectrum.zeroLocus (J : Set Γ((toScheme B S hS).obj U, ⊤)) := by
    refine (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans ?_
    exact congrArg (fun I : Ideal Γ((toScheme B S hS).obj U, ⊤) ↦
      PrimeSpectrum.zeroLocus (I : Set Γ((toScheme B S hS).obj U, ⊤))) Ideal.mk_ker
  have h (p) : e.hom (schemePointsHomeomorph B S hS U (ptsMap (specQuotientHom J) p)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) (schemePointsHomeomorph B S hS _ p) :=
    (congrArg e.hom (pointsToScheme_pointsMap B S hS (specQuotientSiteHom B S hS U J) p)).trans
      (Scheme.inv_hom_apply e _)
  ext x
  change _ ↔ e.hom (schemePointsHomeomorph B S hS U x) ∈ PrimeSpectrum.zeroLocus _
  rw [← hr]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (h p).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := (schemePointsHomeomorph B S hS
      (specQuotientOverSite B S hS U J)).surjective y
    exact ⟨p, (schemePointsHomeomorph B S hS U).injective
      (e.hom.homeomorph.injective ((h p).trans hy))⟩

/-! ### The morphism induced by `q` -/

/-- A morphism `q : W ⟶ Spec A` factors through `Spec (A / J)` if and only if the ring map
`A ⟶ Γ(W, 𝒪_W)` maps `J` to zero. -/
theorem exists_comp_specQuotientHom_iff (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    (∃ q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q) ↔
      J ≤ RingHom.ker (globalFunctionsOfMap q) :=
  exists_comp_eq_iff_of_kernelIdealSheaf_eq (specQuotientHom J)
    (isClosedImmersion_specQuotientHom J) (kernelIdealSheaf_specQuotientHom J) q

/-- If `q` is proper and factors through `Spec (A / J)`, then the factor is proper. -/
theorem isProperHom_of_comp_specQuotientHom {q : W ⟶ Affine.space U}
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    {q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J)}
    (hq' : q' ≫ specQuotientHom J = q) (hq : IsProperHom q) : IsProperHom q' := by
  subst hq'
  exact isProper_of_comp_of_isSeparated B S hS W.2 (Affine.space _).2 (Affine.space U).2 q'.hom
    (specQuotientHom J).hom hq
    (isSeparated_of_isClosedImmersion B S hS _ (isClosedImmersion_specQuotientHom J))

/-- If `q` factors through `ι : Spec (A / J) ⟶ Spec A` as `ι ∘ q'`, then
`|q'|⁻¹(T) = |q|⁻¹(|ι|(T))`. -/
theorem preimage_ptsMap_of_comp_specQuotientHom {q : W ⟶ Affine.space U}
    {J : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    {q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J)}
    (hq' : q' ≫ specQuotientHom J = q)
    (T : Set (Pts (Affine.space (specQuotientOverSite B S hS U J)))) :
    ptsMap q' ⁻¹' T = ptsMap q ⁻¹' (ptsMap (specQuotientHom J) '' T) := by
  have hi := pointsMap_injective_of_isClosedImmersion B S hS _
    (isClosedImmersion_specQuotientHom J)
  have e : ptsMap q = ptsMap (specQuotientHom J) ∘ ptsMap q' := by
    subst hq'
    exact funext fun x ↦ BaseChange.ptsMap_comp_apply q' (specQuotientHom J) x
  rw [e, Set.preimage_comp, Set.preimage_image_eq _ hi]

/-- **Lemma 6.4 (1)** (`lem:ascent-factor-exists`): if the ring map `A ⟶ Γ(W, 𝒪_W)` maps `J` to
zero, then `q : W ⟶ Spec A` factors uniquely as `ι ∘ q'` through the closed immersion
`ι : Spec (A / J) ⟶ Spec A`; the morphism `q'` is proper if `q` is, and
`|q'|⁻¹(T) = |q|⁻¹(|ι|(T))` for every subset `T` of `Spec (A / J)`.

Source statement: "Let $A$ be a ring, $J \subseteq A$ be an ideal, and $q\colon W \to
\operatorname{Spec}(A)$ be a morphism of algebraic spaces. Denote by $\iota\colon
\operatorname{Spec}(A/J) \to \operatorname{Spec}(A)$ the closed immersion. Then the following hold:
(1) Suppose that $J\mathcal{O}_W = 0$, i.e. the ring map $A \to \Gamma(W,\mathcal{O}_W)$ maps $J$
to zero. Then there exists a unique morphism $q^\prime\colon W \to \operatorname{Spec}(A/J)$ with
$\iota \circ q^\prime = q$ (we call it the morphism induced by $q$). If $q$ is proper, then so is
$q^\prime$. Moreover, $|q^\prime|^{-1}(T) = |q|^{-1}(|\iota|(T))$ for every subset $T$ of
$\operatorname{Spec}(A/J)$."

The two forms of the hypothesis are equivalent by `baseIdealSheaf_eq_bot_iff`. -/
@[paper Lan26m "lem:ascent-factor-exists"]
theorem existsUnique_comp_specQuotientHom_eq (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (hJ : J ≤ RingHom.ker (globalFunctionsOfMap q)) :
    (∃! q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q) ∧
      ∀ q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q →
        (IsProperHom q → IsProperHom q') ∧
          ∀ T : Set (Pts (Affine.space (specQuotientOverSite B S hS U J))),
            ptsMap q' ⁻¹' T = ptsMap q ⁻¹' (ptsMap (specQuotientHom J) '' T) := by
  have hm : Mono (specQuotientHom J).hom :=
    mono_of_isClosedImmersion B S hS _ (isClosedImmersion_specQuotientHom J)
  obtain ⟨g, hg⟩ := (exists_comp_specQuotientHom_iff q J).2 hJ
  exact ⟨⟨g, hg, fun g' hg' ↦ ObjectProperty.hom_ext _ ((cancel_mono (specQuotientHom J).hom).1
    (congrArg (fun k ↦ k.hom) (hg'.trans hg.symm)))⟩, fun q' hq' ↦
      ⟨isProperHom_of_comp_specQuotientHom hq', preimage_ptsMap_of_comp_specQuotientHom hq'⟩⟩

/-! ### The closed subspace `W ×_{Spec A} Spec (A / J)` -/

/-- **Lemma 6.4 (2)** (`lem:ascent-factor-fibre`): the projection
`W ×_{Spec A} Spec (A / J) ⟶ W` is a closed immersion with ideal `J 𝒪_W`, and its image on points is
`|q|⁻¹(V(J))`.

Source statement: "Let $A$ be a ring, $J \subseteq A$ be an ideal, and $q\colon W \to
\operatorname{Spec}(A)$ be a morphism of algebraic spaces. Denote by $\iota\colon
\operatorname{Spec}(A/J) \to \operatorname{Spec}(A)$ the closed immersion. Then the following hold:
(2) The closed subspace $W \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A/J)$ of $W$ is the
closed subspace defined by the ideal $J\mathcal{O}_W$. Its underlying set is $|q|^{-1}(V(J))$."

The ideal `J 𝒪_W` is `baseIdealSheaf q J`, the submodule of `𝒪_W` generated by the local sections
`a s` with `a ∈ J` and `s` a local section of `𝒪_W`. -/
@[paper Lan26m "lem:ascent-factor-fibre"]
theorem isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosedImmersion B S hS (pullback.fst q (specQuotientHom J)).hom ∧
      kernelIdealSheaf B S hS (pullback.fst q (specQuotientHom J)) = baseIdealSheaf q J ∧
      Set.range (ptsMap (pullback.fst q (specQuotientHom J))) =
        ptsMap q ⁻¹' Affine.zeroLocusPoints U J := by
  have sq := IsPullback.of_hasPullback q (specQuotientHom J)
  refine ⟨isClosedImmersion_of_isPullback_schemeSpaceMap B S hS q _ _ _ sq inferInstance,
    kernelIdealSheaf_eq_baseIdealSheaf_of_isPullback (isClosedImmersion_specQuotientHom J)
      (kernelIdealSheaf_specQuotientHom J) sq, ?_⟩
  rw [← range_ptsMap_specQuotientHom, ← Set.image_univ, ← Set.image_univ]
  exact ((preimage_image_pointsMap_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq).flip Set.univ).trans
      (by rw [Set.preimage_univ])).symm

end DCAG.DirectImageLocalization
