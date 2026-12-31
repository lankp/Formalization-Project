/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalFunctor
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.OpenImmersion
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspacePoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Excision
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Isomorphism
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PointwiseAffine
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.RegularBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SquareGluing
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace

/-!
# Full faithfulness of `Φ^T_f` from the local rings of étale neighbourhoods

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` and `T` a
closed subset of `|X|`.  The functor `Φ^T_f` is fully faithful if it is so after base change to
every affine scheme that is étale over `X`; and for an affine scheme it is enough to know this for
the local rings at the points over `T` that are not regular.  If `X` is a scheme, its own local
rings suffice.  In all cases `Φ^T_f` has dense image, and it is an equivalence if the fibres of `f`
over the points of `T` have index `1`.

## Main results

* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_isEtale`:
  the criterion with affine schemes étale over `X`.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_isEtale_stalk`:
  the criterion with their local rings.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_stalk`:
  the criterion with the local rings of a scheme `X`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorems 4.15 and 4.16.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08GP.

## Tags

Verdier quotient, derived direct image, elementary distinguished square, regular local ring
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An elementary distinguished square `(U ⊆ W, V ⟶ W)` stays one if `V` is replaced by an
isomorphic functor. -/
theorem IsElementaryDistinguishedSquare.iso_comp {W V V' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hW : IsAlgebraicSpace B S hS W} {U : Subfunctor W} {f : V ⟶ W}
    (h : IsElementaryDistinguishedSquare B S hS hW U f) (e : V' ≅ V) :
    IsElementaryDistinguishedSquare B S hS hW U (e.hom ≫ f) where
  isAlgebraicSpace := isAlgebraicSpace_of_iso B S hS e.symm h.isAlgebraicSpace
  isOpenSubspace := h.isOpenSubspace
  isEtale := isEtale_comp B S hS (isEtale_of_isIso B S hS e.hom) h.isEtale
  isClosedComplement := h.isClosedComplement
  isIsoOverComplement := by
    have := h.isIsoOverComplement
    rw [NatTrans.isIso_iff_isIso_app] at this ⊢
    intro T
    have h₁ := (isIso_iff_bijective _).1 (this T)
    have h₂ := (isIso_iff_bijective (e.hom.app T)).1 inferInstance
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have := h₁.1 (a₁ := ⟨e.hom.app T x.1, x.2⟩) (a₂ := ⟨e.hom.app T y.1, y.2⟩) hxy
      exact Subtype.ext (h₂.1 (congrArg Subtype.val this))
    · obtain ⟨⟨v, hv⟩, rfl⟩ := h₁.2 z
      obtain ⟨v, rfl⟩ := h₂.2 v
      exact ⟨⟨v, hv⟩, rfl⟩

end AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform BigFppfOver

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-! ### Change of the source and of the base -/

/-- The functor `Φ^T_f` is defined and fully faithful, or not defined. -/
private def IsFF (f : Y ⟶ X) (T : Set (Pts X)) : Prop :=
  ∀ (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT : IsClosed T),
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful

private theorem isFF_congr {f : Y ⟶ X} {Y' : AlgebraicSpaces B S hS} {g : Y' ⟶ X} (e : Y' ≅ Y)
    (h : e.hom ≫ f = g) {T T' : Set (Pts X)} (hT : T' = T) : IsFF g T' ↔ IsFF f T := by
  subst hT h
  have hi (i : Y ≅ Y') : IsProperHom i.hom :=
    have : IsIso i.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map i.hom))
    Space.isProper_of_isIso B S hS i.hom.hom
  have hi' : IsProperHom e.hom :=
    have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
    Space.isProper_of_isIso B S hS e.hom.hom
  refine ⟨fun H hX hf hc ↦ ?_, fun H hX hg hc ↦ ?_⟩
  · have hg : IsProperHom (e.hom ≫ f) := isProper_comp' B S hS _ _ Y.2 X.2 hi' hf
    exact (full_and_faithful_quotientPush_congr hX hc e rfl hf hg).1 (H hX hg hc)
  · have hf : IsProperHom f := by
      have := isProper_comp' B S hS _ _ Y'.2 X.2 (hi e.symm) hg
      rwa [← ObjectProperty.FullSubcategory.comp_hom, Iso.symm_hom, Iso.inv_hom_id_assoc] at this
    exact (full_and_faithful_quotientPush_congr hX hc e rfl hf hg).2 (H hX hf hc)

/-- The maps on points of an isomorphism and of its inverse are inverse to each other. -/
private theorem ptsMap_hom_ptsMap_inv {X' : AlgebraicSpaces B S hS} (e : X' ≅ X) (x : Pts X) :
    ptsMap e.hom (ptsMap e.inv x) = x :=
  (BaseChange.ptsMap_comp_apply _ _ _).symm.trans <|
    (congrArg (fun g ↦ ptsMap g x) e.inv_hom_id).trans (congrFun (pointsMap_id B S hS X.1) x)

/-- The base change of `f` to `W'` in two steps `W' ⟶ W ⟶ X`. -/
private theorem isFF_pullback_snd_snd_iff {f : Y ⟶ X} {Z : Set (Pts X)}
    {W W' : AlgebraicSpaces B S hS} (a : W ⟶ X) (g : W' ⟶ W) :
    IsFF (pullback.snd (pullback.snd f a) g) (ptsMap g ⁻¹' (ptsMap a ⁻¹' Z)) ↔
      IsFF (pullback.snd f (g ≫ a)) (ptsMap (g ≫ a) ⁻¹' Z) :=
  isFF_congr (pullbackLeftPullbackSndIso f a g) (pullbackLeftPullbackSndIso_hom_snd f a g) <|
    Set.ext fun x ↦ (congrArg (· ∈ Z) (BaseChange.ptsMap_comp_apply g a x).symm).to_iff

/-- The case of an isomorphism `e : X' ≅ X` in Lemma 4.7: the square of the empty open subspace and
`e` is an elementary distinguished square. -/
private theorem isFF_of_pullback_snd_iso {f : Y ⟶ X} {Z : Set (Pts X)}
    {X' : AlgebraicSpaces B S hS} (e : X' ≅ X)
    (H : IsFF (pullback.snd f e.hom) (ptsMap e.hom ⁻¹' Z)) : IsFF f Z := by
  intro hX hf hZ
  have he : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
  have hsq := isElementaryDistinguishedSquare_of_isOpenImmersion
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 ∅ isOpen_empty) (j := e.hom)
      (isOpenImmersion_of_isIso B S hS e.hom.hom) <| Set.eq_univ_of_forall fun x ↦ .inr
        ⟨ptsMap e.inv x, ptsMap_hom_ptsMap_inv e x⟩
  have hX' : IsNoetherianSpace X' := BaseChange.isNoetherianSpace_of_isProperHom e.hom hX
    (Space.isProper_of_isIso B S hS e.hom.hom)
  have h := quotientPush_iff_quotientPush_pullback_snd hsq hf hX hX' hZ (by
    rw [edsComplementPoints, range_pointsMap_ι_openSubspaceOfPoints, Set.compl_empty]
    exact Set.subset_univ Z)
  have H' := H hX' (BaseChange.isProperHom_snd hf) (hZ.preimage (continuous_pointsMap B S hS _))
  exact ⟨h.1.2 H'.1, h.2.1.2 H'.2⟩

private theorem isFF_of_pullback_snd_id {f : Y ⟶ X} {Z : Set (Pts X)}
    (H : IsFF (pullback.snd f (𝟙 X)) (ptsMap (𝟙 X) ⁻¹' Z)) : IsFF f Z :=
  isFF_of_pullback_snd_iso (Iso.refl X) H

/-- The base change of `g` along the identity. -/
private theorem isFF_pullback_snd_of_eq_id {g : Y ⟶ X} {Z Z' : Set (Pts X)} {i : X ⟶ X}
    (hi : i = 𝟙 X) (hZ : Z' = Z) (H : IsFF g Z) : IsFF (pullback.snd g i) Z' := by
  subst hi
  exact (isFF_congr (asIso (pullback.fst g (𝟙 X)))
    (pullback.condition.trans (Category.comp_id _)) hZ).2 H

/-- The condition on `a : W' ⟶ X` depends on `W'` up to isomorphism only. -/
private theorem isFF_pullback_snd_of_iso {f : Y ⟶ X} {W W' : AlgebraicSpaces B S hS} (e : W ≅ W')
    {a : W' ⟶ X} {b : W ⟶ X} (hab : e.hom ≫ a = b) {Z : Set (Pts W')} {Z' : Set (Pts W)}
    (hZ : ptsMap e.hom ⁻¹' Z = Z') (H : IsFF (pullback.snd f a) Z) :
    IsFF (pullback.snd f b) Z' := by
  subst hab hZ
  refine (isFF_congr (pullbackLeftPullbackSndIso f a e.hom)
    (pullbackLeftPullbackSndIso_hom_snd f a e.hom) rfl).1 (isFF_of_pullback_snd_iso e.symm ?_)
  refine (isFF_congr (pullbackLeftPullbackSndIso (pullback.snd f a) e.hom e.inv)
    (pullbackLeftPullbackSndIso_hom_snd (pullback.snd f a) e.hom e.inv) rfl).2 ?_
  exact isFF_pullback_snd_of_eq_id e.inv_hom_id
    (Set.ext fun x ↦ (congrArg (· ∈ Z) (ptsMap_hom_ptsMap_inv e x)).to_iff) H

section Space

/-! ### Induction along elementary distinguished squares -/

variable {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
  {Z : Set (Pts X)} (hZ : IsClosed Z)

/-- The open subspace of an elementary distinguished square of a Noetherian space is Noetherian,
if it is quasi-compact. -/
private lemma isNoetherianSpace_edsOpen {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1} {g : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U g) (hW : IsNoetherianSpace W)
    (hU : IsQuasiCompactSpace B S hS U.toFunctor) : IsNoetherianSpace (edsOpen B S hS hsq) :=
  ⟨hU, isAbsolutelyQuasiSeparated_edsOpen B S hS hW.2.1,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (edsOpen B S hS hsq).2 W.2
      (edsOpenHom B S hS hsq).hom (isLocallyOfFiniteType_of_isEtale' B S hS _
        (isEtale_of_isOpenImmersion B S hS hsq.isOpenSubspace.2)) hW.2.2⟩

include hX h in
/-- If `Φ` is fully faithful after base change to every affine scheme étale over `X`, then
`Φ^Z_f` is fully faithful ([Lan26m, Theorem 4.15]).  The proof is an induction on the algebraic
spaces étale over `X` along elementary distinguished squares, AxiomMath's `qcqs_induction_on_self`
([Stacks, Tag 08GP]). -/
private theorem isFF_of_forall_isEtale (hf : IsProperHom f)
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((toScheme B S hS).obj W) → IsEtale B S hS a.hom →
        IsFF (pullback.snd f a) (ptsMap a ⁻¹' Z)) : IsFF f Z := by
  let P (W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (a : W ⟶ X.1) : Prop :=
    ∀ hW : IsAlgebraicSpace B S hS W, IsEtale B S hS a →
      IsFF (pullback.snd f (ObjectProperty.homMk a : (⟨W, hW⟩ : AlgebraicSpaces B S hS) ⟶ X))
        (ptsMap (ObjectProperty.homMk a : (⟨W, hW⟩ : AlgebraicSpaces B S hS) ⟶ X) ⁻¹' Z)
  have key : P X.1 (𝟙 X.1) := by
    refine qcqs_induction_on_self B S hS X hX.1 hX.2.1 P ?_ ?_
    · rintro ⟨V, hV⟩ ⟨T, hT, ⟨e⟩⟩ hW ha
      let e' : Affine.space T ≅ V.left := ObjectProperty.isoMk _ e.symm
      refine isFF_of_pullback_snd_iso e' ((isFF_pullback_snd_snd_iff _ e'.hom).2 (H T _ hT ?_))
      exact isEtale_comp B S hS (isEtale_of_isIso B S hS e.inv) ha
    · rintro W V U g hg hsq hWc hWs hUc ⟨T, hT, ⟨e⟩⟩ hPU hPV - hW ha hN hp hc
      let a : W.1.left ⟶ X := W.1.hom
      let j : Affine.space T ⟶ W.1.left := ObjectProperty.homMk (e.inv ≫ g)
      have hsq' : IsElementaryDistinguishedSquare B S hS W.1.left.2 U j.hom := hsq.iso_comp e.symm
      have hjV : j ≫ a = ObjectProperty.homMk (e.inv ≫ V.1.hom.hom) := by
        refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ?_)
        exact congrArg (e.inv ≫ ·) hg
      have hja : IsEtale B S hS (j ≫ a).hom := by
        rw [hjV]
        exact isEtale_comp B S hS (isEtale_of_isIso B S hS e.inv) V.2
      have hU := isNoetherianSpace_edsOpen hsq' hN hUc
      have hV : IsNoetherianSpace (Affine.space T) :=
        BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX T hT (j ≫ a) hja
      refine full_and_faithful_quotientPush_of_square hsq' hN hp
        (h.pullback_snd hf (isFlat_of_isEtale B S hS ha)) hc hU hV ?_ ?_
      · refine ((isFF_pullback_snd_snd_iff a (edsOpenHom B S hS hsq')).2 (hPU _ ?_) _ _ _).1
        exact isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hsq.isOpenSubspace.2) ha
      · exact (isFF_pullback_snd_snd_iff a j).2 (H T (j ≫ a) hT hja) _ _ _
  exact isFF_of_pullback_snd_id (key X.2 (isEtale_id B S hS _))

include h in
/-- If `Φ^Z_f` is fully faithful, then its image is dense, and it is an equivalence if the fibres
of `f` over the points of `Z` have index `1` ([Lan26m, Corollary 3.12]). -/
private theorem IsFF.hasRetractDenseImage_and_isEquivalence (H : IsFF f Z) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) := by
  obtain ⟨_, h₂⟩ := H hX hf hZ
  exact ⟨⟨‹_›, h₂, (isTriangulated_essImage_quotientPush_and_hasRetractDenseImage hX hf h hZ).2⟩,
    isEquivalence_quotientPush_of_forall_hasFibreIndexOne hX hf hZ⟩

include h in
/-- **Theorem 4.15** (`thm:spaces-induction`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` and `Z` a closed subset of `|X|`.  Suppose that for every
étale morphism `a : W ⟶ X` from an affine scheme the functor `Φ` of the projection `Y ×_X W ⟶ W` for
`|a|⁻¹(Z)` is fully faithful.  Then `Φ^Z_f` is fully faithful with dense image, and it is an
equivalence if the fibre of `f` over every point of `Z` has index `1`.

Source statement: "In [Setup 4.1], let $Z \subseteq |X|$ be closed. For an affine scheme $W$ with an
\'{e}tale morphism $a\colon W \to X$, denote by $p\colon Y \times_X W \to W$ the projection. Assume
that $\Phi^{|a|^{-1}(Z)}_p$ is fully faithful for every such $W$ and $a$. Then $\Phi^Z_f$ is fully
faithful with dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every
$x \in Z$, then $\Phi^Z_f$ is an equivalence." -/
@[paper Lan26m "thm:spaces-induction"]
theorem full_and_faithful_quotientPush_of_forall_isEtale
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ hW : IsNoetherianSpace (Affine.space W),
        (quotientPush (pullback.snd f a) hW (BaseChange.isProperHom_snd hf)
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Full ∧
        (quotientPush (pullback.snd f a) hW (BaseChange.isProperHom_snd hf)
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) :=
  (isFF_of_forall_isEtale hX h hf fun W a hW ha hN _ _ ↦
    H W a hW ha hN).hasRetractDenseImage_and_isEquivalence hX hf h hZ

/-! ### The criterion with local rings -/

/-- The first step of the proof of Theorem 4.16: over an affine scheme `W`, Theorem 4.13 and, at the
points with a regular local ring, Lemma 4.6. -/
private theorem isFF_of_forall_stalk {W : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj W)]
    {Q : AlgebraicSpaces B S hS} {p : Q ⟶ Affine.space W} (h : IsStructureUnitIso p)
    {T : Set (Pts (Affine.space W))}
    (H : ∀ w : (toScheme B S hS).obj W, (pointsEquivScheme B S hS W).symm w ∈ T →
      ¬ IsRegularLocalRing (((toScheme B S hS).obj W).presheaf.stalk w) →
        IsFF (pullback.snd p (stalkHom W w)) {stalkClosedPoint w}) : IsFF p T := by
  intro hW hp hT
  refine full_and_faithful_quotientPush_of_forall_quotientPushLocal hW hp h hT fun w hw ↦ ?_
  by_cases hr : IsRegularLocalRing (((toScheme B S hS).obj W).presheaf.stalk w)
  · have : IsRegularLocalRing Γ((toScheme B S hS).obj (stalkObject W w), ⊤) :=
      .of_ringEquiv (Scheme.ΓSpecIso (((toScheme B S hS).obj W).presheaf.stalk
        w)).symm.commRingCatIsoToRingEquiv
    have := isEquivalence_quotientPush_of_isRegularLocalRing (isNoetherianSpace_stalkObject hW w)
      (isProperHom_snd_and_isNoetherianSpace hp (isNoetherianSpace_stalkObject hW w)).1
        (h.pullback_snd_stalkHom hp w) (isClosed_stalkClosedPoint w)
    exact ⟨inferInstanceAs (Functor.Full (quotientPush _ _ _ _)),
      inferInstanceAs (Functor.Faithful (quotientPush _ _ _ _))⟩
  · exact H w hw hr _ _ _

include h in
/-- **Theorem 4.16 (1)** (`thm:pointwise-etale`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` and `T` a closed subset of `|X|`.  Suppose that for every
étale morphism `a : W ⟶ X` from an affine scheme and every point `w` of `W` over `T` such that
`𝒪_{W,w}` is not regular, the functor `Φ^{w}` of the projection `Y ×_X Spec 𝒪_{W,w} ⟶ Spec 𝒪_{W,w}`
is fully faithful.  Then `Φ^T_f` is fully faithful with dense image, and it is an equivalence if the
fibre of `f` over every point of `T` has index `1`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Below, a point of a scheme also
denotes the closed point of the spectrum of its local ring. Assume that one of the following
conditions holds: (1) For every affine scheme $W$, every \'{e}tale morphism $a\colon W \to X$, and
every point $w \in W$ with $|a|(w) \in T$ such that $\mathcal{O}_{W,w}$ is not regular,
$\Phi^{\{w\}}_p$ is fully faithful. Here $p\colon Y \times_X \operatorname{Spec}(\mathcal{O}_{W,w})
\to \operatorname{Spec}(\mathcal{O}_{W,w})$ is the projection. [...] Then $\Phi^T_f$ is fully
faithful with dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every
$x \in T$, then $\Phi^T_f$ is an equivalence." -/
@[paper Lan26m "thm:pointwise-etale"]
theorem full_and_faithful_quotientPush_of_forall_isEtale_stalk
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ w : (toScheme B S hS).obj W, ptsMap a ((pointsEquivScheme B S hS W).symm w) ∈ Z →
        ¬ IsRegularLocalRing (((toScheme B S hS).obj W).presheaf.stalk w) →
      ∀ hW : IsNoetherianSpace (Affine.space (stalkObject W w)),
        (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hW (BaseChange.isProperHom_snd hf)
          (isClosed_stalkClosedPoint w)).Full ∧
        (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hW (BaseChange.isProperHom_snd hf)
          (isClosed_stalkClosedPoint w)).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) := by
  refine (isFF_of_forall_isEtale hX h hf fun W a hW ha ↦
    isFF_of_forall_stalk (h.pullback_snd hf (isFlat_of_isEtale B S hS ha)) fun w hw hr ↦
      ?_).hasRetractDenseImage_and_isEquivalence hX hf h hZ
  exact (isFF_congr (pullbackLeftPullbackSndIso f a (stalkHom W w))
    (pullbackLeftPullbackSndIso_hom_snd f a (stalkHom W w)) rfl).2
      fun hN _ _ ↦ H W a hW ha w hw hr hN

end Space

/-! ### Schemes -/

/-- An open immersion `b : W' ⟶ X` with `|b|(|W'|) ⊆ |a|(|W|)` factors through the open immersion
`a : W ⟶ X` by an open immersion ([Stacks, Tag 03BZ]). -/
private theorem exists_comp_eq_of_range_subset {W W' : AlgebraicSpaces B S hS} {a : W ⟶ X}
    (ha : IsOpenImmersion B S hS a.hom) {b : W' ⟶ X} (hb : IsOpenImmersion B S hS b.hom)
    (h : Set.range (ptsMap b) ⊆ Set.range (ptsMap a)) :
    ∃ l : W' ⟶ W, IsOpenImmersion B S hS l.hom ∧ l ≫ a = b := by
  have hr := (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ ha).isOpen_range
  let m := openPointsSubspaceHom B S hS X _ hr
  have hm : IsOpenImmersion B S hS m.hom := Openness.isOpenImmersion_openPointsSubspaceHom _ hr
  have : Mono m.hom := mono_of_isOpenImmersion B S hS _ hm
  let i := Openness.openPointsSubspaceLift _ hr a subset_rfl
  have hi : i ≫ m = a := Openness.openPointsSubspaceLift_ι _ hr a subset_rfl
  have hi' : IsIso i.hom := isIso_of_isOpenImmersion_of_surjective_pointsMap B S hS _
    (isOpenImmersion_of_comp_mono B S hS i.hom m.hom
      ((congrArg (fun g : W ⟶ X ↦ IsOpenImmersion B S hS g.hom) hi).mpr ha)) fun x ↦ by
    have hx : ptsMap m x ∈ Set.range (ptsMap a) :=
      (Openness.range_ptsMap_openPointsSubspaceHom _ hr).subset ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hx
    refine ⟨w, (isOpenEmbedding_ptsMap_of_isOpenImmersion hm).injective ?_⟩
    exact (BaseChange.ptsMap_comp_apply i m w).symm.trans
      ((congrArg (fun g ↦ ptsMap g w) hi).trans hw)
  let e : W ≅ openPointsSubspace B S hS X _ hr := ObjectProperty.isoMk _ (asIso i.hom)
  let l := Openness.openPointsSubspaceLift _ hr b h
  have hl : l ≫ m = b := Openness.openPointsSubspaceLift_ι _ hr b h
  have he : e.inv ≫ a = m := (Iso.inv_comp_eq e).2 hi.symm
  have hla : (l ≫ e.inv) ≫ a = b := by rw [Category.assoc, he, hl]
  have : Mono a.hom := mono_of_isOpenImmersion B S hS _ ha
  exact ⟨l ≫ e.inv, isOpenImmersion_of_comp_mono B S hS _ a.hom
    ((congrArg (fun g : W' ⟶ X ↦ IsOpenImmersion B S hS g.hom) hla).mpr hb), hla⟩

/-- The condition on an open subspace of `X` depends on its points only. -/
private theorem isFF_of_range_eq {f : Y ⟶ X} {Z : Set (Pts X)} {W W' : AlgebraicSpaces B S hS}
    {a : W ⟶ X} (ha : IsOpenImmersion B S hS a.hom) {b : W' ⟶ X}
    (hb : IsOpenImmersion B S hS b.hom) (h : Set.range (ptsMap b) = Set.range (ptsMap a))
    (H : IsFF (pullback.snd f a) (ptsMap a ⁻¹' Z)) :
    IsFF (pullback.snd f b) (ptsMap b ⁻¹' Z) := by
  obtain ⟨l, hl, hla⟩ := exists_comp_eq_of_range_subset ha hb h.subset
  obtain ⟨k, -, hkb⟩ := exists_comp_eq_of_range_subset hb ha h.superset
  have : Mono a := (ObjectProperty.ι _).mono_of_mono_map (mono_of_isOpenImmersion B S hS _ ha)
  have : Mono b := (ObjectProperty.ι _).mono_of_mono_map (mono_of_isOpenImmersion B S hS _ hb)
  let e : W ≅ W' := ⟨k, l, by rw [← cancel_mono a, Category.assoc, hla, hkb, Category.id_comp],
    by rw [← cancel_mono b, Category.assoc, hkb, hla, Category.id_comp]⟩
  subst hkb
  exact isFF_of_pullback_snd_iso e ((isFF_pullback_snd_snd_iff b e.hom).2 H)

/-- Let `j : V ⟶ U` be an open immersion of schemes and `v` a point of `V`.  The spectra of the
local rings of `V` at `v` and of `U` at `j(v)` are isomorphic over `U`, compatibly with the closed
points. -/
private theorem exists_stalkObject_iso {U V : BigFppfOver B S hS} (j : V ⟶ U)
    [AlgebraicGeometry.IsOpenImmersion ((toScheme B S hS).map j)] (v : (toScheme B S hS).obj V) :
    ∃ e : Affine.space (stalkObject V v) ≅
        Affine.space (stalkObject U ((toScheme B S hS).map j v)),
      e.hom ≫ stalkHom U _ = stalkHom V v ≫ schemeSpaceMap j ∧
        ptsMap e.hom ⁻¹' {stalkClosedPoint ((toScheme B S hS).map j v)} = {stalkClosedPoint v} := by
  let J := (toScheme B S hS).map j
  have hv : Spec.map (J.stalkMap v) ≫ ((toScheme B S hS).obj U).fromSpecStalk (J v) =
      ((toScheme B S hS).obj V).fromSpecStalk v ≫ J := Scheme.SpecMap_stalkMap_fromSpecStalk J
  let g : stalkObject V v ⟶ stalkObject U (J v) := Over.homMk ⟨Spec.map (J.stalkMap v)⟩
    (InducedCategory.hom_ext ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.hom.hom) hv).trans ((Category.assoc _ _ _).trans
        (congrArg (((toScheme B S hS).obj V).fromSpecStalk v ≫ ·)
          (congrArg InducedCategory.Hom.hom (Over.w j)))))))
  have hg : g ≫ stalkObjectHom U (J v) = stalkObjectHom V v ≫ j :=
    Over.OverMorphism.ext (InducedCategory.hom_ext hv)
  have : IsIso g := by
    have : IsIso ((toScheme B S hS).map g) := inferInstanceAs (IsIso (Spec.map (J.stalkMap v)))
    exact isIso_of_reflects_iso g (toScheme B S hS)
  let e : Affine.space (stalkObject V v) ≅ Affine.space (stalkObject U (J v)) :=
    ObjectProperty.isoMk _ (yoneda.mapIso (asIso g))
  have he : ptsMap e.hom (stalkClosedPoint v) = stalkClosedPoint (J v) := by
    refine (Equiv.eq_symm_apply _).2 ((pointsToScheme_pointsMap_yoneda B S hS g _).trans ?_)
    rw [stalkClosedPoint]
    exact (congrArg ((toScheme B S hS).map g)
      (pointsToScheme_pointsEquivScheme_symm B S hS _ _)).trans
      (IsLocalRing.comap_closedPoint (J.stalkMap v).hom)
  refine ⟨e, ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map hg).trans (yoneda.map_comp _ _))), Set.ext fun x ↦ ?_⟩
  have hinj : Function.Injective (ptsMap e.hom) :=
    Function.LeftInverse.injective (g := ptsMap e.inv) (ptsMap_hom_ptsMap_inv e.symm)
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← he, hinj.eq_iff]

section Scheme

variable {U : BigFppfOver B S hS} {f : Y ⟶ Affine.space U}
  (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f) (h : IsStructureUnitIso f)
  {T : Set (Pts (Affine.space U))} (hT : IsClosed T)

/-- The points of an open subscheme. -/
private theorem range_ptsMap_opensObjectι (V : ((toScheme B S hS).obj U).Opens) :
    Set.range (ptsMap (schemeSpaceMap (openSiteObjectHom B S hS U V))) =
      pointsEquivScheme B S hS U ⁻¹' (V : Set ((toScheme B S hS).obj U)) :=
  Set.ext fun x ↦ (mem_range_pointsMap_yoneda_map_iff B S hS (openSiteObjectHom B S hS U V) x).trans
    (Set.ext_iff.1 V.range_ι _)

include hf h in
/-- If `Φ` is fully faithful over the local rings of the scheme `X` at the points of `T` that are
not regular, then it is so over an affine open subscheme `V`, whose local rings are local rings of
`X` ([Lan26m, Theorem 4.16], first step of the proof). -/
private theorem isFF_opensObjectι
    (H : ∀ x : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ¬ IsRegularLocalRing (((toScheme B S hS).obj U).presheaf.stalk x) →
        IsFF (pullback.snd f (stalkHom U x)) {stalkClosedPoint x})
    {V : ((toScheme B S hS).obj U).Opens} (hV : IsAffineOpen V) :
    IsFF (pullback.snd f (schemeSpaceMap (openSiteObjectHom B S hS U V)))
      (ptsMap (schemeSpaceMap (openSiteObjectHom B S hS U V)) ⁻¹' T) := by
  let j := openSiteObjectHom B S hS U V
  have hj : AlgebraicGeometry.IsOpenImmersion ((toScheme B S hS).map j) :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion V.ι)
  have : IsAffine ((toScheme B S hS).obj (openSiteObject B S hS U V)) := hV
  have hj' : IsOpenImmersion B S hS (schemeSpaceMap j).hom :=
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _ hj
  refine isFF_of_forall_stalk (W := openSiteObject B S hS U V) (h.pullback_snd hf
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hj'))) fun v hv hr ↦ ?_
  obtain ⟨e, he, he'⟩ := exists_stalkObject_iso j v
  refine (isFF_congr (pullbackLeftPullbackSndIso f (schemeSpaceMap j) (stalkHom _ v))
    (pullbackLeftPullbackSndIso_hom_snd f (schemeSpaceMap j) (stalkHom _ v)) rfl).2 ?_
  have hp : (pointsEquivScheme B S hS U).symm ((toScheme B S hS).map j v) =
      ptsMap (schemeSpaceMap j) ((pointsEquivScheme B S hS _).symm v) :=
    pointsEquivScheme_symm_map B S hS j v
  exact isFF_pullback_snd_of_iso e he he' <| H _ (hp ▸ hv) fun hr' ↦ hr (.of_ringEquiv
    (asIso (((toScheme B S hS).map j).stalkMap v)).commRingCatIsoToRingEquiv)

include hf h in
/-- The induction step of the proof of Theorem 4.16 (2): the elementary distinguished square of two
open subschemes `X'` and `V` and their union, with `V` affine. -/
private theorem isFF_of_range_eq_union {W W₁ : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj V)] {a : W ⟶ Affine.space U}
    (ha : IsOpenImmersion B S hS a.hom) {a₁ : W₁ ⟶ Affine.space U}
    (ha₁ : IsOpenImmersion B S hS a₁.hom) {b : Affine.space V ⟶ Affine.space U}
    (hb : IsOpenImmersion B S hS b.hom)
    (hr : Set.range (ptsMap a) = Set.range (ptsMap a₁) ∪ Set.range (ptsMap b))
    (H₁ : IsFF (pullback.snd f a₁) (ptsMap a₁ ⁻¹' T))
    (H₂ : IsFF (pullback.snd f b) (ptsMap b ⁻¹' T)) :
    IsFF (pullback.snd f a) (ptsMap a ⁻¹' T) := by
  intro hW hp hc
  obtain ⟨j, hj, rfl⟩ := exists_comp_eq_of_range_subset ha hb (Set.subset_union_right.trans hr.ge)
  obtain ⟨i, hi, rfl⟩ := exists_comp_eq_of_range_subset ha ha₁ (Set.subset_union_left.trans hr.ge)
  have hinj : Function.Injective (ptsMap a) :=
    (isOpenEmbedding_ptsMap_of_isOpenImmersion ha).injective
  have hio := (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hi).isOpen_range
  have hU := isOpenSubspace_openSubspaceOfPoints B S hS W.2 _ hio
  have hri := range_pointsMap_ι_openSubspaceOfPoints B S hS (Set.range (ptsMap i))
  have hsq := isElementaryDistinguishedSquare_of_isOpenImmersion hU hj <|
    Set.eq_univ_of_forall fun x ↦ by
      rw [hri]
      obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hr.subset ⟨x, rfl⟩
      · exact .inl ⟨y, hinj ((BaseChange.ptsMap_comp_apply i a y).symm.trans hy)⟩
      · exact .inr ⟨y, hinj ((BaseChange.ptsMap_comp_apply j a y).symm.trans hy)⟩
  let k := edsOpenHom B S hS hsq
  have hk : IsOpenImmersion B S hS k.hom := hU.2
  refine full_and_faithful_quotientPush_of_square hsq hW hp
    (h.pullback_snd hf (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS ha))) hc
      (isNoetherianSpace_of_isOpenImmersion hW k hk) (isNoetherianSpace_of_isOpenImmersion hW j hj)
        (((isFF_pullback_snd_snd_iff a k).2 (isFF_of_range_eq ha₁
          (isOpenImmersion_comp B S hS _ _ hk ha) ?_ H₁)) _ _ _).1
            (((isFF_pullback_snd_snd_iff a j).2 H₂) _ _ _)
  have hcomp {Q : AlgebraicSpaces B S hS} (c : Q ⟶ W) :
      Set.range (ptsMap (c ≫ a)) = ptsMap a '' Set.range (ptsMap c) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x ↦ BaseChange.ptsMap_comp_apply c a x)
  rw [hcomp, hcomp]
  exact congrArg _ hri

include hX hf h in
/-- If `Φ` is fully faithful over the local rings of the scheme `X` at the points of `T` that are
not regular, then `Φ^T_f` is fully faithful ([Lan26m, Theorem 4.16 (2)]), by induction on the
quasi-compact open subschemes of `X`. -/
private theorem isFF_of_forall_stalk_scheme
    (H : ∀ x : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ¬ IsRegularLocalRing (((toScheme B S hS).obj U).presheaf.stalk x) →
        IsFF (pullback.snd f (stalkHom U x)) {stalkClosedPoint x}) : IsFF f T := by
  let ι (V) := schemeSpaceMap (openSiteObjectHom B S hS U V)
  have hι (V) : IsOpenImmersion B S hS (ι V).hom :=
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
      (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι V)))
  have : CompactSpace ((toScheme B S hS).obj U) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hX.1
  have key : IsFF (pullback.snd f (ι ⊤)) (ptsMap (ι ⊤) ⁻¹' T) := by
    refine compact_open_induction_on (P := fun V ↦ IsFF (pullback.snd f (ι V)) (ptsMap (ι V) ⁻¹' T))
      ⊤ isCompact_univ (isFF_opensObjectι hf h H (isAffineOpen_bot _)) fun V₁ _ V H₁ ↦ ?_
    have : IsAffine ((toScheme B S hS).obj (openSiteObject B S hS U V.1)) := V.2
    refine isFF_of_range_eq_union hf h (hι _) (hι V₁) (hι V.1) ?_ H₁
      (isFF_opensObjectι hf h H V.2)
    exact (range_ptsMap_opensObjectι _).trans (congrArg₂ (· ∪ ·)
      (range_ptsMap_opensObjectι V₁) (range_ptsMap_opensObjectι V.1)).symm
  refine isFF_of_pullback_snd_id (isFF_of_range_eq (hι ⊤)
    (isOpenImmersion_of_isIso B S hS (𝟙 (Affine.space U).1)) ?_ key)
  rw [range_ptsMap_opensObjectι]
  exact Set.eq_univ_of_forall fun x ↦ ⟨x, congrFun (pointsMap_id B S hS (Affine.space U).1) x⟩

include h in
/-- **Theorem 4.16 (2)** (`thm:pointwise-zariski`): let `X` be a Noetherian scheme, `f : Y ⟶ X` a
proper morphism from an algebraic space with `𝒪_X ≅ Rf_*𝒪_Y` and `T` a closed subset of `X`.
Suppose that for every `x ∈ T` such that `𝒪_{X,x}` is not regular, the functor `Φ^{x}` of the
projection `Y ×_X Spec 𝒪_{X,x} ⟶ Spec 𝒪_{X,x}` is fully faithful.  Then `Φ^T_f` is fully faithful
with dense image, and it is an equivalence if the fibre of `f` over every point of `T` has index
`1`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Below, a point of a scheme also
denotes the closed point of the spectrum of its local ring. Assume that one of the following
conditions holds: [...] (2) The algebraic space $X$ is a scheme. Moreover, for every $x \in T$ such
that $\mathcal{O}_{X,x}$ is not regular, $\Phi^{\{x\}}_p$ is fully faithful. Here
$p\colon Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to
\operatorname{Spec}(\mathcal{O}_{X,x})$ is the projection. Then $\Phi^T_f$ is fully faithful with
dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in T$,
then $\Phi^T_f$ is an equivalence."

The scheme `X` is an object `U` of the site; `quotientPushLocal f hX hf x` is `Φ^{x}`. -/
@[paper Lan26m "thm:pointwise-zariski"]
theorem full_and_faithful_quotientPush_of_forall_stalk
    (H : ∀ x : (toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ¬ IsRegularLocalRing (((toScheme B S hS).obj U).presheaf.stalk x) →
        (quotientPushLocal f hX hf x).Full ∧ (quotientPushLocal f hX hf x).Faithful) :
    ((quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ∧
      (quotientPush f hX hf hT).HasRetractDenseImage) ∧
      ((∀ x ∈ T, HasFibreIndexOne f x) → (quotientPush f hX hf hT).IsEquivalence) :=
  (isFF_of_forall_stalk_scheme hX hf h fun x hx hr _ _ _ ↦
    H x hx hr).hasRetractDenseImage_and_isEquivalence hX hf h hT

end Scheme

end DCAG.DirectImageLocalization
