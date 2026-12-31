/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformImage.lean and
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/NagataInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.StrictTransform
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import SchemeTheory.Divisors.AdmissibleDominating
import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant

/-!
# Scheme-theoretic images and strict transforms

## Main results

* `AlgebraicGeometry.isIso_morphismRestrict_pullback_snd_preimage`: a base change of an isomorphism
  over an open is an isomorphism over its inverse image.
* `DCAG.Blowup.exists_iso_image_strictTransform_of_centre`: let `f : V ⟶ X ×_S Y` be quasi-compact
  with first component in the complement of a closed subscheme `Z` of `X`, and `X'` the blowup of
  `X` in `Z`. The scheme-theoretic image of a lift `V ⟶ X' ×_S Y` of `f` is the strict transform of
  the scheme-theoretic image of `f`.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0F3Y](https://stacks.math.columbia.edu/tag/0F3Y)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The second projection of an iterated fibre product is an isomorphism if and only if that of the
fibre product along the composite is. -/
private theorem isIso_pullback_snd_pullback_snd_iff {A T U Y : Scheme.{u}} (q : A ⟶ Y)
    (g : T ⟶ U) (h : U ⟶ Y) :
    IsIso (pullback.snd (pullback.snd q h) g) ↔ IsIso (pullback.snd q (g ≫ h)) := by
  rw [← isIso_comp_left_iff (pullbackLeftPullbackSndIso q h g).hom,
    pullbackLeftPullbackSndIso_hom_snd]

/-- If `q` is an isomorphism over the open `W`, then its base change is an isomorphism over the
inverse image of `W`. -/
theorem isIso_morphismRestrict_pullback_snd_preimage {A T Y : Scheme.{u}} (q : A ⟶ Y)
    (b : T ⟶ Y) (W : Y.Opens) [IsIso (q ∣_ W)] :
    IsIso (pullback.snd q b ∣_ (b ⁻¹ᵁ W)) := by
  have hq : IsIso (pullback.snd q W.ι) :=
    (isIso_morphismRestrict_iff_isIso_pullback_snd q W).1 inferInstance
  have htarget := (isIso_pullback_snd_pullback_snd_iff q (b ∣_ W) W.ι).1 inferInstance
  rw [morphismRestrict_ι b W] at htarget
  exact (isIso_morphismRestrict_iff_isIso_pullback_snd (pullback.snd q b) (b ⁻¹ᵁ W)).2
    ((isIso_pullback_snd_pullback_snd_iff q (b ⁻¹ᵁ W).ι b).2 htarget)

/-- If `q` is an isomorphism over the open `W`, then its base change is an isomorphism over the
inverse image of `W`. -/
theorem isIso_morphismRestrict_pullback_fst_preimage {A T Y : Scheme.{u}} (b : T ⟶ Y)
    (q : A ⟶ Y) (W : Y.Opens) [IsIso (q ∣_ W)] :
    IsIso (pullback.fst b q ∣_ (b ⁻¹ᵁ W)) := by
  have := isIso_morphismRestrict_pullback_snd_preimage q b W
  rw [← pullbackSymmetry_hom_comp_snd, morphismRestrict_comp]
  exact IsIso.comp_isIso' (IsZariskiLocalAtTarget.restrict
    (P := MorphismProperty.isomorphisms Scheme) (inferInstanceAs (IsIso _)) _) this

end AlgebraicGeometry

namespace DCAG.Blowup

/-- The projections of `Z ×_X B` define a morphism to `X' ×_S Y`. -/
private theorem pullback_snd_inv_comp_eq {X Y S X' B Z : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (b : X' ⟶ X) (b₀ : B ⟶ X) (e : X' ≅ B) (he : e.hom ≫ b₀ = b) (i : Z ⟶ pullback p q) :
    (pullback.snd (i ≫ pullback.fst p q) b₀ ≫ e.inv) ≫ b ≫ p =
      (pullback.fst (i ≫ pullback.fst p q) b₀ ≫ i ≫ pullback.snd p q) ≫ q := by
  subst he
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← pullback.condition_assoc]
  simp only [Category.assoc, pullback.condition]

/-- For a closed immersion `Z ⟶ X ×_S Y` and `X' ≅ B` over `X`, the morphism `Z ×_X B ⟶ X' ×_S Y` is
a closed immersion. -/
private theorem isClosedImmersion_of_comp_fst_of_comp_snd {X Y S X' B Z : Scheme.{u}} (p : X ⟶ S)
    (q : Y ⟶ S) (b : X' ⟶ X) (b₀ : B ⟶ X) (e : X' ≅ B) (he : e.hom ≫ b₀ = b)
    (i : Z ⟶ pullback p q) [IsClosedImmersion i]
    (l : pullback (i ≫ pullback.fst p q) b₀ ⟶ pullback (b ≫ p) q)
    (hl₁ : l ≫ pullback.fst (b ≫ p) q = pullback.snd (i ≫ pullback.fst p q) b₀ ≫ e.inv)
    (hl₂ : l ≫ pullback.snd (b ≫ p) q =
      pullback.fst (i ≫ pullback.fst p q) b₀ ≫ i ≫ pullback.snd p q) :
    IsClosedImmersion l := by
  let f₁ : pullback p q ⟶ X := pullback.fst p q
  let m := pullback.map b f₁ b₀ f₁ e.hom (𝟙 (pullback p q)) (𝟙 X) he.symm (by simp)
  let τ : pullback (b ≫ p) q ⟶ pullback f₁ b₀ :=
    (pullbackRightPullbackFstIso p q b).inv ≫ m ≫ (pullbackSymmetry f₁ b₀).inv
  have hm₁ : m ≫ pullback.fst b₀ f₁ = pullback.fst b f₁ ≫ e.hom := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd b₀ f₁ = pullback.snd b f₁ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hτfst : τ ≫ pullback.fst f₁ b₀ =
      (pullbackRightPullbackFstIso p q b).inv ≫ pullback.snd b f₁ := by
    simp [τ, hm₂]
  have hτsnd : τ ≫ pullback.snd f₁ b₀ = pullback.fst (b ≫ p) q ≫ e.hom := by
    simp [τ, hm₁, f₁]
  have : IsIso m :=
    pullback.map_isIso b f₁ b₀ f₁ e.hom (𝟙 (pullback p q)) (𝟙 X) he.symm (by simp)
  have : IsIso τ := by
    dsimp only [τ]
    infer_instance
  have hτInvFst : inv τ ≫ pullback.fst (b ≫ p) q = pullback.snd f₁ b₀ ≫ e.inv := by
    rw [IsIso.inv_comp_eq, reassoc_of% hτsnd]
    simp
  have hτInvSnd : inv τ ≫ pullback.snd (b ≫ p) q = pullback.fst f₁ b₀ ≫ pullback.snd p q := by
    rw [IsIso.inv_comp_eq, reassoc_of% hτfst, pullbackRightPullbackFstIso_inv_snd_snd]
  have hl : l =
      (pullbackRightPullbackFstIso f₁ b₀ i).inv ≫ pullback.snd i (pullback.fst f₁ b₀) ≫ inv τ :=
    pullback.hom_ext (by simp [hl₁, hτInvFst, f₁]) (by simp [hl₂, hτInvSnd, f₁])
  rw [hl]
  infer_instance

/-- The inverse image of the complement of the centre in the base change of `Z` is the complement of
the inverse image of the exceptional divisor. -/
private theorem preimage_compl_support_eq_exceptionalPullbackCompl {Z X : Scheme.{u}} (h : Z ⟶ X)
    (I : X.IdealSheafData) :
    pullback.fst h (blowUpToBase I) ⁻¹ᵁ h ⁻¹ᵁ I.support.compl = exceptionalPullbackCompl h I := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition]
  ext z
  change blowUpToBase I (pullback.snd h (blowUpToBase I) z) ∉ I.support ↔
    z ∉ exceptionalPullbackSet h I
  exact not_congr (Set.ext_iff.mp (exceptionalPullbackSet_eq_preimage_support _ _).symm z)

/-- Let `k : V ⟶ Z` be quasi-compact and scheme-theoretically dominant with image in the open `W`,
and `p : Q ⟶ Z` an isomorphism over `W`.  Every lift of `k` to `Q` factors through a
scheme-theoretically dominant morphism to the inverse image of `W`. -/
private theorem exists_isSchemeTheoreticallyDominant_lift {V Z Q : Scheme.{u}} (k : V ⟶ Z)
    [QuasiCompact k] [IsSchemeTheoreticallyDominant k] (p : Q ⟶ Z) (W : Z.Opens)
    [IsIso (p ∣_ W)] (hW : k ⁻¹ᵁ W = ⊤) (t : V ⟶ Q) (ht : t ≫ p = k) :
    ∃ t₀ : V ⟶ (p ⁻¹ᵁ W).toScheme,
      t₀ ≫ (p ⁻¹ᵁ W).ι = t ∧ IsSchemeTheoreticallyDominant t₀ := by
  have hT : t ⁻¹ᵁ (p ⁻¹ᵁ W) = ⊤ := by rw [← hW, ← ht, Scheme.Hom.comp_preimage]
  have : IsSchemeTheoreticallyDominant (k ∣_ W) :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict k W).flip
  let t₀ : V ⟶ (p ⁻¹ᵁ W).toScheme := (V.topIso.symm ≪≫ V.isoOfEq hT.symm).hom ≫ (t ∣_ (p ⁻¹ᵁ W))
  have ht₀ : t₀ ≫ (p ⁻¹ᵁ W).ι = t := by simp [t₀, morphismRestrict_ι]
  have hp : t₀ ≫ (p ∣_ W) = (V.topIso.symm ≪≫ V.isoOfEq hW.symm).hom ≫ (k ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% ht₀, ht]
    simp [morphismRestrict_ι]
  refine ⟨t₀, ht₀, ?_⟩
  rw [(IsIso.eq_comp_inv _).2 hp]
  infer_instance

/-- If `t` is scheme-theoretically dominant, then the kernel of `t ≫ i ≫ l` is that of `l` on the
closed subscheme defined by the kernel of `i`. -/
private theorem ker_comp_comp_of_isSchemeTheoreticallyDominant {V R Q P : Scheme.{u}} (t : V ⟶ R)
    [IsSchemeTheoreticallyDominant t] (i : R ⟶ Q) (l : Q ⟶ P) :
    (t ≫ i ≫ l).ker = (i.ker.subschemeι ≫ l).ker := by
  rw [Scheme.Hom.ker_comp t, IsSchemeTheoreticallyDominant.ker_eq_bot t,
    Scheme.IdealSheafData.map_bot, Scheme.Hom.ker_comp i l,
    Scheme.Hom.ker_comp i.ker.subschemeι l, Scheme.IdealSheafData.ker_subschemeι]

/-- Let `k : V ⟶ Z` be quasi-compact and scheme-theoretically dominant with image outside the centre
of the blowup of `X`, and `t` a lift of `k` to the base change of `Z` to the blowup.  For every
morphism `l` from the base change, the kernel of `t ≫ l` is the kernel of the restriction of `l` to
the strict transform of `Z`. -/
private theorem ker_comp_eq_ker_strictTransformι_comp {V Z X P : Scheme.{u}} (h : Z ⟶ X)
    (I : X.IdealSheafData) (k : V ⟶ Z) [QuasiCompact k] [IsSchemeTheoreticallyDominant k]
    (hk : ∀ v, h (k v) ∉ (I.support : Set X)) (t : V ⟶ pullback h (blowUpToBase I))
    (ht : t ≫ pullback.fst h (blowUpToBase I) = k) (l : pullback h (blowUpToBase I) ⟶ P) :
    (t ≫ l).ker = (strictTransformι h I ≫ l).ker := by
  have : IsIso (blowUpToBase I ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_compl_support_reesData I
  have := isIso_morphismRestrict_pullback_fst_preimage h (blowUpToBase I) I.support.compl
  obtain ⟨t₀, rfl, _⟩ := exists_isSchemeTheoreticallyDominant_lift k
    (pullback.fst h (blowUpToBase I)) (h ⁻¹ᵁ I.support.compl) (eq_top_iff.mpr fun v _ ↦ hk v) t ht
  rw [Category.assoc, ker_comp_comp_of_isSchemeTheoreticallyDominant,
    preimage_compl_support_eq_exceptionalPullbackCompl h I, ← strictTransformIdeal_eq_ker]
  rfl

/-- Let `f : V ⟶ X ×_S Y` be quasi-compact with first component in an open `U`, `X'` the blowup of
`X` in a centre with support outside `U` and `g : V ⟶ X' ×_S Y` a lift of `f`.  The scheme-theoretic
image of `g` is the strict transform of the scheme-theoretic image of `f`.  See also
[Stacks, Tag 0F3Y]. -/
theorem exists_iso_image_strictTransform_of_centre
    {X Y S V X' : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (U : X.Opens) (b : X' ⟶ X)
    (f : V ⟶ pullback p q) [QuasiCompact f]
    (g : V ⟶ pullback (b ≫ p) q)
    (hfU : Set.range (f ≫ pullback.fst p q).base ⊆ (U : Set X))
    (hbgX : g ≫ pullback.fst (b ≫ p) q ≫ b = f ≫ pullback.fst p q)
    (hbgY : g ≫ pullback.snd (b ≫ p) q = f ≫ pullback.snd p q)
    (I : X.IdealSheafData) (e : X' ≅ blowUp I)
    (he : e.hom ≫ blowUpToBase I = b)
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    ∃ (j : strictTransform (f.imageι ≫ pullback.fst p q) I ⟶ pullback (b ≫ p) q)
      (a : g.image ≅ strictTransform (f.imageι ≫ pullback.fst p q) I),
      j ≫ pullback.fst (b ≫ p) q ≫ e.hom =
        strictTransformι (f.imageι ≫ pullback.fst p q) I ≫
          pullback.snd (f.imageι ≫ pullback.fst p q) (blowUpToBase I) ∧
      j ≫ pullback.snd (b ≫ p) q =
        strictTransformι (f.imageι ≫ pullback.fst p q) I ≫
          pullback.fst (f.imageι ≫ pullback.fst p q) (blowUpToBase I) ≫
            f.imageι ≫ pullback.snd p q ∧
      a.hom ≫ j = g.imageι := by
  let h : f.image ⟶ X := f.imageι ≫ pullback.fst p q
  let l : pullback h (blowUpToBase I) ⟶ pullback (b ≫ p) q :=
    pullback.lift (pullback.snd h (blowUpToBase I) ≫ e.inv)
      (pullback.fst h (blowUpToBase I) ≫ f.imageι ≫ pullback.snd p q)
      (pullback_snd_inv_comp_eq p q b (blowUpToBase I) e he f.imageι)
  have hl₁ : l ≫ pullback.fst (b ≫ p) q = pullback.snd h (blowUpToBase I) ≫ e.inv :=
    pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd (b ≫ p) q =
      pullback.fst h (blowUpToBase I) ≫ f.imageι ≫ pullback.snd p q := pullback.lift_snd _ _ _
  have := isClosedImmersion_of_comp_fst_of_comp_snd p q b _ e he f.imageι l hl₁ hl₂
  let t : V ⟶ pullback h (blowUpToBase I) := pullback.lift f.toImage
    (g ≫ pullback.fst (b ≫ p) q ≫ e.hom) (by simp [h, he, hbgX])
  have ht₁ : t ≫ pullback.fst h (blowUpToBase I) = f.toImage := pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd h (blowUpToBase I) = g ≫ pullback.fst (b ≫ p) q ≫ e.hom :=
    pullback.lift_snd _ _ _
  have htl : t ≫ l = g := pullback.hom_ext (by simp [hl₁, reassoc_of% ht₂])
    (by simp [hl₂, reassoc_of% ht₁, reassoc_of% f.toImage_imageι, hbgY])
  have hker := ker_comp_eq_ker_strictTransformι_comp h I f.toImage (fun v ↦ by
    rw [← Scheme.Hom.comp_apply, f.toImage_imageι_assoc]
    exact Set.disjoint_left.mp hdisj (hfU ⟨v, rfl⟩)) t ht₁ l
  rw [htl, ← Scheme.IdealSheafData.ker_subschemeι g.ker] at hker
  have : IsIso (IsClosedImmersion.lift (strictTransformι h I ≫ l) g.imageι hker.ge) :=
    IsClosedImmersion.isIso_lift (strictTransformι h I ≫ l) g.imageι hker.symm
  exact ⟨strictTransformι h I ≫ l, asIso (IsClosedImmersion.lift _ g.imageι hker.ge),
    by simp [h, reassoc_of% hl₁], by simp [h, hl₂], IsClosedImmersion.lift_fac _ g.imageι hker.ge⟩

end DCAG.Blowup
