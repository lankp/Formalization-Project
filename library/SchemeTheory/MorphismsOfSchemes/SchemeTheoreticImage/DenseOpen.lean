/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/DenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Dominance
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.MorphismsOfSchemes.Closure.DenseOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant

/-!
# The scheme-theoretic closure of an open subscheme

Let `V` be an open subscheme of a scheme `X` with quasi-compact inclusion. Its scheme-theoretic
closure is the scheme-theoretic image of the inclusion.

## Main definitions

* `DCAG.SchemeTheoreticImage.toPreimage`: the morphism from `V` to its preimage in the closure.
* `DCAG.SchemeTheoreticImage.toSubscheme`: the morphism from `V` to the closed subscheme of an ideal
  sheaf equal to the kernel of the inclusion.

## Main results

* `DCAG.SchemeTheoreticImage.isSchemeTheoreticallyDense_of_dominant`,
  `DCAG.SchemeTheoreticImage.isSchemeTheoreticallyDominant_of_dense`: `V` is scheme-theoretically
  dense if and only if its inclusion is scheme-theoretically dominant.
* `DCAG.SchemeTheoreticImage.isIso_imageι_restrict`: the closure is isomorphic to `V` over `V`.
* `DCAG.SchemeTheoreticImage.isSchemeTheoreticallyDense_preimage_imageι`: `V` is
  scheme-theoretically dense in its closure.
* `DCAG.SchemeTheoreticImage.exists_iso_of_isSchemeTheoreticallyDense`: two closed subschemes with a
  common scheme-theoretically dense open are isomorphic.

## References

* [Stacks Project, Tag 01RB](https://stacks.math.columbia.edu/tag/01RB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.SchemeTheoreticImage

variable {X Y : Scheme.{u}}

/-- An open subscheme with quasi-compact and scheme-theoretically dominant inclusion is
scheme-theoretically dense. -/
public theorem isSchemeTheoreticallyDense_of_dominant (U : X.Opens)
    [IsSchemeTheoreticallyDominant U.ι] [QuasiCompact U.ι] :
    Scheme.Opens.IsSchemeTheoreticallyDense U := by
  have h := (AlgebraicGeometry.isSchemeTheoreticallyDense_opensRange_iff_mono U.ι).2
    (DCAG.Divisors.mono_c_of_forall_app_injective _ fun V ↦ U.ι.app_injective V)
  rwa [Scheme.Opens.opensRange_ι] at h

/-- The inclusion of a scheme-theoretically dense open subscheme is scheme-theoretically dominant.
-/
public theorem isSchemeTheoreticallyDominant_of_dense (U : X.Opens)
    (hU : Scheme.Opens.IsSchemeTheoreticallyDense U) : IsSchemeTheoreticallyDominant U.ι := by
  have hm : Mono U.ι.c :=
    (isSchemeTheoreticallyDense_opensRange_iff_mono U.ι).mp
      (by simpa only [Scheme.Opens.opensRange_ι] using hU)
  refine ⟨le_bot_iff.mp fun V ↦ ?_⟩
  refine (U.ι.ideal_ker_le V).trans ?_
  have hi : Function.Injective (U.ι.app V.1).hom :=
    (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
      ((NatTrans.mono_iff_mono_app _).mp hm (op V.1))
  exact le_of_eq ((RingHom.injective_iff_ker_eq_bot _).mp hi)

/-- The morphism from `V` to its scheme-theoretic closure has its image in the preimage of `V`. -/
public lemma range_toImage_le (V : X.Opens) :
    Set.range (V.ι.toImage).base ⊆ (V.ι.imageι ⁻¹ᵁ V : (V.ι.image).Opens) := by
  rintro _ ⟨x, rfl⟩
  change (V.ι.toImage ≫ V.ι.imageι) x ∈ (V : Set X)
  rw [V.ι.toImage_imageι]
  exact x.2

/-- The morphism from an open subscheme `V` to the preimage of `V` in its scheme-theoretic closure.
-/
public def toPreimage (V : X.Opens) : V.toScheme ⟶ (V.ι.imageι ⁻¹ᵁ V : (V.ι.image).Opens) :=
  IsOpenImmersion.lift (V.ι.imageι ⁻¹ᵁ V).ι V.ι.toImage (by simpa using range_toImage_le V)

/-- The morphism `toPreimage V` followed by the inclusion is the morphism from `V` to its
scheme-theoretic closure. -/
@[reassoc]
public lemma toPreimage_ι (V : X.Opens) :
    toPreimage V ≫ (V.ι.imageι ⁻¹ᵁ V).ι = V.ι.toImage :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism `toPreimage V` followed by the restriction of the closed immersion over `V` is the
identity of `V`. -/
public lemma toPreimage_imageι (V : X.Opens) :
    toPreimage V ≫ (V.ι.imageι ∣_ V) = 𝟙 _ := by
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, toPreimage_ι,
    V.ι.toImage_imageι, Category.id_comp]

/-- The scheme-theoretic closure of an open subscheme `V` is isomorphic to `V` over `V`. -/
public theorem isIso_imageι_restrict (V : X.Opens) : IsIso (V.ι.imageι ∣_ V) := by
  have hm : Mono (V.ι.imageι ∣_ V) := by
    have : Mono ((V.ι.imageι ∣_ V) ≫ V.ι) := by rw [morphismRestrict_ι]; infer_instance
    exact mono_of_mono _ V.ι
  have : IsSplitEpi (V.ι.imageι ∣_ V) := ⟨⟨toPreimage V, toPreimage_imageι V⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The morphism `toPreimage V` is an isomorphism. -/
public theorem isIso_toPreimage (V : X.Opens) : IsIso (toPreimage V) := by
  have := isIso_imageι_restrict V
  have h1 : IsIso (toPreimage V ≫ (V.ι.imageι ∣_ V)) := by
    rw [toPreimage_imageι]; infer_instance
  exact IsIso.of_isIso_comp_right (toPreimage V) (V.ι.imageι ∣_ V)

/-- The inclusion of `V` in its scheme-theoretic closure is scheme-theoretically dominant. -/
public theorem isSchemeTheoreticallyDominant_preimage_imageι (V : X.Opens) [QuasiCompact V.ι] :
    IsSchemeTheoreticallyDominant (V.ι.imageι ⁻¹ᵁ V : (V.ι.image).Opens).ι := by
  have : IsSchemeTheoreticallyDominant V.ι.toImage := V.ι.isSchemeTheoreticallyDominant_toImage
  refine ⟨le_bot_iff.mp ?_⟩
  rw [← V.ι.toImage.ker_eq_bot, ← toPreimage_ι V]
  exact Scheme.Hom.le_ker_comp _ _

/-- If the inclusion of `V` in `X` is quasi-compact, so is that in its scheme-theoretic closure. -/
public theorem quasiCompact_preimage_imageι (V : X.Opens) [QuasiCompact V.ι] :
    QuasiCompact (V.ι.imageι ⁻¹ᵁ V : (V.ι.image).Opens).ι := by
  have := isIso_toPreimage V
  have hq : QuasiCompact (inv (toPreimage V) ≫ V.ι.toImage) := inferInstance
  rw [← toPreimage_ι V, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at hq
  exact hq

/-- An open subscheme with quasi-compact inclusion is scheme-theoretically dense in its
scheme-theoretic closure. -/
public theorem isSchemeTheoreticallyDense_preimage_imageι (V : X.Opens) [QuasiCompact V.ι] :
    Scheme.Opens.IsSchemeTheoreticallyDense (V.ι.imageι ⁻¹ᵁ V : (V.ι.image).Opens) :=
  have := isSchemeTheoreticallyDominant_preimage_imageι V
  have := quasiCompact_preimage_imageι V
  isSchemeTheoreticallyDense_of_dominant _

/-- An open subscheme `V` with quasi-compact inclusion is scheme-theoretically dense in the closed
subscheme of an ideal sheaf equal to the kernel of the inclusion. -/
public theorem isSchemeTheoreticallyDense_preimage_subschemeι (I : X.IdealSheafData)
    (V : X.Opens) (hI : I = V.ι.ker) [QuasiCompact V.ι] :
    Scheme.Opens.IsSchemeTheoreticallyDense (I.subschemeι ⁻¹ᵁ V : (I.subscheme).Opens) := by
  subst hI
  exact isSchemeTheoreticallyDense_preimage_imageι V

/-- The morphism from an open subscheme `V` to the closed subscheme of an ideal sheaf equal to the
kernel of the inclusion of `V`. -/
public def toSubscheme (I : X.IdealSheafData) (V : X.Opens) (hI : I = V.ι.ker) :
    V.toScheme ⟶ I.subscheme :=
  IsClosedImmersion.lift I.subschemeι V.ι (by rw [Scheme.IdealSheafData.ker_subschemeι, hI])

/-- The morphism `toSubscheme I V hI` followed by the closed immersion is the inclusion of `V`. -/
@[reassoc]
public lemma toSubscheme_subschemeι (I : X.IdealSheafData) (V : X.Opens) (hI : I = V.ι.ker) :
    toSubscheme I V hI ≫ I.subschemeι = V.ι :=
  IsClosedImmersion.lift_fac _ _ _

/-- If the inclusion of `V` is quasi-compact, the morphism `toSubscheme I V hI` is
scheme-theoretically dominant. -/
public theorem isSchemeTheoreticallyDominant_toSubscheme (I : X.IdealSheafData) (V : X.Opens)
    (hI : I = V.ι.ker) [QuasiCompact V.ι] :
    IsSchemeTheoreticallyDominant (toSubscheme I V hI) := by
  subst hI
  have h : toSubscheme (V.ι.ker) V rfl = V.ι.toImage := by
    rw [← cancel_mono V.ι.imageι, toSubscheme_subschemeι, V.ι.toImage_imageι]
  rw [h]
  exact V.ι.isSchemeTheoreticallyDominant_toImage

/-- Let `XJ` be a closed subscheme of `BCJ'`, a closed subscheme of `BCJ`, and `XK` a closed
subscheme of `BCK`. Let `GG` be an isomorphism of `BCJ` with `BCK`. Suppose that `XK` is the
scheme-theoretic closure of an open `VK`, that an open `VJ1` of `BCJ'` lifts to a
scheme-theoretically dominant morphism to `XJ`, and that `GG` identifies `VK` with a
scheme-theoretically dense open `PP` of `VJ1`. Then `GG` induces an isomorphism of `XJ` with `XK`.
-/
public theorem exists_iso_of_isSchemeTheoreticallyDense {BCJ BCJ' BCK XJ XK : Scheme.{u}}
    (jj : XJ ⟶ BCJ') (mm : BCJ' ⟶ BCJ) (GG : BCJ ≅ BCK) (kk : XK ⟶ BCK)
    [IsClosedImmersion jj] [IsClosedImmersion mm] [IsClosedImmersion kk]
    (VJ1 : BCJ'.Opens) (VK : BCK.Opens)
    (tau : VJ1.toScheme ⟶ XJ) (htau : tau ≫ jj = VJ1.ι)
    [IsSchemeTheoreticallyDominant tau]
    (PP : VJ1.toScheme.Opens) [IsSchemeTheoreticallyDominant PP.ι]
    (hkk : kk.ker = VK.ι.ker)
    (aa : (GG.hom ⁻¹ᵁ VK).toScheme ⟶ BCJ') (haa : aa ≫ mm = (GG.hom ⁻¹ᵁ VK).ι)
    (ww : (GG.hom ⁻¹ᵁ VK).toScheme ⟶ PP.toScheme)
    (hww : ww ≫ PP.ι ≫ VJ1.ι = aa)
    (vv : PP.toScheme ⟶ (GG.hom ⁻¹ᵁ VK).toScheme)
    (hvv : vv ≫ (GG.hom ⁻¹ᵁ VK).ι = PP.ι ≫ VJ1.ι ≫ mm) :
    ∃ g : XJ ≅ XK, g.hom ≫ kk = jj ≫ mm ≫ GG.hom := by
  have hww' : ww ≫ PP.ι ≫ VJ1.ι ≫ mm = (GG.hom ⁻¹ᵁ VK).ι := by
    rw [← haa, ← hww]; simp only [Category.assoc]
  have hwv : ww ≫ vv = 𝟙 _ := by
    rw [← cancel_mono (GG.hom ⁻¹ᵁ VK).ι, Category.id_comp, Category.assoc, hvv, hww']
  have hva : vv ≫ aa = PP.ι ≫ VJ1.ι := by
    rw [← cancel_mono mm, Category.assoc, haa, hvv]; simp only [Category.assoc]
  have hmono : Mono (PP.ι ≫ VJ1.ι) := inferInstance
  have hvw : vv ≫ ww = 𝟙 _ := by
    rw [← cancel_mono (PP.ι ≫ VJ1.ι), Category.id_comp, Category.assoc, hww, hva]
  have hvvIso : IsIso vv := ⟨⟨ww, hvw, hwv⟩⟩
  have hu : (PP.ι ≫ VJ1.ι ≫ mm ≫ GG.hom).ker = VK.ι.ker := by
    have h1 : PP.ι ≫ VJ1.ι ≫ mm ≫ GG.hom = (vv ≫ (GG.hom ∣_ VK)) ≫ VK.ι := by
      conv_rhs => rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hvv]
      simp only [Category.assoc]
    rw [h1, Scheme.Hom.ker_comp_of_isIso]
  have hd : (PP.ι ≫ VJ1.ι ≫ mm ≫ GG.hom).ker = (jj ≫ mm ≫ GG.hom).ker := by
    have h2 : PP.ι ≫ VJ1.ι ≫ mm ≫ GG.hom = (PP.ι ≫ tau) ≫ (jj ≫ mm ≫ GG.hom) := by
      conv_lhs => rw [← htau]
      simp only [Category.assoc]
    rw [h2, Scheme.Hom.ker_comp, (PP.ι ≫ tau).ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hker : (jj ≫ mm ≫ GG.hom).ker = kk.ker := by rw [← hd, hu, hkk]
  have : IsClosedImmersion (jj ≫ mm ≫ GG.hom) := inferInstance
  have ht : IsClosedImmersion.lift kk (jj ≫ mm ≫ GG.hom) hker.ge ≫ kk = jj ≫ mm ≫ GG.hom :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift kk (jj ≫ mm ≫ GG.hom) hker.ge) :=
    IsClosedImmersion.isIso_of_ker_eq (jj ≫ mm ≫ GG.hom) kk _ ht hker
  exact ⟨asIso (IsClosedImmersion.lift kk (jj ≫ mm ≫ GG.hom) hker.ge), ht⟩

end DCAG.SchemeTheoreticImage

end
