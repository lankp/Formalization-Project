/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImagePartialSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import Preliminaries.Tags.StacksAttribute

/-!
# The scheme-theoretic image of a section over an open subspace

Let $f \colon X \to Y$ be a separated morphism of algebraic spaces, let $V \subseteq Y$ be an open
subspace with quasi-compact inclusion, and let $s \colon V \to X$ be a section of `f` over `V`.  The
scheme-theoretic image of `s` is isomorphic to `Y` over `V`.

## Main results

* `AlgebraicGeometry.Space.isIso_pullback_snd_schemeTheoreticImageSubfunctor_comp_of_section`: the
  projection to `V` of the fibre product of the scheme-theoretic image with `V` is an isomorphism.

## References

* [Stacks Project, Tag 0CP3](https://stacks.math.columbia.edu/tag/0CP3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The scheme-theoretic image of a closed immersion is its range. -/
private theorem schemeTheoreticImageSubfunctor_eq_range_of_isClosedImmersion
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    schemeTheoreticImageSubfunctor B S hS f = Subfunctor.range f :=
  le_antisymm
    (schemeTheoreticImageSubfunctor_le B S hS f
      (isClosedSubspace_range_of_isClosedImmersion B S hS f hX hf) le_rfl)
    (range_le_schemeTheoreticImageSubfunctor B S hS f)

/-- Let `t` be the section of $X \times_Y V \to V$ that a section `s` of a separated morphism `f`
over `V` gives.  The inverse image in $X \times_Y V$ of the scheme-theoretic image of `s` is the
range of `t`. -/
private theorem preimage_schemeTheoreticImageSubfunctor_eq_range
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsSeparated B S hS f) (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hVqc : IsQuasiCompact B S hS V.ι) (s : V.toFunctor ⟶ X)
    (t : V.toFunctor ⟶ pullback f V.ι) (hts : t ≫ pullback.fst f V.ι = s)
    (ht : t ≫ pullback.snd f V.ι = 𝟙 _) :
    (schemeTheoreticImageSubfunctor B S hS s).preimage (pullback.fst f V.ι) =
      Subfunctor.range t := by
  have hs : s ≫ f = V.ι := by rw [← hts, Category.assoc, pullback.condition, reassoc_of% ht]
  have hopen : IsOpenImmersion B S hS (pullback.fst f V.ι) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f V.ι).flip hV.2
  have : Mono (pullback.fst f V.ι) := mono_of_presheaf_isOpenImmersion hopen
  rw [← schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact' B S hS
      s (pullback.fst f V.ι) hV.1 hX (isAlgebraicSpace_pullback B S hS f V.ι hX hV.1 hY)
      (isQuasiCompact_of_comp_of_isQuasiSeparated B S hS s f hV.1 hY (hs ▸ hVqc)
        (isQuasiSeparated_of_isSeparated B S hS hf))
      (isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS hopen)),
    ← schemeTheoreticImageSubfunctor_eq_range_of_isClosedImmersion B S hS hV.1 t
      (isClosedImmersion_of_isSeparated_of_section B S hS (pullback.snd f V.ι)
        (isSeparated_pullback B S hS f V.ι hf) t ht)]
  refine schemeTheoreticImageSubfunctor_congr_range B S hS _ _
    (isAlgebraicSpace_pullback B S hS f V.ι hX hV.1 hY) (le_antisymm ?_ ?_)
  · rw [show pullback.snd s (pullback.fst f V.ι) = pullback.fst s (pullback.fst f V.ι) ≫ t by
      rw [← cancel_mono (pullback.fst f V.ι), Category.assoc, hts, pullback.condition]]
    exact Subfunctor.range_comp_le _ _
  · rw [show t = pullback.lift (𝟙 _) t (by rw [Category.id_comp, hts]) ≫
      pullback.snd s (pullback.fst f V.ι) from (pullback.lift_snd _ _ _).symm]
    exact Subfunctor.range_comp_le _ _

/-- Let `f` be a separated morphism of algebraic spaces, `V` an open subspace of its target with
quasi-compact inclusion, and `s` a section of `f` over `V`.  The scheme-theoretic image $Y'$ of `s`
maps isomorphically to `Y` over `V`: the projection $Y' \times_Y V \to V$ is an isomorphism. -/
@[stacks 0CP3]
theorem isIso_pullback_snd_schemeTheoreticImageSubfunctor_comp_of_section
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsSeparated B S hS f)
    (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hVqc : IsQuasiCompact B S hS V.ι)
    (s : V.toFunctor ⟶ X) (hs : s ≫ f = V.ι) :
    IsIso (pullback.snd ((schemeTheoreticImageSubfunctor B S hS s).ι ≫ f) V.ι) := by
  let Z := schemeTheoreticImageSubfunctor B S hS s
  let t : V.toFunctor ⟶ pullback f V.ι := pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp])
  have ht : t ≫ pullback.snd f V.ι = 𝟙 _ := pullback.lift_snd _ _ _
  have : Mono t := mono_of_section B S hS (pullback.snd f V.ι) t ht
  let m : pullback (Z.ι ≫ f) V.ι ⟶ pullback f V.ι :=
    pullback.lift (pullback.fst (Z.ι ≫ f) V.ι ≫ Z.ι) (pullback.snd (Z.ι ≫ f) V.ι)
      (by rw [Category.assoc, pullback.condition])
  have hm : m ≫ pullback.fst f V.ι = pullback.fst (Z.ι ≫ f) V.ι ≫ Z.ι := pullback.lift_fst _ _ _
  have : Mono m := mono_of_mono_fac hm
  have hle : Subfunctor.range m ≤ Subfunctor.range t := by
    rw [← preimage_schemeTheoreticImageSubfunctor_eq_range B S hS hX hY f hf V hV hVqc s t
      (pullback.lift_fst _ _ _) ht, ← Subfunctor.image_le_iff, ← Subfunctor.range_comp, hm]
    simpa only [Subfunctor.range_ι] using Subfunctor.range_comp_le _ Z.ι
  have hk :
      (Subfunctor.lift m hle ≫ inv (Subfunctor.toRange t)) ≫ t = m := by
    have h : inv (Subfunctor.toRange t) ≫ t = (Subfunctor.range t).ι := by
      rw [IsIso.inv_comp_eq, Subfunctor.toRange_ι]
    rw [Category.assoc, h, Subfunctor.lift_ι]
  have hp : pullback.snd (Z.ι ≫ f) V.ι = Subfunctor.lift m hle ≫ inv (Subfunctor.toRange t) := by
    rw [← Category.comp_id (_ ≫ inv _), ← ht, ← Category.assoc, hk]
    exact (pullback.lift_snd _ _ _).symm
  have : Mono (pullback.snd (Z.ι ≫ f) V.ι) := by
    rw [hp]
    exact mono_of_mono_fac hk
  have : IsSplitEpi (pullback.snd (Z.ι ≫ f) V.ι) :=
    ⟨⟨pullback.lift (toSchemeTheoreticImage B S hS s) (𝟙 _)
      (by rw [← Category.assoc, toSchemeTheoreticImage_ι, hs, Category.id_comp]),
      pullback.lift_snd _ _ _⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end AlgebraicGeometry.Space

end
