/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DivisorsOnSmoothCurves.lean
StacksFrontier/AlgebraicGeometry/Picard/SmoothCurveLocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of two files in one; two
statements shortened; texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Divisors.Picard.RelativeEffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.Divisors.EffectiveCartier.Difference
import SchemeTheory.Divisors.EffectiveCartier.DimensionDrop
import SchemeTheory.Divisors.EffectiveCartierComplement
import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
import SchemeTheory.Divisors.StalkIdeal
import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# Relative effective Cartier divisors on a smooth relative curve

Let $f \colon X \to S$ be smooth of relative dimension one and let $D \subseteq X$ be a closed
subscheme. The conditions

1. $D \to S$ is finite locally free,
2. $D$ is a relative effective Cartier divisor on $X/S$,
3. $D \to S$ is locally quasi-finite, flat and locally of finite presentation

satisfy (1) ⇒ (2) ⇔ (3), and all three are equivalent if $f$ is proper.

## Main results

* `AlgebraicGeometry.isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree`: (1) implies (2).
* `AlgebraicGeometry.isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat`: (2) and (3)
  are equivalent.
* `AlgebraicGeometry.isFiniteLocallyFree_iff_isRelativeEffectiveCartierDivisor_of_isProper`: (1)
  and (2) are equivalent if `f` is proper.

## References

* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-! ### Discrete closed subschemes -/

/-- The local rings of a discrete scheme have dimension zero. -/
theorem Scheme.ringKrullDim_stalk_eq_zero_of_discreteTopology (X : Scheme.{u}) [DiscreteTopology X]
    (x : X) : ringKrullDim (X.presheaf.stalk x) = 0 := by
  have : Subsingleton (PrimeSpectrum (X.presheaf.stalk x)) :=
    ⟨fun p q ↦ (X.fromSpecStalk x).isEmbedding.injective <| by
      have h (r) : X.fromSpecStalk x r = x :=
        (X.range_fromSpecStalk.le ⟨r, rfl⟩ : X.fromSpecStalk x r ⤳ x).eq
      exact (h p).trans (h q).symm⟩
  exact Order.krullDim_eq_zero

namespace Scheme.IdealSheafData

variable {X S : Scheme.{u}}

/-- A point of a discrete closed subscheme is closed in the ambient scheme. -/
theorem isClosed_singleton_of_discreteTopology_subscheme (J : X.IdealSheafData)
    [DiscreteTopology J.subscheme] (x : X) (hx : x ∈ J.support) : IsClosed ({x} : Set X) := by
  obtain ⟨z, rfl⟩ : x ∈ Set.range J.subschemeι := by rwa [J.range_subschemeι]
  rw [← Set.image_singleton]
  exact J.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)

/-- If the closed subscheme of an ideal sheaf is discrete, then the ideal is nonzero in the local
ring of each of its points at which `X` has positive dimension. -/
theorem stalk_ne_bot_of_discreteTopology_subscheme (J : X.IdealSheafData)
    [DiscreteTopology J.subscheme] (x : X) (hx : x ∈ J.support)
    (hdim : ringKrullDim (X.presheaf.stalk x) ≠ 0) : IdealSheafData.stalk J x ≠ ⊥ := by
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
  let z : J.subscheme := ⟨x, hx⟩
  intro h
  have hker : RingHom.ker (J.subschemeι.stalkMap z).hom = ⊥ := by
    refine Eq.trans ?_ h
    rw [IdealSheafData.stalk_eq_map_germ J x U hxU]
    exact DCAG.AlgebraicGeometry.stalkIdeal_eq_map_germ J x hx U.2 hxU
  refine hdim ((ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 hker, J.subschemeι.stalkMap_surjective z⟩)).trans
    (J.subscheme.ringKrullDim_stalk_eq_zero_of_discreteTopology z))

/-- The restriction of a closed subscheme `D` of `X` to the fibre of `X ⟶ S` over `s` is the fibre
of `D ⟶ S` over `s`. -/
noncomputable def comapFiberιSubschemeIso (f : X ⟶ S) (I : X.IdealSheafData) (s : S) :
    (I.comap (f.fiberι s)).subscheme ≅ (I.subschemeι ≫ f).fiber s :=
  I.comapIso (f.fiberι s) ≪≫ pullbackSymmetry (f.fiberι s) I.subschemeι ≪≫
    pullbackRightPullbackFstIso f (S.fromSpecResidueField s) I.subschemeι

/-- If a closed subscheme of `X` is locally quasi-finite over `S`, then its restrictions to the
fibres of `X ⟶ S` are discrete. -/
@[ega "II 6.1.7" "partial"]
theorem discreteTopology_subscheme_comap_fiberι (f : X ⟶ S) (I : X.IdealSheafData)
    [LocallyOfFiniteType (I.subschemeι ≫ f)] [LocallyQuasiFinite (I.subschemeι ≫ f)] (s : S) :
    DiscreteTopology (I.comap (f.fiberι s)).subscheme :=
  have : DiscreteTopology ((I.subschemeι ≫ f).fiber s) := inferInstance
  (comapFiberιSubschemeIso f I s).hom.homeomorph.symm.discreteTopology

end Scheme.IdealSheafData

/-! ### Relative effective Cartier divisors -/

variable {X S : Scheme.{u}} (f : X ⟶ S) (I : X.IdealSheafData)

/-- The restriction of a relative effective Cartier divisor to a fibre is an effective Cartier
divisor. -/
theorem isEffectiveCartierDivisor_comap_fiberι (hI : IsRelativeEffectiveCartierDivisor f I)
    (s : S) : IsEffectiveCartierDivisor (I.comap (f.fiberι s)) := by
  have : Flat (I.subschemeι ≫ f) := hI.2
  have h : IsEffectiveCartierDivisor
      ((I.comap (pullback.snd (S.fromSpecResidueField s) f)).comap
        (pullbackSymmetry f (S.fromSpecResidueField s)).hom) :=
    isPullbackDefined_of_flat _ _
      (isEffectiveCartierDivisor_comap_pullback f (S.fromSpecResidueField s) I hI.1)
  rwa [← Scheme.IdealSheafData.comap_comp, pullbackSymmetry_hom_comp_snd] at h

variable [SmoothOfRelativeDimension 1 f]

/-- The fibres of a smooth relative curve are locally Noetherian. -/
private theorem isLocallyNoetherian_fiber_of_smooth (s : S) : IsLocallyNoetherian (f.fiber s) :=
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s)))
  LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField s)

/-- An effective Cartier divisor on a fibre of a smooth relative curve is discrete. -/
private theorem discreteTopology_subscheme_of_isEffectiveCartierDivisor (s : S)
    (J : (f.fiber s).IdealSheafData) (hJ : IsEffectiveCartierDivisor J) :
    DiscreteTopology J.subscheme := by
  have := isLocallyNoetherian_fiber_of_smooth f s
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  refine discreteTopology_iff_isOpen_singleton.2 fun z ↦
    (topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint _ z).mp ?_
  have hz := topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f 1 s (J.subschemeι z)
  have hlt := topologicalKrullDimAt_subscheme_lt J hJ z
    (hz ▸ WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 1))
  rw [hz] at hlt
  exact le_antisymm (ENat.WithBot.lt_add_one_iff.mp (by simpa using hlt))
    (topologicalKrullDimAt_nonneg z)

/-- A discrete closed subscheme of a fibre of a smooth relative curve is an effective Cartier
divisor. -/
private theorem isEffectiveCartierDivisor_of_discreteTopology_subscheme (s : S)
    (J : (f.fiber s).IdealSheafData) [DiscreteTopology J.subscheme] :
    IsEffectiveCartierDivisor J := by
  have := isLocallyNoetherian_fiber_of_smooth f s
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth (f.fiberToSpecResidueField s) :=
    SmoothOfRelativeDimension.smooth 1 (f.fiberToSpecResidueField s)
  refine isEffectiveCartierDivisor_of_stalk_regular_principal J fun x hx ↦ ?_
  have : IsRegularLocalRing ((f.fiber s).presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_over_field (k := S.residueField s)
      (f.fiberToSpecResidueField s) x
  have hdim : ringKrullDim ((f.fiber s).presheaf.stalk x) = 1 := by
    rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk (S.residueField s) _
      (f.fiberToSpecResidueField s) x (J.isClosed_singleton_of_discreteTopology_subscheme x hx)]
    exact topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f 1 s x
  exact IsRegularLocalRing.exists_isRegular_and_span_singleton_eq hdim _
    (J.stalk_ne_bot_of_discreteTopology_subscheme x hx (by simp [hdim]))

/-- **Stacks Project, Tag 0B9D (2) iff (3).** Let `X` be smooth of relative dimension one over
`S`. A closed subscheme of `X` is a relative effective Cartier divisor if and only if it is locally
quasi-finite, flat and locally of finite presentation over `S`. -/
@[stacks 0B9D "(2) iff (3)"]
theorem isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat :
    IsRelativeEffectiveCartierDivisor f I ↔ LocallyQuasiFinite (I.subschemeι ≫ f) ∧
      Flat (I.subschemeι ≫ f) ∧ LocallyOfFinitePresentation (I.subschemeι ≫ f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  refine ⟨fun hI ↦ ?_, fun ⟨_, _, _⟩ ↦ ?_⟩
  · have : LocallyOfFinitePresentation I.subschemeι :=
      (DCAG.Flatness.locallyOfFinitePresentation_subschemeι_iff I).2
        (fg_ideal_of_isEffectiveCartierDivisor I hI.1)
    refine ⟨locallyQuasiFinite_iff_isDiscrete_preimage_singleton.2 fun s ↦ ?_, hI.2, inferInstance⟩
    have := discreteTopology_subscheme_of_isEffectiveCartierDivisor f s _
      (isEffectiveCartierDivisor_comap_fiberι f I hI s)
    have := (Scheme.IdealSheafData.comapFiberιSubschemeIso f I s).hom.homeomorph.discreteTopology
    exact isDiscrete_iff_discreteTopology.2 ((I.subschemeι ≫ f).fiberHomeo s).discreteTopology
  · refine isRelativeEffectiveCartierDivisor_of_flat_of_fibres f I fun s ↦ ?_
    have := Scheme.IdealSheafData.discreteTopology_subscheme_comap_fiberι f I s
    exact isEffectiveCartierDivisor_of_discreteTopology_subscheme f s _

/-- **Stacks Project, Tag 0B9D (1) implies (2).** Let `X` be smooth of relative dimension one over
`S`. A closed subscheme of `X` that is finite locally free over `S` is a relative effective Cartier
divisor. -/
@[stacks 0B9D "(1) implies (2)"]
theorem isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree
    [DCAG.Morphisms.IsFiniteLocallyFree (I.subschemeι ≫ f)] :
    IsRelativeEffectiveCartierDivisor f I := by
  obtain ⟨_, hflat, hlfp⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      (I.subschemeι ≫ f)).1 inferInstance
  exact (isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat f I).2
    ⟨inferInstance, hflat, hlfp⟩

/-- **Stacks Project, Tag 0B9D (1) iff (2) for a proper morphism.** Let `X` be proper and smooth of
relative dimension one over `S`. A closed subscheme of `X` is a relative effective Cartier divisor
if and only if it is finite locally free over `S`. -/
@[stacks 0B9D "(1) iff (2) when X over S is proper", sga "4 XVIII 1.5.10.3" "special case"]
theorem isFiniteLocallyFree_iff_isRelativeEffectiveCartierDivisor_of_isProper [IsProper f] :
    DCAG.Morphisms.IsFiniteLocallyFree (I.subschemeι ≫ f) ↔
      IsRelativeEffectiveCartierDivisor f I := by
  refine ⟨fun _ ↦ isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f I, fun h ↦ ?_⟩
  obtain ⟨_, hflat, hlfp⟩ :=
    (isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat f I).1 h
  exact (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (I.subschemeι ≫ f)).2
    ⟨IsFinite.of_isProper_of_locallyQuasiFinite (I.subschemeι ≫ f), hflat, hlfp⟩

end AlgebraicGeometry

end
