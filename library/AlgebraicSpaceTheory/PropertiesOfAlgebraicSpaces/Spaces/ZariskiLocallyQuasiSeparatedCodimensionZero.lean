/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiLocallyQuasiSeparatedCodimensionZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleSchematicLocus
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The points of codimension zero of a Zariski locally quasi-separated algebraic space

A Zariski locally quasi-separated algebraic space over a scheme `S` has a dense open subspace which
is a scheme and contains every point of codimension `0` (Stacks 06NH).

## Main results

* `AlgebraicGeometry.Space.mem_range_pointsMap_schematicLocus_of_isOpenSubspace`: the schematic
  locus of an open subspace maps into the schematic locus of the ambient space.
* `AlgebraicGeometry.Space.codimensionZero_mem_schematicLocus_of_affineQuasiCompactEtaleAtlas`: the
  points of codimension zero of a space with an affine quasi-compact surjective étale atlas lie in
  the schematic locus.
* `AlgebraicGeometry.Space.codimensionZero_mem_schematicLocus_of_isZariskiLocallyQuasiSeparated`:
  the same for a Zariski locally quasi-separated algebraic space.
* `AlgebraicGeometry.Space.exists_isRepresentable_isOpenSubspace_mem_range_of_mem_genericPoints`: a
  generic point of an irreducible component of a quasi-separated algebraic space lies in an open
  subspace which is a scheme (Stacks 0ADC).

## References

* [Stacks Project, Tag 03FZ](https://stacks.math.columbia.edu/tag/03FZ)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03W7](https://stacks.math.columbia.edu/tag/03W7)
* [Stacks Project, Tag 02NW](https://stacks.math.columbia.edu/tag/02NW)
* [Stacks Project, Tag 0A4H](https://stacks.math.columbia.edu/tag/0A4H)
* [Stacks Project, Tag 0ACZ](https://stacks.math.columbia.edu/tag/0ACZ)
* [Stacks Project, Tag 0ADC](https://stacks.math.columbia.edu/tag/0ADC)
* [Stacks Project, Tag 0BAS](https://stacks.math.columbia.edu/tag/0BAS)
* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A point of an open subspace which lies in the schematic locus of that subspace has its image in
the schematic locus of the ambient algebraic space. -/
theorem mem_range_pointsMap_schematicLocus_of_isOpenSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : Subfunctor X} (hV : IsOpenSubspace B S hS V)
    {z : points B S hS V.toFunctor}
    (hz : z ∈ Set.range (pointsMap B S hS (schematicLocus B S hS V.toFunctor).toFunctor
      (schematicLocus B S hS V.toFunctor).ι)) :
    pointsMap B S hS V.toFunctor V.ι z ∈
      Set.range (pointsMap B S hS (schematicLocus B S hS X).toFunctor
        (schematicLocus B S hS X).ι) := by
  obtain ⟨hWopen, hWrep⟩ :=
    isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hV.1
  obtain ⟨K, hKopen, hKrep, hKrange⟩ :=
    exists_isOpenSubspace_isRepresentable_of_isOpenSubspace B S hS hV hWopen hWrep
  refine range_pointsMap_ι_le_schematicLocus B S hS K hKopen hKrep ?_
  obtain ⟨w, rfl⟩ := hz
  rw [hKrange]
  exact ⟨w, pointsMap_comp_apply B S hS _ _ w⟩

/-- A point of an open subspace has a local ring of dimension `0` if its image in the ambient
algebraic space does. -/
private theorem localRingDimension_eq_zero_of_pointsMap_ι
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {V : Subfunctor X} (hV : IsOpenSubspace B S hS V) {z : points B S hS V.toFunctor}
    (hz : localRingDimension B S hS (pointsMap B S hS V.toFunctor V.ι z) = 0) :
    localRingDimension B S hS z = 0 :=
  (localRingDimension_pointsMap_of_etale B S hS hV.1 hX V.ι
    (isEtale_of_isOpenImmersion B S hS hV.2) z).symm.trans hz

/-- Let `q : A ⟶ X` be an étale morphism from an affine scheme that is quasi-compact. Every point of
`X` of codimension `0` lies in an open subspace over which `q` is finite. -/
theorem exists_isOpenSubspace_isFinite_pullback_snd_of_isEtale
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {A : BigFppfOver B S hS}
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A)) (q : yoneda.obj A ⟶ X)
    (hq : IsEtale B S hS q) (hqc : IsQuasiCompact B S hS q)
    (x : points B S hS X) (hx : localRingDimension B S hS x = 0) :
    ∃ V : Subfunctor X, IsOpenSubspace B S hS V ∧
      x ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) ∧
      IsFinite B S hS (pullback.snd q V.ι) := by
  have hA' : IsAlgebraicSpace B S hS (yoneda.obj A) := isAlgebraicSpace_yoneda B S hS A
  have hqs : IsQuasiSeparated B S hS q :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isEtale_of_scheme_isSeparated B S hS X hX A inferInstance q hq)
  have hft : IsFiniteType B S hS q := ⟨isLocallyOfFiniteType_of_isEtale B S hS hX hq, hqc⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep x
  have hfield : Set.Finite (Set.univ : Set (points B S hS
      (pullback q (yonedaEquiv.symm p.value)))) :=
    (finite_fieldFiber_iff_quasiFiniteAt_fiber B S hS hA' hX q hqs hft x p hp).mpr
      fun w _ ↦ isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS hA'
        (isLocallyQuasiFinite_of_isEtale B S hS hX hq) w
  exact exists_isOpenSubspace_isFinite_pullback_snd_of_finite_fieldFiber B S hS hA' hX q hqs hft
    x p hp hx hfield

/-- A morphism from a representable presheaf to an open subspace `V` that is the base change of
`q : A ⟶ X` along the inclusion of `V` is finite if the second projection of `A ×_X V` is. -/
theorem isFinite_of_isPullback_of_isFinite_pullback_snd
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {V : Subfunctor X} (hV : IsOpenSubspace B S hS V) {N A : BigFppfOver B S hS}
    {q : yoneda.obj A ⟶ X} {a : yoneda.obj N ⟶ V.toFunctor} {t : N ⟶ A}
    (sq : IsPullback a (yoneda.map t) V.ι q) (h : IsFinite B S hS (pullback.snd q V.ι)) :
    IsFinite B S hS a := by
  have hP : IsAlgebraicSpace B S hS (pullback q V.ι) :=
    isAlgebraicSpace_pullback B S hS q V.ι (isAlgebraicSpace_yoneda B S hS A) hV.1 hX
  let e : yoneda.obj N ≅ pullback q V.ι :=
    sq.flip.isoIsPullback _ _ (IsPullback.of_hasPullback q V.ι)
  have hea : e.hom ≫ pullback.snd q V.ι = a :=
    sq.flip.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback q V.ι)
  refine (isFinite_iff_representable B S hS a (isAlgebraicSpace_yoneda B S hS N) hV.1).2 ?_
  have ha := MorphismProperty.RespectsIso.precomp _ e.hom _
    ((isFinite_iff_representable B S hS (pullback.snd q V.ι) hP hV.1).1 h).2
  rw [hea] at ha
  exact ⟨ha.rep, ha⟩

/-- The codimension-zero clause of Stacks 06NH for a single affine chart. If an algebraic space over
`S` carries a quasi-compact surjective étale atlas by an affine scheme, then each of its points of
codimension `0` lies in the schematic locus (Stacks 03JH). -/
theorem codimensionZero_mem_schematicLocus_of_affineQuasiCompactEtaleAtlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hatlas : HasAffineQuasiCompactEtaleAtlas B S hS X)
    (x : points B S hS X) (hx : localRingDimension B S hS x = 0) :
    x ∈ Set.range (pointsMap B S hS (schematicLocus B S hS X).toFunctor
      (schematicLocus B S hS X).ι) := by
  obtain ⟨A, q, hAaff, hqc, hqsurj, hqetale⟩ := hatlas
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj A) := hAaff
  obtain ⟨V, hV, ⟨z, rfl⟩, hfin⟩ := exists_isOpenSubspace_isFinite_pullback_snd_of_isEtale B S hS hX
    hAaff q ((isEtale_iff_presheaf_of_yoneda B S hS q).mpr hqetale) hqc x hx
  let a := hV.2.rep.fst q
  have sq : IsPullback a (yoneda.map (hV.2.rep.snd q)) V.ι q := hV.2.rep.isPullback q
  have _ : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd q)) := hV.2.property_snd q
  have hNqs := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated
    ((BigFppfOver.toScheme B S hS).map (hV.2.rep.snd q))
  have hEbc : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hSbc : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have haetale : IsEtale B S hS a :=
    (isEtale_iff_presheaf_of_yoneda B S hS a).mpr (hEbc.of_isPullback sq.flip hqetale)
  have hasurj : IsSurjective B S hS a :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS V.toFunctor hV.1 _ a).1
      (hSbc.of_isPullback sq.flip hqsurj)
  exact mem_range_pointsMap_schematicLocus_of_isOpenSubspace B S hS hV
    (codimensionZero_mem_schematicLocus B S hS V.toFunctor hV.1
      ⟨_, a, hNqs, isFinite_of_isPullback_of_isFinite_pullback_snd B S hS hX hV sq hfin, haetale,
        hasurj⟩ z (localRingDimension_eq_zero_of_pointsMap_ι B S hS hX hV hx))

/-- Stacks 06NH, codimension-zero points. Every point of codimension `0` of a Zariski locally
quasi-separated algebraic space over `S` lies in the schematic locus of Tag 03JH, so in a dense open
subspace which is a scheme. -/
theorem codimensionZero_mem_schematicLocus_of_isZariskiLocallyQuasiSeparated
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsZariskiLocallyQuasiSeparatedOver B S hS F)
    (x : points B S hS F) (hx : localRingDimension B S hS x = 0) :
    x ∈ Set.range (pointsMap B S hS (schematicLocus B S hS F).toFunctor
      (schematicLocus B S hS F).ι) := by
  obtain ⟨I, U, hcover, hatlas⟩ :=
    hasAffineQuasiCompactEtaleCover_of_hasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS
      (hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isZariskiLocallyQuasiSeparatedOver
        B S hS hF hqs)
  have hxU : x ∈ ⋃ i, Set.range (pointsMap B S hS (U i).toFunctor (U i).ι) := by
    rw [(isZariskiCover_iff_iUnion_points B S hS F hF I U hcover.1).1 hcover]
    exact Set.mem_univ x
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hxU
  exact mem_range_pointsMap_schematicLocus_of_isOpenSubspace B S hS (hcover.1 i)
    (codimensionZero_mem_schematicLocus_of_affineQuasiCompactEtaleAtlas B S hS
      (hcover.1 i).1 (hatlas i) y
      (localRingDimension_eq_zero_of_pointsMap_ι B S hS hF (hcover.1 i) hx))

/-! ### The final statement of Tag 0ADC -/

/-- Stacks 0ADC, the final statement. A generic point of an irreducible component of the space of
points of a quasi-separated algebraic space over `S` lies in an open subspace which is a scheme,
namely in the schematic locus of Tag 03JH. -/
@[stacks 0ADC "the final statement"]
theorem exists_isRepresentable_isOpenSubspace_mem_range_of_mem_genericPoints
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (x : points B S hS F) (hx : x ∈ genericPoints (points B S hS F)) :
    ∃ G : Subfunctor F, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      x ∈ Set.range (pointsMap B S hS G.toFunctor G.ι) :=
  ⟨schematicLocus B S hS F,
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).1,
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2,
    codimensionZero_mem_schematicLocus_of_isZariskiLocallyQuasiSeparated B S hS F hF
      (isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated B S hS F hF hqs) x
      ((localRingDimension_eq_zero_iff_mem_genericPoints_of_quasiSeparated B S hS F hF hqs
        x).mpr hx)⟩

end AlgebraicGeometry.Space
