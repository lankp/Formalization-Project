/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedEtaleDiagonalChartDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.PairDisjointCover
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# The diagonal of a separated étale morphism on a chart

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces and `V` an étale chart of `X ×_Y
X`. The image of the diagonal in `V` is open and closed. Hence `V` is the disjoint union of the base
change of `V` along the diagonal and of the complement of this image, and a section of a sheaf over
`V` is a pair of sections over the two pieces.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
* [Stacks Project, Tag 06CR](https://stacks.math.columbia.edu/tag/06CR)
* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
-/

@[expose] public section

open CategoryTheory Opposite

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of étale charts is a monomorphism if the underlying morphism of schemes over `S` is
one. -/
theorem SmallEtale.mono_of_mono_toOver_map {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : SmallEtale B S hS F} {k : U ⟶ V}
    (h : Mono ((SmallEtale.toOver B S hS F).map k)) : Mono k := by
  refine ⟨fun {T} g g' hgg' ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)⟩
  exact (cancel_mono ((SmallEtale.toOver B S hS F).map k)).mp
    (congrArg (fun m : T ⟶ V ↦ (SmallEtale.toOver B S hS F).map m) hgg')

variable {X Y : AlgebraicSpaces B S hS}

/-! ### The image of the diagonal in a chart -/

/-- The diagonal of an étale morphism is an open immersion. -/
theorem isOpenImmersion_selfFibreDiagonal (f : X ⟶ Y) (het : IsEtale B S hS f.hom) :
    IsOpenImmersion B S hS (selfFibreDiagonal B S hS f).hom :=
  isOpenImmersion_diagonal_of_isUnramified B S hS X.property Y.property f.hom
    (isUnramified_of_isEtale B S hS het)

/-- The projection `V ×_{X ×_Y X} X ⟶ V` for an étale chart `V` of `X ×_Y X`. -/
noncomputable abbrev diagonalChartProj (f : X ⟶ Y) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep).pullback V.1.hom ⟶ V.1.left :=
  (relativelyRepresentable_selfFibreDiagonal B S hS f hsep).snd V.1.hom

/-- Let `X ⟶ Y` be separated. The projection `V ×_{X ×_Y X} X ⟶ V` is a closed immersion. -/
theorem isClosedImmersion_diagonalChartProj (f : X ⟶ Y) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (diagonalChartProj B S hS f hsep V)) :=
  hsep.property_snd V.1.hom

/-- Let `X ⟶ Y` be étale and separated. The projection `V ×_{X ×_Y X} X ⟶ V` is an open immersion.
-/
theorem isOpenImmersion_diagonalChartProj (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (diagonalChartProj B S hS f hsep V)) :=
  (isOpenImmersion_selfFibreDiagonal B S hS f het).property_snd V.1.hom

/-- The image of the diagonal in the chart `V`. -/
noncomputable abbrev diagonalChartRange (f : X ⟶ Y) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) : Set (chartScheme V) :=
  Set.range ((BigFppfOver.toScheme B S hS).map (diagonalChartProj B S hS f hsep V))

/-- The image of the diagonal in a chart is open and closed. -/
theorem isClopen_diagonalChartRange (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    IsClopen (diagonalChartRange B S hS f hsep V) := by
  have := isClosedImmersion_diagonalChartProj B S hS f hsep V
  have := isOpenImmersion_diagonalChartProj B S hS f het hsep V
  exact ⟨((BigFppfOver.toScheme B S hS).map
      (diagonalChartProj B S hS f hsep V)).isClosedEmbedding.isClosed_range,
    ((BigFppfOver.toScheme B S hS).map
      (diagonalChartProj B S hS f hsep V)).isOpenEmbedding.isOpen_range⟩

/-! ### The two pieces of a chart -/

/-- The étale chart `V ×_{X ×_Y X} X` of `X ×_Y X`. -/
noncomputable abbrev diagonalChart (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    SmallEtale B S hS (selfFibreSquare B S hS f).1 :=
  (smallEtalePostcomp B S hS (selfFibreDiagonal B S hS f)
      (isEtale_selfFibreDiagonal B S hS f het)).obj
    ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).obj V)

/-- The projection `V ×_{X ×_Y X} X ⟶ V` as a morphism of étale charts. -/
noncomputable abbrev diagonalChartHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    diagonalChart B S hS f het hsep V ⟶ V :=
  (smallEtalePostcompBaseChangeAdjunction B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).counit.app V

/-- The morphism of schemes underlying `diagonalChartHom` is `diagonalChartProj`. -/
theorem toOver_map_diagonalChartHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map
        (diagonalChartHom B S hS f het hsep V) =
      diagonalChartProj B S hS f hsep V :=
  smallEtalePostcompBaseChangeAdjunction_counit_left B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep) V

/-- The complement of the image of the diagonal in the chart `V`. -/
noncomputable def diagonalChartComplementOpens (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) : (chartScheme V).Opens :=
  ⟨(diagonalChartRange B S hS f hsep V)ᶜ,
    (isClopen_diagonalChartRange B S hS f het hsep V).1.isOpen_compl⟩

/-- The complement of the image of the diagonal in `V`, as an étale chart of `X ×_Y X`. -/
noncomputable def diagonalChartComplement (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    SmallEtale B S hS (selfFibreSquare B S hS f).1 :=
  openChart B S hS (selfFibreSquare B S hS f).1 V
    (diagonalChartComplementOpens B S hS f het hsep V)

/-- The inclusion of the complement of the image of the diagonal in `V`. -/
noncomputable def diagonalChartComplementHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    diagonalChartComplement B S hS f het hsep V ⟶ V :=
  openChartInclusion B S hS (selfFibreSquare B S hS f).1 V
    (diagonalChartComplementOpens B S hS f het hsep V)

/-- The morphism of schemes underlying `diagonalChartComplementHom` is the inclusion of the open
subscheme. -/
theorem toScheme_toOver_map_diagonalChartComplementHom (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map
          (diagonalChartComplementHom B S hS f het hsep V)) =
      (diagonalChartComplementOpens B S hS f het hsep V).ι :=
  toScheme_map_toOver_map_openChartInclusion B S hS (selfFibreSquare B S hS f).1 V _

/-- The image of `diagonalChartComplementHom` is the complement of the image of the diagonal. -/
theorem range_toScheme_toOver_map_diagonalChartComplementHom (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map
          (diagonalChartComplementHom B S hS f het hsep V))) =
      (diagonalChartRange B S hS f hsep V)ᶜ := by
  rw [toScheme_toOver_map_diagonalChartComplementHom]
  exact (diagonalChartComplementOpens B S hS f het hsep V).range_ι

/-! ### The covering by the two pieces -/

/-- The morphism `diagonalChartHom` is a monomorphism. -/
theorem mono_diagonalChartHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    Mono (diagonalChartHom B S hS f het hsep V) := by
  refine SmallEtale.mono_of_mono_toOver_map B S hS ?_
  rw [toOver_map_diagonalChartHom]
  exact inverseImage_isClosedImmersion_le_monomorphisms B S hS _
    (isClosedImmersion_diagonalChartProj B S hS f hsep V)

/-- The morphism `diagonalChartComplementHom` is a monomorphism. -/
theorem mono_diagonalChartComplementHom (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    Mono (diagonalChartComplementHom B S hS f het hsep V) := by
  refine SmallEtale.mono_of_mono_toOver_map B S hS
    (inverseImage_isOpenImmersion_le_monomorphisms _ ?_)
  change _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map _)
  rw [toScheme_toOver_map_diagonalChartComplementHom]
  exact inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion
    (diagonalChartComplementOpens B S hS f het hsep V).ι)

/-- The image of `diagonalChartHom` is the image of the diagonal. -/
private theorem range_toScheme_toOver_map_diagonalChartHom (f : X ⟶ Y)
    (het : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map
          (diagonalChartHom B S hS f het hsep V))) =
      diagonalChartRange B S hS f hsep V := by
  exact congrArg (fun k ↦ Set.range ((BigFppfOver.toScheme B S hS).map k))
    (toOver_map_diagonalChartHom B S hS f het hsep V)

/-- The two pieces of `V` cover `V`. -/
theorem ofArrows_diagonalChartPair_mem_topology (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1) :
    Sieve.ofArrows
        (pairFamily (diagonalChart B S hS f het hsep V)
          (diagonalChartComplement B S hS f het hsep V))
        (pairHom (diagonalChartHom B S hS f het hsep V)
          (diagonalChartComplementHom B S hS f het hsep V)) ∈
      SmallEtale.topology B S hS (selfFibreSquare B S hS f).1 V := by
  refine SmallEtale.ofArrows_mem_topology B S hS (selfFibreSquare B S hS f).1 _ _ ?_
  rw [_root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS
    (selfFibreSquare B S hS f).1 _⟩
  by_cases hx : x ∈ diagonalChartRange B S hS f hsep V
  · exact ⟨true, (range_toScheme_toOver_map_diagonalChartHom B S hS f het hsep V).ge hx⟩
  · refine ⟨false, ?_⟩
    change x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map
        (diagonalChartComplementHom B S hS f het hsep V)))
    rwa [range_toScheme_toOver_map_diagonalChartComplementHom]

/-- The two pieces of `V` are disjoint: a chart that maps to both over `V` is covered by the empty
family. -/
theorem bot_mem_topology_of_diagonalChartPair (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    {Z : SmallEtale B S hS (selfFibreSquare B S hS f).1}
    (g : Z ⟶ diagonalChart B S hS f het hsep V)
    (g' : Z ⟶ diagonalChartComplement B S hS f het hsep V)
    (hg : g ≫ diagonalChartHom B S hS f het hsep V =
      g' ≫ diagonalChartComplementHom B S hS f het hsep V) :
    (⊥ : Sieve Z) ∈ SmallEtale.topology B S hS (selfFibreSquare B S hS f).1 Z := by
  refine SmallEtale.bot_mem_topology B S hS (selfFibreSquare B S hS f).1 Z ⟨fun z ↦ ?_⟩
  have hz := congrArg (fun k : Z ⟶ V ↦ ((BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map k)) z) hg
  simp only [Functor.map_comp, Scheme.Hom.comp_apply] at hz
  have hmem := (range_toScheme_toOver_map_diagonalChartHom B S hS f het hsep V).le
    ⟨((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS (selfFibreSquare B S hS f).1).map g)) z, rfl⟩
  rw [hz] at hmem
  exact (range_toScheme_toOver_map_diagonalChartComplementHom B S hS f het hsep V).le
    ⟨_, rfl⟩ hmem

/-! ### Sections over a chart -/

/-- A section over `V` of a sheaf of sets is a pair of sections over the two pieces of `V`. -/
theorem existsUnique_section_of_diagonalChartPair (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom)
    {P : (SmallEtale B S hS (selfFibreSquare B S hS f).1)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (SmallEtale.topology B S hS (selfFibreSquare B S hS f).1) P)
    (V : SmallEtale B S hS (selfFibreSquare B S hS f).1)
    (s : P.obj (op (diagonalChart B S hS f het hsep V)))
    (t : P.obj (op (diagonalChartComplement B S hS f het hsep V))) :
    ∃! x : P.obj (op V),
      P.map (diagonalChartHom B S hS f het hsep V).op x = s ∧
        P.map (diagonalChartComplementHom B S hS f het hsep V).op x = t :=
  hP.existsUnique_section_of_pair _ _
    (ofArrows_diagonalChartPair_mem_topology B S hS f het hsep V)
    (mono_diagonalChartHom B S hS f het hsep V)
    (mono_diagonalChartComplementHom B S hS f het hsep V)
    (bot_mem_topology_of_diagonalChartPair B S hS f het hsep V) s t

end AlgebraicGeometry.Space

end
