/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ComplexesWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkAbelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Topology.Compact.LocallyQuasiCompact

/-!
# Abelian sheaves supported on a closed subspace

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces. The support of the direct image of an
abelian sheaf on the small étale site of `Z` is contained in the points of `Z`. A geometric point of
`X` whose image is a point of `Z` is a geometric point of `Z`.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 04CA](https://stacks.math.columbia.edu/tag/04CA)
* [Stacks Project, Tag 04CD](https://stacks.math.columbia.edu/tag/04CD)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FX](https://stacks.math.columbia.edu/tag/04FX)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 0A4K](https://stacks.math.columbia.edu/tag/0A4K)
* [Stacks Project, Tag 0A4M](https://stacks.math.columbia.edu/tag/0A4M)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Empty étale charts -/

/-- The empty sieve covers an empty étale chart. -/
theorem SmallEtale.bot_mem_topology (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (E : SmallEtale B S hS F)
    (hE : IsEmpty ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj E))) :
    (⊥ : Sieve E) ∈ SmallEtale.topology B S hS F E := by
  have hE' : IsEmpty (B.inclusion.obj ((SmallEtale.toSchemes B S hS F).obj E)) := hE
  have hbotPre : (⊥ : Presieve E) ∈ SmallEtale.precoverage B S hS F E := by
    rw [SmallEtale.mem_precoverage_iff]
    refine ⟨PreZeroHypercover.empty E, by simp, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have := hE'
      simp only [AlgebraicGeometry.IsFppfCovering, Precoverage.mem_comap_iff,
        PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀_empty, Presieve.map_bot,
        Scheme.fppfPrecoverage]
      exact Scheme.bot_mem_precoverage (@Flat ⊓ @LocallyOfFinitePresentation) _
    · simp
    · have := hE'
      simp only [AlgebraicGeometry.IsEtaleCovering, PreZeroHypercover.presieve₀_map,
        PreZeroHypercover.presieve₀_empty, Presieve.map_bot, Scheme.etalePrecoverage]
      exact Scheme.bot_mem_precoverage (P := @Etale) _
  simpa using (SmallEtale.precoverage B S hS F).generate_mem_toGrothendieck hbotPre

/-- A section of an abelian sheaf over an empty étale chart is zero. -/
theorem eq_zero_of_isEmpty_chart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (G : Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{w}) (E : SmallEtale B S hS F)
    (hE : IsEmpty ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj E)))
    (σ : G.obj.obj (op E)) : σ = 0 := by
  have hT : IsTerminal (G.obj.obj (op E)) :=
    G.isTerminalOfBotCover E (SmallEtale.bot_mem_topology B S hS F E hE)
  have hid : (𝟙 (G.obj.obj (op E))) = 0 := hT.hom_ext _ _
  have := ConcreteCategory.congr_hom hid σ
  simpa using this

/-! ### Base change of a chart along a closed immersion -/

variable {Z X : AlgebraicSpaces B S hS}

/-- The points of an étale chart of `X` whose image in `X` lies in the image of `i : Z ⟶ X`. -/
abbrev chartPreimage (i : Z ⟶ X) (V : SmallEtale B S hS X.1) :
    Set (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))) :=
  pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.obj.hom ⁻¹'
    Set.range (pointsMap B S hS Z.1 i.hom)

/-- The preimage of a closed subspace in the points of an étale chart is closed. -/
theorem isClosed_chartPreimage (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (V : SmallEtale B S hS X.1) : IsClosed (chartPreimage B S hS i V) :=
  (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.property i.hom hi).preimage
    (continuous_pointsMap B S hS V.obj.hom)

/-- A morphism of étale charts maps the preimage of `Z` to the preimage of `Z`. -/
theorem chartPreimage_subset_preimage (i : Z ⟶ X) {V W : SmallEtale B S hS X.1} (f : W ⟶ V) :
    chartPreimage B S hS i W ⊆
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W))
          (yoneda.map ((SmallEtale.toOver B S hS X.1).map f)) ⁻¹'
        chartPreimage B S hS i V := by
  intro y hy
  have hw : yoneda.map ((SmallEtale.toOver B S hS X.1).map f) ≫ V.obj.hom = W.obj.hom :=
    CostructuredArrow.w f.hom
  simp only [Set.mem_preimage, chartPreimage] at hy ⊢
  rw [← hw, pointsMap_comp] at hy
  exact hy

/-- If no point of an étale chart of `X` lies in the image of `i : Z ⟶ X`, then the base change of
the chart along `i` is empty. -/
theorem isEmpty_smallBaseChange_of_disjoint_range (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (V : SmallEtale B S hS X.1)
    (hV : chartPreimage B S hS i V = ∅) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V))) := by
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj (hi.pullback V.obj.hom)) (yoneda.map (hi.snd V.obj.hom))) = ∅ := by
    rw [← preimage_range_pointsMap_eq_range_pointsMap_snd B S hS hi V.obj.hom]
    exact hV
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨y, -⟩ := surjective_pointsToScheme B S hS (hi.pullback V.obj.hom) z
  exact absurd (Set.mem_range_self (f := pointsMap B S hS
    (yoneda.obj (hi.pullback V.obj.hom)) (yoneda.map (hi.snd V.obj.hom))) y)
    (by rw [hrange]; exact fun h ↦ h)

/-! ### The small étale direct image of abelian sheaves -/

/-- The abelian sheaves on the small étale site of an algebraic space. -/
abbrev abelianSheaves (Y : AlgebraicSpaces B S hS) :=
  Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{w}

/-- A section of the direct image of an abelian sheaf along `i : Z ⟶ X` restricts to zero on every
étale chart that does not meet `Z`. -/
theorem smallEtaleAbelianPushforward_restrict_eq_zero (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (G : abelianSheaves.{w} B S hS Z)
    {V W : SmallEtale B S hS X.1} (f : W ⟶ V)
    (hW : chartPreimage B S hS i W = ∅)
    (σ : ((smallEtaleAbelianPushforward B S hS i hi).obj G).obj.obj (op V)) :
    ((smallEtaleAbelianPushforward B S hS i hi).obj G).obj.map f.op σ = 0 :=
  eq_zero_of_isEmpty_chart B S hS G ((smallBaseChange B S hS i hi).obj W)
    (isEmpty_smallBaseChange_of_disjoint_range B S hS i hi W hW) _

/-- A section of a direct image along `i : Z ⟶ X` is zero on the complement of `Z`. -/
theorem compl_chartPreimage_le_largestOpenZeroLocus (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : abelianSheaves.{w} B S hS Z)
    (V : SmallEtale B S hS X.1)
    (σ : ((smallEtaleAbelianPushforward B S hS i hi.rep).obj G).obj.obj (op V)) :
    (⟨(chartPreimage B S hS i V)ᶜ, (isClosed_chartPreimage B S hS i hi V).isOpen_compl⟩ :
        TopologicalSpace.Opens _) ≤
      largestOpenZeroLocus B S hS X.1
        ((smallEtaleAbelianPushforward B S hS i hi.rep).obj G) V σ := by
  refine largestOpenZeroLocus_maximal B S hS X.1 _ V σ _ fun W f hf ↦ ?_
  refine smallEtaleAbelianPushforward_restrict_eq_zero B S hS i hi.rep G f ?_ σ
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  exact hf y (chartPreimage_subset_preimage B S hS i f hy)

/-- Let `i : Z ⟶ X` be a closed immersion and `G` an abelian sheaf on the small étale site of `Z`.
The support of `i_*G` is contained in the points of `Z`. -/
theorem supportOfSheaf_smallEtaleAbelianPushforward_subset (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : abelianSheaves.{w} B S hS Z) :
    supportOfSheaf B S hS X.1 ((smallEtaleAbelianPushforward B S hS i hi.rep).obj G) ⊆
      Set.range (pointsMap B S hS Z.1 i.hom) := by
  rw [supportOfSheaf_eq_iUnion_image_supportOfSection B S hS X.1 X.property]
  simp only [Set.iUnion_subset_iff]
  intro V σ y hy
  obtain ⟨v, hv, rfl⟩ := hy
  by_contra hmem
  exact hv ((compl_chartPreimage_le_largestOpenZeroLocus B S hS i hi G V σ) hmem)

/-! ### Geometric points of a closed subspace -/

/-- If the image of a geometric point `x` of `X` lies in the image of a representable morphism
`i : Z ⟶ X`, then the base change of `Z` along `x` is not empty. -/
private theorem nonempty_pullback_of_image_mem_range (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (x : GeometricPoint B S hS X.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Z.1 i.hom)) :
    Nonempty ((BigFppfOver.toScheme B S hS).obj (hi.pullback (yonedaEquiv.symm x.val.value))) := by
  obtain ⟨p₀, hp₀⟩ := hx
  obtain ⟨p, rfl⟩ := Quot.exists_rep p₀
  obtain ⟨r, ⟨f, hf⟩, ⟨h, hh⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS X.1
      (FieldValuedPoint.map B S hS Z.1 i.hom p) x.val).1 hp₀
  let q : yoneda.obj (FieldValuedPoint.siteObject B S hS X.1
      (FieldValuedPoint.map B S hS Z.1 i.hom p)) ⟶ Z.1 := yonedaEquiv.symm p.value
  have hq : yonedaEquiv q = p.value := yonedaEquiv.apply_symm_apply _
  have hsq : (yoneda.map f ≫ q) ≫ i.hom = yoneda.map h ≫ yonedaEquiv.symm x.val.value := by
    refine yonedaEquiv.injective ?_
    rw [Category.assoc, ← yonedaEquiv_naturality, ← yonedaEquiv_naturality, yonedaEquiv_comp,
      hq, Equiv.apply_symm_apply, hh]
    exact hf
  have hsrc : Nonempty ((BigFppfOver.toScheme B S hS).obj r.siteObject) :=
    ⟨(default : Spec (CommRingCat.of r.carrier))⟩
  exact ⟨(BigFppfOver.toScheme B S hS).map (hi.lift (yoneda.map f ≫ q) h hsq) hsrc.some⟩

/-- The base change of a closed immersion along a geometric point is an isomorphism if it is not
empty. -/
private theorem isIso_snd_of_nonempty_pullback (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (x : GeometricPoint B S hS X.1)
    (g : yoneda.obj x.val.siteObject ⟶ X.1)
    (hne : Nonempty ((BigFppfOver.toScheme B S hS).obj (hi.rep.pullback g))) :
    IsIso (hi.rep.snd g) := by
  have hci : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd g)) := hi.property_snd g
  have hsub : Subsingleton ((BigFppfOver.toScheme B S hS).obj x.val.siteObject) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of x.val.carrier)))
  have hred : IsReduced ((BigFppfOver.toScheme B S hS).obj x.val.siteObject) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of x.val.carrier)))
  have hsurj : AlgebraicGeometry.Surjective
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd g)) :=
    ⟨fun y ↦ ⟨hne.some, Subsingleton.elim _ _⟩⟩
  have hiso : IsIso ((BigFppfOver.toScheme B S hS).map (hi.rep.snd g)) :=
    isIso_of_isClosedImmersion_of_surjective _
  exact isIso_of_reflects_iso (hi.rep.snd g) (BigFppfOver.toScheme B S hS)
/-- Let `i : Z ⟶ X` be a closed immersion. A geometric point of `X` whose image lies in `Z` is the
image of a geometric point of `Z`. -/
theorem exists_geometricPoint_map_eq_of_mem_range (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (x : GeometricPoint B S hS X.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Z.1 i.hom)) :
    ∃ z : GeometricPoint B S hS Z.1, geometricPointMap i.hom z = x := by
  let g : yoneda.obj x.val.siteObject ⟶ X.1 := yonedaEquiv.symm x.val.value
  have : IsIso (hi.rep.snd g) := isIso_snd_of_nonempty_pullback B S hS i hi x g
    (nonempty_pullback_of_image_mem_range B S hS i hi.rep x hx)
  have hzhom : (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g) ≫ i.hom = g := by
    rw [Category.assoc, hi.rep.w g, ← Category.assoc, ← yoneda.map_comp, IsIso.inv_hom_id,
      yoneda.map_id, Category.id_comp]
  refine ⟨⟨{ carrier := x.val.carrier, contained := x.val.contained, toBase := x.val.toBase
             value := yonedaEquiv (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g) },
    x.property⟩, Subtype.ext ?_⟩
  change FieldValuedPoint.map B S hS Z.1 i.hom _ = x.val
  have hval : i.hom.app (op x.val.siteObject)
      (yonedaEquiv (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g)) = x.val.value := by
    rw [← yonedaEquiv_comp, hzhom, Equiv.apply_symm_apply]
  rw [FieldValuedPoint.map]
  congr 1

end AlgebraicGeometry.Space

end
