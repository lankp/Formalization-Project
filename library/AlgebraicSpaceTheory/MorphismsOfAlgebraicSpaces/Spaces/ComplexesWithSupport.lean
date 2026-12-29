/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ComplexesWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Sites.Abelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupport
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkAbelian

/-!
# Complexes of abelian sheaves supported on a closed subspace

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces over a scheme `S`. This file
constructs the derived category `D(X_étale)` of abelian sheaves on the small étale site of `X`
and its full subcategory `D_{|Z|}(X_étale)` of complexes all of whose cohomology sheaves are
supported on the point set of `Z`, and proves the sheaf-level input to the identification of
that subcategory with `D(Z_étale)`: the small étale direct image along `i` of an abelian sheaf
on `Z` is supported on `|Z|`.

## Main definitions

* `AlgebraicGeometry.Space.abelianSheaves` is the category of abelian sheaves on the small
  étale site of an algebraic space, and `AlgebraicGeometry.Space.smallEtaleDerivedCategory` is
  its derived category `D(Y_étale)`.
* `AlgebraicGeometry.Space.cohomologySupportedOn` is the property of an object of that derived
  category that all its cohomology sheaves are supported on a given subset of the point set,
  `AlgebraicGeometry.Space.smallEtaleDerivedCategoryWithSupport` is the full subcategory it cuts
  out, and `AlgebraicGeometry.Space.smallEtaleDerivedCategoryOnClosedSubspace` is the case
  `D_{|Z|}(X_étale)` of the point set of a closed immersion `i : Z ⟶ X`.
* `AlgebraicGeometry.Space.smallEtaleAbelianPushforward` is the small étale direct image of
  abelian sheaves along a representable morphism, and
  `AlgebraicGeometry.Space.chartPreimage` is the preimage of the point set of a morphism in the
  point set of an étale chart.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.bot_mem_topology`,
  `AlgebraicGeometry.Space.eq_zero_of_isEmpty_chart` and
  `AlgebraicGeometry.Space.isEmpty_smallBaseChange_of_disjoint_range`: the empty sieve covers an
  étale chart with no points, so an abelian sheaf has only the zero section there, and a chart
  of `X` whose points avoid `|Z|` has empty base change along a closed immersion `i : Z ⟶ X`.
* `AlgebraicGeometry.Space.supportOfSheaf_smallEtaleAbelianPushforward_subset`: **the support of
  a direct image.** For a closed immersion `i : Z ⟶ X` the support of `i_*G` is contained in
  `|Z|`, for every abelian sheaf `G` on `Z_étale` and in every coefficient universe. This is
  Étale Cohomology 04FX for algebraic spaces, and
  `AlgebraicGeometry.Space.isZero_stalkFunctor_smallEtaleAbelianPushforward_of_notMem` is its
  stalkwise form.
* `AlgebraicGeometry.Space.exists_geometricPoint_map_eq_of_mem_range`: a geometric point of `X`
  whose image lies in `|Z|` is the image of a geometric point of `Z`, over the same field.
* `AlgebraicGeometry.Space.pushforwardSectionsWithSupportAdjunctionOfIsClosedImmersion` is the
  adjunction `i_* ⊣ H_Z` of Stacks 0A4M with that clause discharged, and
  `AlgebraicGeometry.Space.smallEtaleAbelianPushforward_exact_of_isClosedImmersion` is the
  exactness of `i_*` which follows from it, Stacks 0A4K for a closed immersion without the
  surjectivity hypothesis under which it is otherwise carried.

## Implementation notes

The support lemmas are at a free coefficient universe `w`: the direct image is restriction along
the chart base-change functor of Stacks 03G2, part (4), so by itself it needs no sheafification
and no universe restriction at all. Everything mentioning the inverse image is at `u + 1`, the
universe in which the objects of the small étale site live; there the site carries `HasSheafify`
for abelian groups as an instance, so the inverse image is the honest functor
`CategoryTheory.Functor.sheafPullback` and not a left adjoint extracted from an existence
statement, and that is also the universe of the left-inverse clause of Stacks 04E5, part (2) and
of the stalk computation of Stacks 04K2, part (4) for abelian sheaves.
`AlgebraicGeometry.Space.smallEtale_hasSheafify_addCommGrpCat` records sheafification at the
wider universe `max (u + 1) v` as a theorem rather than an instance, as
`AlgebraicGeometry.Space.smallEtalePushforward_isRightAdjoint_abelian` does, so that it cannot
hide the general instances at the coefficient universe `u`.

The support of a direct image is computed through the *sections* description of the support of a
sheaf, Stacks 04KB, rather than through stalks. For a chart `V` of `X` and a section `σ` of
`i_*G` over `V`, the preimage of `|Z|` in the point set of `V` is closed, and every chart of `X`
over `V` whose points avoid that preimage has empty base change along `i`, hence carries only
the zero section of `i_*G`. So the complement of the preimage is contained in the largest open
zero locus of `σ` by maximality, which bounds the support of `σ` by the preimage of `|Z|`. No
geometric point is chosen, and no comparison of étale local rings at two geometric points over
one point of `|X|` -- the content of Stacks 04K0, which this tree does not carry -- is needed.

The essential-image clause is then proved stalkwise, as the source proves it for schemes. At a
geometric point of `X` lying over `|Z|` the point comes from a geometric point of `Z`, where the
inverse image already carries the unit to an isomorphism by the triangle identity and the
left-inverse clause of Stacks 04E5, part (2); at a geometric point whose image misses `|Z|` both
stalks vanish. Conservativity of the abelian stalks is obtained from parts (1) and (2) of
Stacks 04K5 for sheaves of sets, through the identification of the forgetful image of the
abelian stalk with the set-valued stalk, both being the fibre at the point of the site
determined by the geometric point.

The equivalence `D(Z_étale) ≌ D_{|Z|}(X_étale)` of Stacks 0AEI is **not** proved and no
declaration carries `@[stacks 0AEI]`. With the exactness of `i_*` above, the direct image does
induce a functor `CategoryTheory.Functor.mapDerivedCategory` on derived categories; what is
missing is generic: Mathlib records no compatibility of that construction with composition of
functors, with isomorphisms of functors, with the identity, or with adjunctions, and no
commutation with the homology functors, so the full faithfulness of the induced functor and the
identification of its essential image cannot be assembled here.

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

/-! ### Étale charts with no points -/

/-- The empty sieve is a covering sieve of an étale chart whose underlying scheme has no
points: the empty family is an fppf covering family of such a scheme, it is étale because it
is empty, and it satisfies every cardinality bound. -/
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

/-- A section of an abelian sheaf on the small étale site over an étale chart with no points
is zero: the empty sieve covers such a chart, so its group of sections is a terminal, hence
zero, object. -/
theorem eq_zero_of_isEmpty_chart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (G : Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{w}) (E : SmallEtale B S hS F)
    (hE : IsEmpty ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj E)))
    (σ : G.obj.obj (op E)) : σ = 0 := by
  have hT : IsTerminal (G.obj.obj (op E)) :=
    G.isTerminalOfBotCover E (SmallEtale.bot_mem_topology B S hS F E hE)
  have hid : (𝟙 (G.obj.obj (op E))) = 0 := hT.hom_ext _ _
  have := ConcreteCategory.congr_hom hid σ
  simpa using this

/-! ### The abelian geometric stalk through the set-valued stalk -/

/-- An object of `AddCommGrpCat` whose underlying type is a subsingleton is a zero object, and
conversely a zero object has a subsingleton underlying type. -/
theorem isZero_addCommGrpCat_iff_subsingleton (M : AddCommGrpCat.{w}) :
    IsZero M ↔ Subsingleton M := by
  refine ⟨fun hM ↦ ⟨fun a b ↦ ?_⟩, fun hM ↦ ?_⟩
  · have hid : (𝟙 M) = 0 := hM.eq_of_src _ _
    have ha : a = 0 := by simpa [AddCommGrpCat.hom_zero] using ConcreteCategory.congr_hom hid a
    have hb : b = 0 := by simpa [AddCommGrpCat.hom_zero] using ConcreteCategory.congr_hom hid b
    rw [ha, hb]
  · have := hM
    exact AddCommGrpCat.isZero_of_subsingleton M

/-! ### Base change of a chart along a closed immersion -/

variable {Z X : AlgebraicSpaces B S hS}

/-- The preimage in the point set of an étale chart of `X` of the point set of a morphism
`i : Z ⟶ X`. -/
abbrev chartPreimage (i : Z ⟶ X) (V : SmallEtale B S hS X.1) :
    Set (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))) :=
  pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.obj.hom ⁻¹'
    Set.range (pointsMap B S hS Z.1 i.hom)

/-- The preimage of the point set of a closed immersion in the point set of an étale chart is
closed, by Stacks 04CD and continuity of the map induced on point sets. -/
theorem isClosed_chartPreimage (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (V : SmallEtale B S hS X.1) : IsClosed (chartPreimage B S hS i V) :=
  (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.property i.hom hi).preimage
    (continuous_pointsMap B S hS V.obj.hom)

/-- The base change along a morphism of étale charts does not enlarge the preimage of the
point set: a point of a chart over `V` lying over the point set of `i` has image in the
preimage of that point set in `V`. -/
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

/-- An étale chart of `X` whose points avoid the point set of a closed immersion `i : Z ⟶ X`
has empty base change along `i`: by Stacks 03H4 the point set of the base-changed chart is the
preimage of the point set of `i`, and a scheme with no points is empty. -/
theorem isEmpty_smallBaseChange_of_disjoint_range (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (V : SmallEtale B S hS X.1)
    (hV : chartPreimage B S hS i V = ∅) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V))) := by
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj (hi.pullback V.obj.hom)) (yoneda.map (hi.snd V.obj.hom))) = ∅ := by
    rw [← preimage_range_pointsMap_eq_range_pointsMap_snd B S hS hi V.obj.hom]
    exact hV
  refine ⟨fun z => ?_⟩
  obtain ⟨y, -⟩ := surjective_pointsToScheme B S hS (hi.pullback V.obj.hom) z
  exact absurd (Set.mem_range_self (f := pointsMap B S hS
    (yoneda.obj (hi.pullback V.obj.hom)) (yoneda.map (hi.snd V.obj.hom))) y)
    (by rw [hrange]; exact fun h => h)

/-! ### The small étale direct image of abelian sheaves -/

/-- Abelian sheaves on the small étale site of an algebraic space. -/
abbrev abelianSheaves (Y : AlgebraicSpaces B S hS) :=
  Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{w}

/-- A section of the direct image of an abelian sheaf along a closed immersion `i : Z ⟶ X`
restricts to zero on every étale chart of `X` whose points avoid the point set of `i`. -/
theorem smallEtaleAbelianPushforward_restrict_eq_zero (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (G : abelianSheaves.{w} B S hS Z)
    {V W : SmallEtale B S hS X.1} (f : W ⟶ V)
    (hW : chartPreimage B S hS i W = ∅)
    (σ : ((smallEtaleAbelianPushforward B S hS i hi).obj G).obj.obj (op V)) :
    ((smallEtaleAbelianPushforward B S hS i hi).obj G).obj.map f.op σ = 0 :=
  eq_zero_of_isEmpty_chart B S hS G ((smallBaseChange B S hS i hi).obj W)
    (isEmpty_smallBaseChange_of_disjoint_range B S hS i hi W hW) _

/-- The complement of the preimage of the point set of a closed immersion is contained in the
largest open zero locus of every section of a direct image along it. -/
theorem compl_chartPreimage_le_largestOpenZeroLocus (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : abelianSheaves.{w} B S hS Z)
    (V : SmallEtale B S hS X.1)
    (σ : ((smallEtaleAbelianPushforward B S hS i hi.rep).obj G).obj.obj (op V)) :
    (⟨(chartPreimage B S hS i V)ᶜ, (isClosed_chartPreimage B S hS i hi V).isOpen_compl⟩ :
        TopologicalSpace.Opens _) ≤
      largestOpenZeroLocus B S hS X.1
        ((smallEtaleAbelianPushforward B S hS i hi.rep).obj G) V σ := by
  refine largestOpenZeroLocus_maximal B S hS X.1 _ V σ _ fun W f hf => ?_
  refine smallEtaleAbelianPushforward_restrict_eq_zero B S hS i hi.rep G f ?_ σ
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  exact hf y (chartPreimage_subset_preimage B S hS i f hy)

/-- **The support of a small étale direct image.** For a closed immersion `i : Z ⟶ X` of
algebraic spaces over `S` and an abelian sheaf `G` on the small étale site of `Z`, the support
of `i_*G` is contained in the point set of `Z`.

This is Étale Cohomology 04FX transported to algebraic spaces, in the form in which the
essential-image description of Stacks 04E5, part (2) uses it. The support is computed through
its sections description, Stacks 04KB: a point in the support of a section of `i_*G` over a
chart `V` lies outside the largest open zero locus of that section, hence inside the preimage
of the point set of `i`, because charts over `V` avoiding that preimage have empty base change
along `i` and so carry only the zero section. -/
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

/-! ### Geometric points lying on a closed subspace -/

/-- **A geometric point of `X` lying on a closed subspace comes from that subspace.** If the
image of a geometric point `x` of `X` lies in the point set of a closed immersion `i : Z ⟶ X`,
then `x` is the image of a geometric point of `Z` over the same algebraically closed field.

The field spectrum `T` carrying `x` meets `Z` in the base change of `i` along `x`, a closed
subscheme of `T`. It is nonempty: by Stacks 03BU some field-valued extension of `x` and of a
field-valued point of `Z` over the same point of `|X|` exists, and that extension maps into the
base change by its universal property. A nonempty closed subscheme of the spectrum of a field
is the whole spectrum, because the spectrum of a field is a single reduced point, so the base
change of `i` along `x` is an isomorphism; composing its inverse with the projection to `Z`
gives a section of `Z` over `T`, which is the required geometric point. -/
theorem exists_geometricPoint_map_eq_of_mem_range (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (x : GeometricPoint B S hS X.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Z.1 i.hom)) :
    ∃ z : GeometricPoint B S hS Z.1, geometricPointMap i.hom z = x := by
  obtain ⟨p₀, hp₀⟩ := hx
  obtain ⟨p, rfl⟩ := Quot.exists_rep p₀
  obtain ⟨r, ⟨f, hf⟩, ⟨h, hh⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS X.1
      (FieldValuedPoint.map B S hS Z.1 i.hom p) x.val).1 hp₀
  set g : yoneda.obj x.val.siteObject ⟶ X.1 := yonedaEquiv.symm x.val.value with hgdef
  have hgval : yonedaEquiv g = x.val.value := by
    rw [hgdef]
    exact yonedaEquiv.apply_symm_apply _
  have hsq : (yoneda.map f ≫ (yonedaEquiv.symm p.value :
        yoneda.obj (FieldValuedPoint.siteObject B S hS X.1
          (FieldValuedPoint.map B S hS Z.1 i.hom p)) ⟶ Z.1)) ≫ i.hom
      = yoneda.map h ≫ g := by
    have hps : yonedaEquiv (yonedaEquiv.symm p.value :
        yoneda.obj (FieldValuedPoint.siteObject B S hS X.1
          (FieldValuedPoint.map B S hS Z.1 i.hom p)) ⟶ Z.1) = p.value :=
      yonedaEquiv.apply_symm_apply _
    refine yonedaEquiv.injective ?_
    rw [Category.assoc, ← yonedaEquiv_naturality, ← yonedaEquiv_naturality, yonedaEquiv_comp,
      hps, hgval, hh]
    exact hf
  have hne : Nonempty ((BigFppfOver.toScheme B S hS).obj (hi.rep.pullback g)) := by
    have hlift : yoneda.obj r.siteObject ⟶ yoneda.obj (hi.rep.pullback g) :=
      (hi.rep.isPullback g).lift
        (yoneda.map f ≫ (yonedaEquiv.symm p.value :
          yoneda.obj (FieldValuedPoint.siteObject B S hS X.1
            (FieldValuedPoint.map B S hS Z.1 i.hom p)) ⟶ Z.1)) (yoneda.map h) hsq
    have hsrc : Nonempty ((BigFppfOver.toScheme B S hS).obj r.siteObject) :=
      ⟨(default : Spec (CommRingCat.of r.carrier))⟩
    exact ⟨(BigFppfOver.toScheme B S hS).map (yoneda.preimage hlift) hsrc.some⟩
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
  have : (BigFppfOver.toScheme B S hS).ReflectsIsomorphisms := inferInstance
  have : IsIso (hi.rep.snd g) :=
    isIso_of_reflects_iso (hi.rep.snd g) (BigFppfOver.toScheme B S hS)
  have hzhom : (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g) ≫ i.hom = g := by
    rw [Category.assoc, hi.rep.w g, ← Category.assoc, ← yoneda.map_comp, IsIso.inv_hom_id,
      yoneda.map_id, Category.id_comp]
  refine ⟨⟨{ carrier := x.val.carrier, contained := x.val.contained, toBase := x.val.toBase
             value := yonedaEquiv (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g) },
    x.property⟩, ?_⟩
  refine Subtype.ext ?_
  change FieldValuedPoint.map B S hS Z.1 i.hom _ = x.val
  have hval : i.hom.app (op x.val.siteObject)
      (yonedaEquiv (yoneda.map (inv (hi.rep.snd g)) ≫ hi.rep.fst g)) = x.val.value := by
    rw [← yonedaEquiv_comp, hzhom, hgval]
  rw [FieldValuedPoint.map]
  congr 1

end AlgebraicGeometry.Space

end
