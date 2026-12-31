/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness

/-!
# The support of a sheaf and of a section on the small étale site

Let `F` be an abelian sheaf on the small étale site of a presheaf `X` on the big fppf site over `S`.
The support of a section over an étale chart is the complement of the largest open subset on which
the section is zero.  The support of `F` is the set of points of `X` with a geometric point above
them at which the stalk is nonzero.

## Main definitions

* `AlgebraicGeometry.Space.ImageInOpen`: the image of a morphism of charts lies in a set of points.
* `AlgebraicGeometry.Space.largestOpenZeroLocus`: the largest open subset on which a section is
  zero.
* `AlgebraicGeometry.Space.supportOfSection`: the support of a section.
* `AlgebraicGeometry.Space.supportOfSheaf`: the support of a sheaf.

## Main results

* `AlgebraicGeometry.Space.largestOpenZeroLocus_restrict_iff`: a section is zero on a chart exactly
  when the image of the chart lies in the largest open zero locus.
* `AlgebraicGeometry.Space.largestOpenZeroLocus_maximal`: the largest open zero locus is maximal.
* `AlgebraicGeometry.Space.supportOfSection_add_subset`: the support of a sum lies in the union of
  the supports.
* `AlgebraicGeometry.Space.supportOfSection_restrict`: the support of a restriction is the preimage
  of the support.
* `AlgebraicGeometry.Space.supportOfSection_map_subset`,
  `AlgebraicGeometry.Space.supportOfSheaf_subset_of_mono`: the behaviour of supports under morphisms
  of sheaves.

## Implementation notes

The support of a sheaf uses the stalk of sets, so that the universe of the abelian groups is
arbitrary.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

attribute [local instance] pointTopology

/-- The image of the morphism `f : V ⟶ U` of étale charts lies in the set `W` of points of `U`. -/
def ImageInOpen {U : SmallEtale B S hS X}
    (W : Set (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))))
    {V : SmallEtale B S hS X} (f : V ⟶ U) : Prop :=
  ∀ y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V)),
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
      (yoneda.map ((SmallEtale.toOver B S hS X).map f)) y ∈ W

/-- Every morphism of étale charts is étale as a morphism of the represented presheaves. -/
theorem presheaf_etale_toOver_map {U V : SmallEtale B S hS X} (f : V ⟶ U) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (yoneda.map ((SmallEtale.toOver B S hS X).map f)) :=
  SmallEtale.presheaf_etale_yoneda_map B S hS ((SmallEtale.toOver B S hS X).map f)
    V.property U.property (CostructuredArrow.w f.hom)

/-- The set of points of `U` in the image of an étale chart over `U` on which the section `σ` is
zero. -/
def zeroImages (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    Set (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))) :=
  {x | ∃ (V : SmallEtale B S hS X) (f : V ⟶ U), F.obj.map f.op σ = 0 ∧
    ∃ y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V)),
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
        (yoneda.map ((SmallEtale.toOver B S hS X).map f)) y = x}

/-- The set `zeroImages` is open. -/
theorem isOpen_zeroImages (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    IsOpen (zeroImages B S hS X F U σ) := by
  rw [show zeroImages B S hS X F U σ =
      ⋃ V : SmallEtale B S hS X, ⋃ f : V ⟶ U,
        {x | F.obj.map f.op σ = 0 ∧ x ∈ Set.range
          (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
            (yoneda.map ((SmallEtale.toOver B S hS X).map f)))} by
    ext x
    simp only [zeroImages, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]]
  refine isOpen_iUnion fun V ↦ isOpen_iUnion fun f ↦ ?_
  by_cases hf : F.obj.map f.op σ = 0
  · simp only [hf, true_and]
    exact (isOpenMap_pointsMap_of_presheafEtale B S hS
      (yoneda.map ((SmallEtale.toOver B S hS X).map f))
      (presheaf_etale_toOver_map B S hS X f)).isOpen_range
  · simp [hf]

/-- The restriction along a composite is the iterated restriction. -/
private theorem map_comp_op_apply {C : Type*} [Category C] (F : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (σ : F.obj (op U)) :
    F.map (g ≫ f).op σ = F.map g.op (F.map f.op σ) := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

/-- A section over an étale chart is zero if its restrictions to the members of a covering are zero.
-/
theorem section_zero_of_covering
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (V : SmallEtale B S hS X) (E : PreZeroHypercover.{u + 1} V)
    (hE : SmallEtale.IsCovering B S hS X ⟨V, E⟩)
    (s : F.obj.obj (op V)) (hz : ∀ i, F.obj.map (E.f i).op s = 0) :
    s = 0 := by
  have htop : Sieve.generate E.presieve₀ ∈ SmallEtale.topology B S hS X V := by
    rw [Precoverage.mem_toGrothendieck_iff]
    exact Precoverage.Saturate.of V E.presieve₀
      ((SmallEtale.mem_precoverage_iff B S hS X).2 ⟨E, rfl, hE⟩)
  refine F.property.isSeparated V (Sieve.generate E.presieve₀) htop s 0 ?_
  rintro Y g ⟨Z, k, hk, ⟨i⟩, rfl⟩
  rw [map_comp_op_apply, hz i]
  simp

/-- A section `σ` over `U` is zero on every chart whose image lies in `zeroImages σ`. -/
theorem eq_zero_of_imageInOpen_zeroImages
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (V : SmallEtale B S hS X) (f : V ⟶ U)
    (himage : ImageInOpen B S hS X (zeroImages B S hS X F U σ) f) :
    F.obj.map f.op σ = 0 := by
  let R : Sieve V :=
    { arrows := fun Z g ↦ F.obj.map g.op (F.obj.map f.op σ) = 0
      downward_closed := fun {Y Z g} hg h ↦ by rw [map_comp_op_apply, hg, map_zero] }
  have hR : R ∈ SmallEtale.topology B S hS X V := by
    refine smallEtale_sieve_of_pointwise_covering B S hS X V R fun x ↦ ?_
    obtain ⟨q, rfl⟩ := surjective_pointsToScheme B S hS _ x
    obtain ⟨Z, g, hg, z, hz⟩ := himage q
    obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS
      (((IsPullback.of_hasPullback f g).map (SmallEtale.toOver B S hS X)).map yoneda) q z hz.symm
    refine ⟨pullback f g, pullback.fst f g, ?_, pointsToScheme B S hS _ w,
      (pointsToScheme_pointsMap_yoneda B S hS _ w).symm.trans (congrArg _ hw)⟩
    change F.obj.map (pullback.fst f g).op (F.obj.map f.op σ) = 0
    rw [← map_comp_op_apply, pullback.condition, map_comp_op_apply, hg, map_zero]
  refine F.property.isSeparated V R hR _ 0 fun Z g hg ↦ ?_
  exact Eq.trans hg (map_zero _).symm

/-- Let `W` be an open set of points of `U` such that `σ` is zero on every chart whose image lies in
`W`. Then `W` is contained in `zeroImages σ`. -/
theorem le_zeroImages_of_forall_imageInOpen
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (W : TopologicalSpace.Opens
      (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))))
    (hW : ∀ (V : SmallEtale B S hS X) (f : V ⟶ U),
      ImageInOpen B S hS X W.1 f → F.obj.map f.op σ = 0) :
    W.1 ⊆ zeroImages B S hS X F U σ := by
  intro x hx
  let A := (SmallEtale.toOver B S hS X).obj U
  let O : ((BigFppfOver.toScheme B S hS).obj A).Opens :=
    ⟨pointsToScheme B S hS A '' W.1,
      (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS A W.1).1 W.2⟩
  have hmem (q : points B S hS (yoneda.obj A)) : q ∈ W.1 ↔ pointsToScheme B S hS A q ∈ O :=
    (injective_pointsToScheme B S hS A).mem_set_image.symm
  let j := openChartInclusion B S hS X U O
  have hrange := range_toScheme_map_openChartInclusion B S hS X U O
  have himage : ImageInOpen B S hS X W.1 j := fun y ↦ (hmem _).2 (by
    rw [pointsToScheme_pointsMap_yoneda B S hS ((SmallEtale.toOver B S hS X).map j) y]
    exact hrange.le ⟨_, rfl⟩)
  obtain ⟨y, hy⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS
    ((SmallEtale.toOver B S hS X).map j) x (hrange.ge ((hmem x).1 hx))
  exact ⟨openChart B S hS X U O, j, hW _ j himage, y, hy⟩

/-! ### The support of a section -/

/-- The largest open subset of an étale chart on which a section of an abelian sheaf is zero. -/
def largestOpenZeroLocus (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    TopologicalSpace.Opens
      (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))) :=
  ⟨zeroImages B S hS X F U σ, isOpen_zeroImages B S hS X F U σ⟩

/-- The largest open zero locus of a section is the set `zeroImages`. -/
@[simp]
theorem coe_largestOpenZeroLocus
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    (largestOpenZeroLocus B S hS X F U σ).1 = zeroImages B S hS X F U σ := rfl

/-- The restriction of a section to an étale chart is zero exactly when the image of the chart lies
in the largest open zero locus. -/
theorem largestOpenZeroLocus_restrict_iff
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (V : SmallEtale B S hS X) (f : V ⟶ U) :
    F.obj.map f.op σ = 0 ↔
      ImageInOpen B S hS X (largestOpenZeroLocus B S hS X F U σ).1 f :=
  ⟨fun hzero y ↦ ⟨V, f, hzero, y, rfl⟩,
    eq_zero_of_imageInOpen_zeroImages B S hS X F U σ V f⟩

/-- Every open set on which a section is zero is contained in the largest open zero locus. -/
theorem largestOpenZeroLocus_maximal
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    ∀ W : TopologicalSpace.Opens
        (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))),
      (∀ (V : SmallEtale B S hS X) (f : V ⟶ U),
        ImageInOpen B S hS X W.1 f → F.obj.map f.op σ = 0) →
      W ≤ largestOpenZeroLocus B S hS X F U σ :=
  le_zeroImages_of_forall_imageInOpen B S hS X F U σ

/-- The support of a section of an abelian sheaf over an étale chart: the complement of the largest
open subset on which the section is zero. -/
@[stacks 04KA "support of a section", sga "4 VIII 6.6" "support of a section"]
abbrev supportOfSection (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    Set (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))) :=
  (largestOpenZeroLocus B S hS X F U σ).1ᶜ

/-- A point lies in the support of a section exactly when it is not in the largest open zero locus.
-/
@[simp]
theorem mem_supportOfSection_iff
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (x : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))) :
    x ∈ supportOfSection B S hS X F U σ ↔
      x ∉ (largestOpenZeroLocus B S hS X F U σ).1 :=
  Set.mem_compl_iff _ _

/-! ### Supports and operations on sections -/

/-- If every restriction which is zero on `σ` is zero on `τ`, then the largest open zero locus of
`σ` is contained in that of `τ`. -/
theorem largestOpenZeroLocus_mono_of_restrict
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ τ : F.obj.obj (op U))
    (h : ∀ (V : SmallEtale B S hS X) (f : V ⟶ U),
      F.obj.map f.op σ = 0 → F.obj.map f.op τ = 0) :
    largestOpenZeroLocus B S hS X F U σ ≤ largestOpenZeroLocus B S hS X F U τ :=
  largestOpenZeroLocus_maximal B S hS X F U τ _ fun V f hf ↦
    h V f ((largestOpenZeroLocus_restrict_iff B S hS X F U σ V f).2 hf)

/-- If every restriction which is zero on `σ` and `τ` is zero on `ρ`, then the intersection of the
largest open zero loci of `σ` and `τ` is contained in that of `ρ`. -/
theorem largestOpenZeroLocus_inf_le_of_restrict
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ τ ρ : F.obj.obj (op U))
    (h : ∀ (V : SmallEtale B S hS X) (f : V ⟶ U),
      F.obj.map f.op σ = 0 → F.obj.map f.op τ = 0 → F.obj.map f.op ρ = 0) :
    largestOpenZeroLocus B S hS X F U σ ⊓ largestOpenZeroLocus B S hS X F U τ ≤
      largestOpenZeroLocus B S hS X F U ρ :=
  largestOpenZeroLocus_maximal B S hS X F U ρ _ fun V f hf ↦
    h V f
      ((largestOpenZeroLocus_restrict_iff B S hS X F U σ V f).2 fun y ↦ (hf y).1)
      ((largestOpenZeroLocus_restrict_iff B S hS X F U τ V f).2 fun y ↦ (hf y).2)

/-- If every restriction which is zero on `σ` is zero on `τ`, then the support of `τ` is contained
in that of `σ`. -/
theorem supportOfSection_subset_of_restrict
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ τ : F.obj.obj (op U))
    (h : ∀ (V : SmallEtale B S hS X) (f : V ⟶ U),
      F.obj.map f.op σ = 0 → F.obj.map f.op τ = 0) :
    supportOfSection B S hS X F U τ ⊆ supportOfSection B S hS X F U σ :=
  Set.compl_subset_compl.2 (largestOpenZeroLocus_mono_of_restrict B S hS X F U σ τ h)

/-- The support of the zero section is empty. -/
@[simp]
theorem supportOfSection_zero
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) :
    supportOfSection B S hS X F U 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  refine hx (largestOpenZeroLocus_maximal B S hS X F U 0 ⊤ (fun _ _ _ ↦ by simp) ?_)
  exact Set.mem_univ x

/-- The support of a sum is contained in the union of the supports. -/
@[stacks 04KB "support_sum"]
theorem supportOfSection_add_subset
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ τ : F.obj.obj (op U)) :
    supportOfSection B S hS X F U (σ + τ) ⊆
      supportOfSection B S hS X F U σ ∪ supportOfSection B S hS X F U τ := by
  have h := largestOpenZeroLocus_inf_le_of_restrict B S hS X F U σ τ (σ + τ)
    fun V f hσ hτ ↦ by rw [map_add, hσ, hτ, add_zero]
  intro x hx
  by_contra hmem
  simp only [Set.mem_union, not_or, mem_supportOfSection_iff, not_not] at hmem
  exact hx (h ⟨hmem.1, hmem.2⟩)

/-- The support of the image of a section under a morphism of abelian sheaves is contained in the
support of the section. -/
@[stacks 04KB "support_image_section"]
theorem supportOfSection_map_subset
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}} (φ : F ⟶ G)
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) :
    supportOfSection B S hS X G U (φ.hom.app (op U) σ) ⊆
      supportOfSection B S hS X F U σ :=
  Set.compl_subset_compl.2 <|
    largestOpenZeroLocus_maximal B S hS X G U (φ.hom.app (op U) σ) _ fun V f hf ↦ by
      rw [← NatTrans.naturality_apply φ.hom f.op σ,
        (largestOpenZeroLocus_restrict_iff B S hS X F U σ V f).2 hf, map_zero]

/-- The set `zeroImages` of a restriction is the preimage of that of the section. -/
theorem zeroImages_restrict
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (V : SmallEtale B S hS X) (f : V ⟶ U) :
    zeroImages B S hS X F V (F.obj.map f.op σ) =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
        (yoneda.map ((SmallEtale.toOver B S hS X).map f)) ⁻¹'
          zeroImages B S hS X F U σ := by
  refine subset_antisymm ?_ ?_
  · rintro y ⟨V', g, hg, z, rfl⟩
    exact ⟨V', g ≫ f, by rw [map_comp_op_apply, hg], z, by
      rw [Functor.map_comp, Functor.map_comp, pointsMap_comp_apply]⟩
  · have hopen : IsOpen (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
        (yoneda.map ((SmallEtale.toOver B S hS X).map f)) ⁻¹'
          (largestOpenZeroLocus B S hS X F U σ).1) :=
      (continuous_pointsMap B S hS
        (yoneda.map ((SmallEtale.toOver B S hS X).map f))).isOpen_preimage _
        (largestOpenZeroLocus B S hS X F U σ).2
    exact largestOpenZeroLocus_maximal B S hS X F V (F.obj.map f.op σ)
      ⟨_, hopen⟩ fun V' g hg ↦ by
        have hzero : F.obj.map (g ≫ f).op σ = 0 :=
          (largestOpenZeroLocus_restrict_iff B S hS X F U σ V' (g ≫ f)).2 fun y ↦ by
            rw [Functor.map_comp, Functor.map_comp, pointsMap_comp_apply]
            exact hg y
        rwa [map_comp_op_apply] at hzero

/-- The support of a restriction is the preimage of the support. -/
theorem supportOfSection_restrict
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U))
    (V : SmallEtale B S hS X) (f : V ⟶ U) :
    supportOfSection B S hS X F V (F.obj.map f.op σ) =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj V))
        (yoneda.map ((SmallEtale.toOver B S hS X).map f)) ⁻¹'
          supportOfSection B S hS X F U σ :=
  congrArg (fun T ↦ Tᶜ) (zeroImages_restrict B S hS X F U σ V f)

/-- A covering of an étale chart is jointly surjective on points. -/
theorem exists_pointsMap_eq_of_isCovering
    (U : SmallEtale B S hS X) (E : PreZeroHypercover.{u + 1} U)
    (hE : SmallEtale.IsCovering B S hS X ⟨U, E⟩)
    (x : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U))) :
    ∃ (i : E.I₀)
      (y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj (E.X i)))),
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj (E.X i)))
        (yoneda.map ((SmallEtale.toOver B S hS X).map (E.f i))) y = x := by
  obtain ⟨i, y₀, hy₀⟩ := ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale)
    ((E.map (SmallEtale.toSchemes B S hS X)).map B.inclusion)).1 hE.2).1
      (pointsToScheme B S hS ((SmallEtale.toOver B S hS X).obj U) x)
  obtain ⟨y, rfl⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X).obj (E.X i)) y₀
  exact ⟨i, y, (injective_pointsToScheme B S hS _)
    ((pointsToScheme_pointsMap_yoneda B S hS _ y).trans hy₀)⟩

/-! ### The support of a sheaf -/

/-- The support of an abelian sheaf on the small étale site: the set of points with a geometric
point above them at which the stalk is nonzero. -/
@[stacks 04KA "support of a sheaf", sga "4 VIII 6.6" "support of a sheaf"]
def supportOfSheaf (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}) :
    Set (points B S hS X) :=
  {x | ∃ p : GeometricPoint B S hS X, p.LiesOver x ∧
    ¬ Subsingleton (stalkSet p (F.obj ⋙ forget AddCommGrpCat.{v}))}

/-- A point lies in the support of a sheaf exactly when the stalk at some geometric point above it
is nonzero. -/
@[simp]
theorem mem_supportOfSheaf_iff_exists
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}) (x : points B S hS X) :
    x ∈ supportOfSheaf B S hS X F ↔
      ∃ p : GeometricPoint B S hS X, p.LiesOver x ∧
        ¬ Subsingleton (stalkSet p (F.obj ⋙ forget AddCommGrpCat.{v})) :=
  Iff.rfl

/-- Let `f : F ⟶ G` be a monomorphism of abelian sheaves on the small étale site of an algebraic
space. Then the support of `F` is contained in that of `G`. -/
@[stacks 04KB "support_injection"]
theorem supportOfSheaf_subset_of_mono (hX : IsAlgebraicSpace B S hS X)
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}} (f : F ⟶ G) [Mono f] :
    supportOfSheaf B S hS X F ⊆ supportOfSheaf B S hS X G := by
  intro x hx
  rw [mem_supportOfSheaf_iff_exists] at hx ⊢
  obtain ⟨p, hp, hF⟩ := hx
  set fSet := (sheafCompose (SmallEtale.topology B S hS X) (forget AddCommGrpCat.{v})).map f
  have hinj : ∀ U : SmallEtale B S hS X, Function.Injective (fSet.hom.app (op U)) := by
    intro U a b hab
    have hm : Mono (f.hom.app (op U)) :=
      (NatTrans.mono_iff_mono_app _).1
        (Functor.map_mono (sheafToPresheaf _ AddCommGrpCat.{v}) f) _
    exact (AddCommGrpCat.mono_iff_injective _).1 hm hab
  refine ⟨p, hp, fun hG ↦ hF ⟨fun a b ↦ ?_⟩⟩
  exact (injective_iff_stalkSetMap_injective B S hS X hX fSet).1 hinj p (hG.elim _ _)

end AlgebraicGeometry.Space

end
