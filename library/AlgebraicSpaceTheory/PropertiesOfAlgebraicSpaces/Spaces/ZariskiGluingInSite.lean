/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiGluingInSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Glueing representable open subfunctors in the big fppf site

Let `F` be a sheaf on the big fppf site over `S` with a jointly locally surjective family of open
immersions `f i : yoneda.obj (X i) ⟶ F`.  The objects `X i` are glued along the fibre products `X i
×_F X j`.  If the glued scheme lies in the site, then it represents `F`.

## Main definitions

* `AlgebraicGeometry.openImmersionOver`: the open immersions of the big fppf site over `S`.
* `AlgebraicGeometry.openChartGlueData`, `AlgebraicGeometry.openChartSchemeGlueData`: the glue data
  of the family, in the site and in schemes.

## Main results

* `CategoryTheory.GlueData.oneHypercover`: glue data whose inclusions generate a covering sieve give
  a one-hypercover of the glued object.
* `AlgebraicGeometry.exists_iso_openChartGlueData`: if the glued scheme lies in the site, then it
  represents `F`.
* `AlgebraicGeometry.isRepresentable_of_openCharts`: this holds if the index type and the sizes of
  the `X i` are bounded below the cutoff of the site.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory

/-- Glue data in a site whose inclusions generate a covering sieve, and whose `V (i, j)` are the
fibre products of the inclusions, give a one-hypercover of the glued object. -/
noncomputable def GlueData.oneHypercover {C : Type*} [Category.{v} C]
    {J : GrothendieckTopology C} [HasPullbacks C] (D : CategoryTheory.GlueData C)
    [HasMulticoequalizer D.diagram]
    (hcover : Sieve.ofArrows D.U D.ι ∈ J D.glued)
    (hlim : ∀ i j, IsLimit (D.vPullbackCone i j)) : J.OneHypercover D.glued where
  I₀ := D.J
  X := D.U
  f := D.ι
  I₁ _ _ := PUnit
  Y i₁ i₂ _ := D.V (i₁, i₂)
  p₁ i₁ i₂ _ := D.f i₁ i₂
  p₂ i₁ i₂ _ := D.t i₁ i₂ ≫ D.f i₂ i₁
  w i₁ i₂ _ := by simp only [Category.assoc, CategoryTheory.GlueData.glue_condition]
  mem₀ := hcover
  mem₁ i₁ i₂ W p₁ p₂ fac := by
    refine J.superset_covering (fun T g _ ↦ ?_) (J.top_mem _)
    have ⟨φ, h₁, h₂⟩ := PullbackCone.IsLimit.lift' (hlim i₁ i₂)
      (g ≫ p₁) (g ≫ p₂) (by simpa using g ≫= fac)
    exact ⟨PUnit.unit, φ, h₁.symm, h₂.symm⟩

end CategoryTheory

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The property of a morphism of the big fppf site over `S` of being an open immersion of schemes.
-/
abbrev openImmersionOver : MorphismProperty (BigFppfOver B S hS) :=
  MorphismProperty.inverseImage (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)

variable {B S hS}

section GlueData

variable {I : Type u} {X : I → BigFppfOver B S hS}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, yoneda.obj (X i) ⟶ F}

/-- The isomorphism `X i ×_F X j ×_F X k ⟶ X j ×_F X k ×_F X i` which permutes the factors. -/
noncomputable def openChartTripleTransition
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) (i j k : I) :
    (hf i).rep.pullback₃ (f j) (f k) ⟶ (hf j).rep.pullback₃ (f k) (f i) :=
  Functor.relativelyRepresentable.lift₃ _ _ _
    (Functor.relativelyRepresentable.pullback₃.p₂ _ _ _)
    (Functor.relativelyRepresentable.pullback₃.p₃ _ _ _)
    (Functor.relativelyRepresentable.pullback₃.p₁ _ _ _)
    ((Functor.relativelyRepresentable.pullback₃.map_p₂_comp _ _ _).trans
      (Functor.relativelyRepresentable.pullback₃.map_p₃_comp _ _ _).symm)
    ((Functor.relativelyRepresentable.pullback₃.map_p₂_comp _ _ _).trans
      (Functor.relativelyRepresentable.pullback₃.map_p₁_comp _ _ _).symm)

/-- On the last two factors, `openChartTripleTransition` is the exchange of the factors of
`X i ×_F X j`. -/
theorem openChartTripleTransition_snd
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) (i j k : I) :
    openChartTripleTransition hf i j k ≫
        pullback.snd ((hf j).rep.fst' (f k)) ((hf j).rep.fst' (f i)) =
      pullback.fst ((hf i).rep.fst' (f j)) ((hf i).rep.fst' (f k)) ≫
        (hf i).rep.symmetry (hf j).rep :=
  (hf j).rep.hom_ext'
    ((Category.assoc _ _ _).trans
      ((_ ≫= Functor.relativelyRepresentable.pullback₃.snd_fst'_eq_p₁ ..).trans
        ((Functor.relativelyRepresentable.lift₃_p₁ ..).trans
          ((Category.assoc _ _ _).trans
            (_ ≫= Functor.relativelyRepresentable.symmetry_fst ..)).symm)))
    ((Category.assoc _ _ _).trans
      ((_ ≫= Functor.relativelyRepresentable.pullback₃.snd_snd_eq_p₃ ..).trans
        ((Functor.relativelyRepresentable.lift₃_p₃ ..).trans
          ((Category.assoc _ _ _).trans
            (_ ≫= Functor.relativelyRepresentable.symmetry_snd ..)).symm)))

/-- Three cyclic permutations of the factors of `X i ×_F X j ×_F X k` compose to the identity. -/
theorem openChartTripleTransition_cocycle
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) (i j k : I) :
    openChartTripleTransition hf i j k ≫ openChartTripleTransition hf j k i ≫
      openChartTripleTransition hf k i j = 𝟙 _ := by
  apply Functor.relativelyRepresentable.pullback₃.hom_ext <;>
    simp [openChartTripleTransition]

/-- The glue data in the big fppf site over `S` of a family of open immersions `f i : yoneda.obj (X
i) ⟶ F`: `U i` is `X i`, and `V (i, j)` is the fibre product `X i ×_F X j`. -/
noncomputable def openChartGlueData
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) :
    CategoryTheory.GlueData (BigFppfOver B S hS) where
  J := I
  U := X
  V := fun (i, j) ↦ (hf i).rep.pullback (f j)
  f := fun i j ↦ (hf i).rep.fst' (f j)
  f_mono := fun i j ↦
    Space.inverseImage_isOpenImmersion_le_monomorphisms _
      ((hf j).property _ _ _ ((hf i).rep.isPullback' (f j)).flip)
  f_id := fun i ↦
    MorphismProperty.isIso_fst'_self Space.inverseImage_isOpenImmersion_le_monomorphisms (hf i)
  t := fun i j ↦ (hf i).rep.symmetry (hf j).rep
  t_id := fun i ↦ by
    apply (hf i).rep.hom_ext' <;>
      simp [MorphismProperty.fst'_self_eq_snd
        Space.inverseImage_isOpenImmersion_le_monomorphisms (hf i)]
  t' := openChartTripleTransition hf
  t_fac := openChartTripleTransition_snd hf
  cocycle := openChartTripleTransition_cocycle hf

/-- The glue data of schemes given by `AlgebraicGeometry.openChartGlueData`. -/
noncomputable def openChartSchemeGlueData
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) : Scheme.GlueData.{u} where
  toGlueData := (openChartGlueData hf).mapGlueData (BigFppfOver.toScheme B S hS)
  f_open := fun i j ↦ (hf j).property _ _ _ ((hf i).rep.isPullback' (f j)).flip

/-- The glue data of `AlgebraicGeometry.openChartSchemeGlueData` are the image of
`AlgebraicGeometry.openChartGlueData` in schemes. -/
@[simp]
lemma openChartSchemeGlueData_toGlueData
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) :
    (openChartSchemeGlueData hf).toGlueData =
      (openChartGlueData hf).mapGlueData (BigFppfOver.toScheme B S hS) :=
  rfl

/-- The image in schemes of `AlgebraicGeometry.openChartGlueData` has a glued object. -/
theorem hasMulticoequalizer_mapGlueData_toScheme
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) :
    HasColimit
      ((openChartGlueData hf).mapGlueData (BigFppfOver.toScheme B S hS)).diagram.multispan :=
  inferInstanceAs (HasMulticoequalizer (openChartSchemeGlueData hf).toGlueData.diagram)

/-- The glued scheme lies in the site if the index type has cardinality below the cutoff and the
sizes of the `X i` have a common bound below the cutoff. -/
theorem openChartSchemeGlueData_size_lt_cutoff
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) (hI : #I < B.cutoff)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hcharts : ∀ i, ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ μ) :
    (openChartSchemeGlueData hf).glued.size < B.cutoff := by
  set D := openChartSchemeGlueData hf with hD
  rcases isEmpty_or_nonempty I with hI' | hI'
  · refine (size_le_aleph0_of_isEmpty D.glued ⟨fun x ↦ ?_⟩).trans_lt B.aleph0_lt_cutoff
    obtain ⟨i, -, -⟩ := D.ι_jointly_surjective x
    exact hI'.false i
  · have : Nonempty D.J := hI'
    have hsize : D.glued.size ≤ max #D.J (⨆ i : D.J, (D.U i).size) := by
      refine le_of_le_of_eq (Scheme.size_le_of_iSup_eq_top
        (fun i ↦ (D.ι i).opensRange) D.openCover.iSup_opensRange) ?_
      congr 2
      funext i
      simpa only [Scheme.Hom.image_top_eq_opensRange] using
        (Scheme.size_congr ((D.U i).topIso.symm ≪≫ (D.ι i).isoImage ⊤)).symm
    exact hsize.trans_lt (max_lt hI ((ciSup_le' hcharts).trans_lt hμ))

/-- The diagram of the glue data has a colimit in schemes, the glued scheme. -/
theorem hasColimit_openChartGlueData_comp
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) :
    HasColimit ((openChartGlueData hf).diagram.multispan ⋙
      BigFppfOver.toScheme B S hS) :=
  (hasColimit_iff_of_iso ((openChartGlueData hf).diagramIso (BigFppfOver.toScheme B S hS))).2
    (hasMulticoequalizer_mapGlueData_toScheme hf)

/-- The functor from the big fppf site over `S` to schemes creates a colimit which lies in the site.
-/
@[instance_reducible]
noncomputable def createsColimitToScheme {K : Type*} [Category K]
    (E : K ⥤ BigFppfOver B S hS) [HasColimit (E ⋙ BigFppfOver.toScheme B S hS)]
    (h : B.Contains (colimit (E ⋙ BigFppfOver.toScheme B S hS))) :
    CreatesColimit E (BigFppfOver.toScheme B S hS) := by
  have _ : HasColimit ((E ⋙ Over.forget (B.obj hS)) ⋙ B.inclusion) :=
    hasColimit_of_iso (Functor.associator E (Over.forget (B.obj hS)) B.inclusion)
  let _ : CreatesColimit (E ⋙ Over.forget (B.obj hS)) B.inclusion :=
    createsColimitFullSubcategoryInclusion _ h
  change CreatesColimit E (Over.forget (B.obj hS) ⋙ B.inclusion)
  infer_instance

/-! ### The glued object of the site -/

/-- If the glued scheme lies in the site, then the functor to schemes creates the glued object of
`AlgebraicGeometry.openChartGlueData`. -/
@[instance_reducible]
noncomputable def createsColimitOpenChartGlueData
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued) :
    CreatesColimit (openChartGlueData hf).diagram.multispan
      (BigFppfOver.toScheme B S hS) := by
  have := hasColimit_openChartGlueData_comp hf
  have := (hasColimit_iff_of_iso
    ((openChartGlueData hf).diagramIso (BigFppfOver.toScheme B S hS))).1 inferInstance
  refine createsColimitToScheme _ ?_
  change (colimit ((openChartGlueData hf).diagram.multispan ⋙
    BigFppfOver.toScheme B S hS)).size < B.cutoff
  rw [Scheme.size_congr (HasColimit.isoOfNatIso
    ((openChartGlueData hf).diagramIso (BigFppfOver.toScheme B S hS)))]
  exact hglued

/-- If the glued scheme lies in the site, then `AlgebraicGeometry.openChartGlueData` has a glued
object. -/
theorem hasMulticoequalizer_openChartGlueData_of_contains
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued) :
    HasMulticoequalizer (openChartGlueData hf).diagram :=
  have := hasColimit_openChartGlueData_comp hf
  have := createsColimitOpenChartGlueData hf hglued
  hasColimit_of_created _ (BigFppfOver.toScheme B S hS)

/-- If the glued scheme lies in the site, then the functor to schemes preserves the glued object of
`AlgebraicGeometry.openChartGlueData`. -/
theorem preservesColimit_openChartGlueData_of_contains
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued) :
    PreservesColimit (openChartGlueData hf).diagram.multispan
      (BigFppfOver.toScheme B S hS) :=
  have := hasColimit_openChartGlueData_comp hf
  have := createsColimitOpenChartGlueData hf hglued
  inferInstance

/-- If the glued scheme lies in the site, then `V (i, j)` is the fibre product of `X i` and `X j`
over the glued object. -/
noncomputable def isLimitVPullbackConeOpenChartGlueData
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram] (i j : I) :
    IsLimit ((openChartGlueData hf).vPullbackCone i j) :=
  have := hasColimit_openChartGlueData_comp hf
  have := preservesColimit_openChartGlueData_of_contains hf hglued
  (openChartGlueData hf).vPullbackConeIsLimitOfMap (BigFppfOver.toScheme B S hS) i j
    ((openChartSchemeGlueData hf).vPullbackConeIsLimit i j)

/-- If the glued scheme lies in the site, then the scheme of the glued object of the site is
isomorphic to it, compatibly with the inclusions of the `X i`. -/
theorem exists_iso_glued_of_contains
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram] :
    ∃ ε : (BigFppfOver.toScheme B S hS).obj (openChartGlueData hf).glued ≅
        (openChartSchemeGlueData hf).glued,
      ∀ i, (BigFppfOver.toScheme B S hS).map ((openChartGlueData hf).ι i) ≫ ε.hom =
        (openChartSchemeGlueData hf).ι i :=
  have := hasColimit_openChartGlueData_comp hf
  have := preservesColimit_openChartGlueData_of_contains hf hglued
  have := hasMulticoequalizer_mapGlueData_toScheme hf
  ⟨(openChartGlueData hf).gluedIso (BigFppfOver.toScheme B S hS), fun i ↦
    (openChartGlueData hf).ι_gluedIso_hom (BigFppfOver.toScheme B S hS) i⟩

/-- Morphisms `g i : X i ⟶ Y` which become the inclusions into the glued scheme under an isomorphism
of schemes are open immersions. -/
theorem isOpenImmersion_of_comp_eq_ι
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) {Y : BigFppfOver B S hS}
    {g : ∀ i, X i ⟶ Y}
    (ε : (BigFppfOver.toScheme B S hS).obj Y ≅ (openChartSchemeGlueData hf).glued)
    (hε : ∀ i, (BigFppfOver.toScheme B S hS).map (g i) ≫ ε.hom =
      (openChartSchemeGlueData hf).ι i) (i : I) :
    IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i)) := by
  have : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i) ≫ ε.hom) := by
    rw [hε i]
    exact Scheme.GlueData.ι_isOpenImmersion (openChartSchemeGlueData hf) i
  exact IsOpenImmersion.of_comp _ ε.hom

/-- Morphisms `g i : X i ⟶ Y` which become the inclusions into the glued scheme under an isomorphism
of schemes are jointly surjective. -/
theorem exists_mem_range_of_comp_eq_ι
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i)) {Y : BigFppfOver B S hS}
    {g : ∀ i, X i ⟶ Y}
    (ε : (BigFppfOver.toScheme B S hS).obj Y ≅ (openChartSchemeGlueData hf).glued)
    (hε : ∀ i, (BigFppfOver.toScheme B S hS).map (g i) ≫ ε.hom =
      (openChartSchemeGlueData hf).ι i) (y : (BigFppfOver.toScheme B S hS).obj Y) :
    ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  obtain ⟨i, z, hz⟩ := (openChartSchemeGlueData hf).ι_jointly_surjective (ε.hom y)
  refine ⟨i, z, ε.hom.isOpenEmbedding.injective ?_⟩
  exact ((Scheme.Hom.comp_apply ((BigFppfOver.toScheme B S hS).map (g i)) ε.hom z).symm.trans
    (congrArg (fun k : _ ⟶ (openChartSchemeGlueData hf).glued ↦ k z) (hε i))).trans hz

/-- If the glued scheme lies in the site, then the inclusions of the `X i` into the glued object
generate a covering sieve. -/
theorem ofArrows_mem_topology_openChartGlueData_of_contains
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram] :
    Sieve.ofArrows (openChartGlueData hf).U (openChartGlueData hf).ι ∈
      BigFppfOver.topology B S hS (openChartGlueData hf).glued := by
  obtain ⟨ε, hε⟩ := exists_iso_glued_of_contains hf hglued
  exact BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS (openChartGlueData hf).ι
    (isOpenImmersion_of_comp_eq_ι hf ε hε) (exists_mem_range_of_comp_eq_ι hf ε hε)

/-! ### The glued object represents the sheaf -/

/-- Two morphisms `a : V ⟶ X i` and `b : V ⟶ X j` with the same composite to `F` have the same
composite to the glued object. -/
theorem comp_ι_eq_comp_ι_of_comp_eq
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    [HasMulticoequalizer (openChartGlueData hf).diagram]
    {V : BigFppfOver B S hS} {i j : I} (a : V ⟶ X i) (b : V ⟶ X j)
    (h : yoneda.map a ≫ f i = yoneda.map b ≫ f j) :
    a ≫ (openChartGlueData hf).ι i = b ≫ (openChartGlueData hf).ι j := by
  let D := openChartGlueData hf
  have hstep : (hf i).rep.fst' (f j) ≫ D.ι i = (hf i).rep.snd (f j) ≫ D.ι j :=
    (D.glue_condition i j).symm.trans (by
      rw [← Category.assoc]
      exact congrArg (· ≫ D.ι j) (Functor.relativelyRepresentable.symmetry_fst _ _))
  calc a ≫ D.ι i = ((hf i).rep.lift' a b h ≫ (hf i).rep.fst' (f j)) ≫ D.ι i := by
        rw [(hf i).rep.lift'_fst]
    _ = ((hf i).rep.lift' a b h ≫ (hf i).rep.snd (f j)) ≫ D.ι j :=
        (Category.assoc _ _ _).trans ((_ ≫= hstep).trans (Category.assoc _ _ _).symm)
    _ = b ≫ D.ι j := by rw [(hf i).rep.lift'_snd]

/-- If the glued scheme lies in the site and `F` is a sheaf, then the morphisms `f i` extend to the
glued object. -/
theorem exists_desc_openChartGlueData
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram] :
    ∃ η : yoneda.obj (openChartGlueData hf).glued ⟶ F,
      ∀ i, yoneda.map ((openChartGlueData hf).ι i) ≫ η = f i := by
  let H : Sheaf (BigFppfOver.topology B S hS) (Type u) := ⟨F, hF⟩
  let D := openChartGlueData hf
  let E := D.oneHypercover (J := BigFppfOver.topology B S hS)
    (ofArrows_mem_topology_openChartGlueData_of_contains hf hglued)
    (isLimitVPullbackConeOpenChartGlueData hf hglued)
  have hcompat (i j : I) : H.obj.map (D.f i j).op (yonedaEquiv (f i)) =
      H.obj.map (D.t i j ≫ D.f j i).op (yonedaEquiv (f j)) := by
    refine (yonedaEquiv_naturality (f i) (D.f i j)).trans
      ((congrArg yonedaEquiv ?_).trans (yonedaEquiv_naturality (f j) (D.t i j ≫ D.f j i)).symm)
    change yoneda.map ((hf i).rep.fst' (f j)) ≫ f i =
      yoneda.map ((hf i).rep.symmetry (hf j).rep ≫ (hf j).rep.fst' (f i)) ≫ f j
    rw [Functor.relativelyRepresentable.symmetry_fst]
    exact ((hf i).rep.isPullback' (f j)).w
  let sec : (E.toPreOneHypercover.multicospanIndex H.obj).sections :=
    ⟨fun i ↦ yonedaEquiv (f i), by rintro ⟨⟨i, j⟩, k⟩; exact hcompat i j⟩
  refine ⟨yonedaEquiv.symm (Multifork.IsLimit.sectionsEquiv (E.isLimitMultifork H) sec),
    fun i ↦ yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact Multifork.IsLimit.sectionsEquiv_apply_val (E.isLimitMultifork H) sec i

/-- An extension of the morphisms `f i` to the glued object is locally injective. -/
private theorem isLocallyInjective_of_map_ι_comp_eq
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram]
    {η : yoneda.obj (openChartGlueData hf).glued ⟶ F}
    (hη : ∀ i, yoneda.map ((openChartGlueData hf).ι i) ≫ η = f i) :
    Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) η := by
  have hcov := ofArrows_mem_topology_openChartGlueData_of_contains hf hglued
  refine ⟨?_⟩
  rintro ⟨V⟩ (α β : V ⟶ (openChartGlueData hf).glued) h
  replace h : yoneda.map α ≫ η = yoneda.map β ≫ η := by
    refine yonedaEquiv.injective ?_
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using h
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    ((BigFppfOver.topology B S hS).intersection_covering
      ((BigFppfOver.topology B S hS).pullback_stable α hcov)
      ((BigFppfOver.topology B S hS).pullback_stable β hcov))
  rintro W γ ⟨⟨W₁, a, -, ⟨i⟩, fac₁⟩, ⟨W₂, b, -, ⟨j⟩, fac₂⟩⟩
  change γ ≫ α = γ ≫ β
  rw [← fac₁, ← fac₂]
  refine comp_ι_eq_comp_ι_of_comp_eq hf a b ?_
  have hh : yoneda.map (γ ≫ α) ≫ η = yoneda.map (γ ≫ β) ≫ η := by
    simpa only [Functor.map_comp, Category.assoc] using congrArg (fun k ↦ yoneda.map γ ≫ k) h
  rw [← fac₁, ← fac₂] at hh
  simp only [Functor.map_comp, Category.assoc] at hh
  exact (congrArg (yoneda.map a ≫ ·) (hη i)).symm.trans
    (hh.trans (congrArg (yoneda.map b ≫ ·) (hη j)))

/-- If the glued scheme lies in the site, `F` is a sheaf and the `f i` are jointly locally
surjective, then the glued object represents `F`, compatibly with the `f i`. -/
theorem exists_iso_openChartGlueData
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued)
    [HasMulticoequalizer (openChartGlueData hf).diagram] :
    ∃ e : yoneda.obj (openChartGlueData hf).glued ≅ F,
      ∀ i, yoneda.map ((openChartGlueData hf).ι i) ≫ e.hom = f i := by
  obtain ⟨η, hη⟩ := exists_desc_openChartGlueData hF hf hglued
  have hli := isLocallyInjective_of_map_ι_comp_eq hf hglued hη
  have hls : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) η := by
    let hmap (i : I) : yoneda.obj (X i) ⟶ yoneda.obj (openChartGlueData hf).glued :=
      yoneda.map ((openChartGlueData hf).ι i)
    have hfac : Sigma.desc hmap ≫ η = Sigma.desc f :=
      Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]; exact hη i
    exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ hfac
  let ηS : (⟨_, BigFppfOver.isSheaf_yoneda_obj B S hS _⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨F, hF⟩ := ObjectProperty.homMk η
  have : IsIso ηS := (Sheaf.isLocallyBijective_iff_isIso ηS).mp ⟨hli, hls⟩
  have : IsIso η := inferInstanceAs
    (IsIso ((sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)).map ηS))
  exact ⟨asIso η, hη⟩

/-- A sheaf on the big fppf site over `S` with a jointly locally surjective family of open
immersions `p i : yoneda.obj (X i) ⟶ H` is representable if the index type has cardinality below the
cutoff of the site and the sizes of the `X i` have a common bound below the cutoff. -/
theorem isRepresentable_of_openCharts (H : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (X : I → BigFppfOver B S hS) (p : ∀ i, yoneda.obj (X i) ⟶ H.obj)
    (hp : ∀ i, (openImmersionOver B S hS).presheaf (p i)) (hI : #I < B.cutoff)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hcharts : ∀ i, ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ μ)
    (hlocal : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc p)) :
    H.obj.IsRepresentable := by
  have hglued : B.Contains (openChartSchemeGlueData hp).glued :=
    openChartSchemeGlueData_size_lt_cutoff hp hI hμ hcharts
  have := hasMulticoequalizer_openChartGlueData_of_contains hp hglued
  obtain ⟨e, -⟩ := exists_iso_openChartGlueData H.property hp hlocal hglued
  exact isRepresentable_of_natIso (yoneda.obj _) e

end GlueData

end AlgebraicGeometry

end
