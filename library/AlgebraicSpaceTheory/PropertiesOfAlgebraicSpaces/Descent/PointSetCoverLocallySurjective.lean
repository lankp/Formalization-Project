/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/PointSetCoverLocallySurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.StableQuasiCompactOpen
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Zariski coverings from coverings of the point set

Let `G` be a presheaf on the big fppf site of a scheme `S`. If open sets of points cover the point
space of `G` and the open subfunctors they cut out are representable, these are a Zariski covering
of `G`.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_sigmaDesc_of_range_eq_openSubspaceOfPoints`: the
  morphism from the coproduct of the representing objects is locally surjective.
* `AlgebraicGeometry.Space.presheafIsOpenMap_of_isPullback_of_etale`,
  `AlgebraicGeometry.Space.surjective_pointsMap_of_isPullback_of_surjective`: a base change of an
  étale morphism is open, and one of a surjective morphism is surjective on points.
* `AlgebraicGeometry.Space.exists_zariskiCover_affineOpens_of_chart`: the covering by the images of
  the affine opens of a chart.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section Chart

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Coverings by representable open subfunctors -/

/-- The restriction of a section $s$ of $G$ along $j : d → c$ lies in the open subfunctor cut out by
$A$ if the image of $j$ lies in the set of the points of $c$ that $s$ sends to $A$. -/
private theorem map_mem_openSubspaceOfPoints_of_range_subset
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : Set (points B S hS G)} {c d : BigFppfOver B S hS}
    (s : G.obj (Opposite.op c)) (j : d ⟶ c)
    (hj : Set.range ((BigFppfOver.toScheme B S hS).map j) ⊆ pointsToScheme B S hS c ''
      (pointsMap B S hS (yoneda.obj c) (yonedaEquiv.symm s) ⁻¹' A)) :
    G.map j.op s ∈ (openSubspaceOfPoints B S hS G A).obj (Opposite.op d) := by
  rw [mem_openSubspaceOfPoints_iff]
  rintro y ⟨v, rfl⟩
  rw [yonedaEquiv_symm_map, Quiver.Hom.unop_op, pointsMap_comp_apply]
  obtain ⟨w, hw, hwv⟩ := hj (a := pointsToScheme B S hS c
    (pointsMap B S hS (yoneda.obj d) (yoneda.map j) v))
      (by rw [pointsToScheme_pointsMap_yoneda]; exact ⟨_, rfl⟩)
  rwa [injective_pointsToScheme B S hS c hwv] at hw

/-- Let $A_i$ be open sets of points that cover the point space of a presheaf $G$, and let the open
subfunctor cut out by $A_i$ be the range of a morphism $k_i$ from a representable presheaf. Then the
morphism $∐ k_i$ is locally surjective for the fppf topology. This is a part of the proof of Tag
02W8. -/
theorem isLocallySurjective_sigmaDesc_of_range_eq_openSubspaceOfPoints
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {ι : Type u}
    (A : ι → Set (points B S hS G)) (hAopen : ∀ i, IsOpen (A i))
    (hAcov : ⋃ i, A i = Set.univ)
    {W : ι → BigFppfOver B S hS} (k : ∀ i, yoneda.obj (W i) ⟶ G)
    (hk : ∀ i, Subfunctor.range (k i) = openSubspaceOfPoints B S hS G (A i)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k) := by
  classical
  refine ⟨fun {c} s ↦ ?_⟩
  have hopen : ∀ i, IsOpen (pointsToScheme B S hS c ''
      (pointsMap B S hS (yoneda.obj c) (yonedaEquiv.symm s) ⁻¹' A i)) := fun i ↦
    (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS c _).1
      ((hAopen i).preimage (continuous_pointsMap B S hS _))
  choose d j hj hjrange _ using fun i : ι ↦ exists_restrict_bigFppfOver c ⟨_, hopen i⟩
  have hjcov : ∀ x : (BigFppfOver.toScheme B S hS).obj c,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j i)) := by
    intro x
    obtain ⟨w, hw⟩ := surjective_pointsToScheme B S hS c x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hAcov ▸ Set.mem_univ
      (pointsMap B S hS (yoneda.obj c) (yonedaEquiv.symm s) w))
    exact ⟨i, by rw [hjrange i]; exact ⟨w, hi, hw⟩⟩
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS j hj hjcov)
  rw [Sieve.generate_le_iff]
  rintro Z z ⟨i⟩
  have hmem := map_mem_openSubspaceOfPoints_of_range_subset B S hS s (j i) (hjrange i).le
  rw [← hk i] at hmem
  obtain ⟨t, ht⟩ := hmem
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W i)) i).app (Opposite.op (d i)) t, ?_⟩
  rw [← ht, ← NatTrans.comp_app_apply, Sigma.ι_comp_desc]

/-! ### Base changes of étale and of surjective morphisms -/

/-- A represented base change of an étale morphism of the site is an open map after every
represented base change (Tag 01UA). -/
theorem presheafIsOpenMap_of_isPullback_of_etale
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a c : BigFppfOver B S hS}
    {π : G ⟶ yoneda.obj a} {q : c ⟶ a} {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ G}
    {ρ : yoneda.obj V ⟶ yoneda.obj c} (sq : IsPullback g ρ π (yoneda.map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g := by
  obtain ⟨hflat, -, hlfp⟩ := Etale.iff_flat_and_formallyUnramified.1 hqe
  have _ : Flat ((BigFppfOver.toScheme B S hS).map q) := hflat
  have _ : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q) := hlfp
  have hqo : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.UniversallyOpen.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2
      (UniversallyOpen.of_flat _)
  have _ := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.UniversallyOpen.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have hle : (@_root_.AlgebraicGeometry.UniversallyOpen.{u} : MorphismProperty Scheme.{u}) ≤
      (topologically @IsOpenMap : MorphismProperty Scheme.{u}) := fun _ _ k hk ↦
    have := hk
    k.isOpenMap
  exact MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS) hle) _
    (MorphismProperty.of_isPullback sq.flip hqo)

/-- A represented base change of a surjective morphism of the site is surjective on points. -/
theorem surjective_pointsMap_of_isPullback_of_surjective
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a c : BigFppfOver B S hS}
    {π : G ⟶ yoneda.obj a} {q : c ⟶ a} {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ G}
    {ρ : yoneda.obj V ⟶ yoneda.obj c} (sq : IsPullback g ρ π (yoneda.map q))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q)) :
    Function.Surjective (pointsMap B S hS (yoneda.obj V) g) := by
  have hqs' : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqs
  have _ := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  exact isSurjective_of_presheafSurjective B S hS g
    (MorphismProperty.of_isPullback sq.flip hqs')

/-! ### The covering by the affine opens of a chart -/

/-- Let `g` be a morphism from a representable presheaf to a presheaf $G$ that is surjective on
points and open after every represented base change. If the image of each affine open of the source
cuts out a representable subfunctor, then $G$ has a Zariski covering by representable open
subfunctors, with fewer members than the cutoff of the site. This is a part of the proof of Tag
02W8. -/
theorem exists_zariskiCover_affineOpens_of_chart
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS} (g : yoneda.obj V ⟶ G)
    (hg : (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj V) g))
    (hrep : ∀ T : ((BigFppfOver.toScheme B S hS).obj V).affineOpens,
      (openSubspaceOfPoints B S hS G (pointsMap B S hS (yoneda.obj V) g ''
          (pointsToScheme B S hS V ⁻¹'
            (T : Set _)))).toFunctor.IsRepresentable) :
    ∃ ι : Type u, #ι < B.cutoff ∧
      ∃ (W : ι → BigFppfOver B S hS) (k : ∀ i, yoneda.obj (W i) ⟶ G),
        (∀ i, IsOpenImmersion B S hS (k i)) ∧
          Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k) := by
  classical
  set A : ((BigFppfOver.toScheme B S hS).obj V).affineOpens → Set (points B S hS G) :=
    fun T ↦ pointsMap B S hS (yoneda.obj V) g ''
      (pointsToScheme B S hS V ⁻¹' (T : Set _))
  have hAopen : ∀ T, IsOpen (A T) := fun T ↦
    isOpen_image_pointsMap_of_isOpen B S hS g hg T.1.isOpen
  have hAcov : ⋃ T, A T = Set.univ := by
    refine iUnion_image_pointsMap_eq_univ B S hS g hsurj _ ?_
    rw [← TopologicalSpace.Opens.coe_iSup, iSup_affineOpens_eq_top,
      TopologicalSpace.Opens.coe_top]
  have hex : ∀ T, ∃ (Wt : BigFppfOver B S hS) (kt : yoneda.obj Wt ⟶ G),
      IsOpenImmersion B S hS kt ∧
        Subfunctor.range kt = openSubspaceOfPoints B S hS G (A T) := by
    intro T
    have _ := hrep T
    refine ⟨_, (openSubspaceOfPoints B S hS G (A T)).toFunctor.reprW.hom ≫
      (openSubspaceOfPoints B S hS G (A T)).ι, ?_, ?_⟩
    · exact MorphismProperty.RespectsIso.precomp _ _ _
        (presheaf_isOpenImmersion_ι_openSubspaceOfPoints B S hS (A T) (hAopen T))
    · rw [Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
        Subfunctor.range_ι]
  choose W k hkoi hkrange using hex
  exact ⟨_, (Scheme.mk_affineOpens_le_size _).trans_lt V.left.property, W, k, hkoi,
    isLocallySurjective_sigmaDesc_of_range_eq_openSubspaceOfPoints B S hS A hAopen hAcov k hkrange⟩

end Chart

end AlgebraicGeometry.Space

end
