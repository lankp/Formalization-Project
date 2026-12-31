/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleEnlargementOfOpen/PointsAndDensity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOpenEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import Preliminaries.Topology.Constructible.Homeomorph
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import SchemeTheory.PropertiesOfSchemes.GenericPoints

/-!
# Dense affine open subspaces of Noetherian algebraic spaces

## Main results

* `AlgebraicGeometry.Space.exists_dense_affine_openImmersion`: every open subspace of a Noetherian
  algebraic space has a dense open subspace represented by an affine scheme.
* `AlgebraicGeometry.Space.factorsThrough_isOpenImmersion`: a morphism factors through an open
  immersion if its image on points lies in that of the immersion.
* `AlgebraicGeometry.Space.mem_range_pointsMap_or_of_iso_coprod`: the points of a disjoint union of
  two schemes.

## References

* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 0F4C](https://stacks.math.columbia.edu/tag/0F4C)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let $Z$ be a subfunctor of $X$ whose inclusion lifts to $g \colon Z \to Y$ along
$f \colon Y \to X$, such that the inclusion of $f^{-1}(Z)$ factors through $g$.  Then
$f^{-1}(Z) \to Z$ is an isomorphism. -/
theorem isIso_fromPreimage_of_section {C : Type*} [Category C] {X Y : C ⥤ Type u}
    (f : Y ⟶ X) (Z : Subfunctor X) (g : Z.toFunctor ⟶ Y) (hg : g ≫ f = Z.ι)
    (hng : Z.fromPreimage f ≫ g = (Z.preimage f).ι) : IsIso (Z.fromPreimage f) := by
  have hn := CategoryTheory.Subfunctor.isPullback_preimage f Z
  let s : Z.toFunctor ⟶ (Z.preimage f).toFunctor := hn.lift (𝟙 _) g (by simpa using hg.symm)
  have hsn : s ≫ Z.fromPreimage f = 𝟙 _ := hn.lift_fst _ _ _
  have hsi : s ≫ (Z.preimage f).ι = g := hn.lift_snd _ _ _
  refine ⟨⟨s, hn.hom_ext ?_ ?_, hsn⟩⟩
  · simp only [Category.assoc, hsn, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, hsi, hng, Category.id_comp]

/-- Let $i \colon F \to G$ be an open immersion and $f \colon H \to G$ a morphism of algebraic
spaces with $|f|(|H|) \subseteq |i|(|F|)$. Then $f$ factors through $i$. -/
theorem factorsThrough_isOpenImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : IsAlgebraicSpace B S hS G) (hH : IsAlgebraicSpace B S hS H)
    (i : F ⟶ G) (hi : IsOpenImmersion B S hS i) (f : H ⟶ G)
    (hpoints : Set.range (pointsMap B S hS H f) ⊆ Set.range (pointsMap B S hS F i)) :
    ∃ g : H ⟶ F, g ≫ i = f := by
  let : Mono i := mono_of_isOpenImmersion B S hS i hi
  let R := Subfunctor.range i
  let P := MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have hi' : inv (Subfunctor.toRange i) ≫ i = R.ι :=
    (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι i).symm
  have hRopen : IsOpenImmersion B S hS R.ι := by
    rw [← hi']
    exact MorphismProperty.RespectsIso.precomp P (inv (Subfunctor.toRange i)) i hi
  have hR : IsOpenSubspace B S hS R :=
    ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS R.ι hRopen.1 hG, hRopen⟩
  have hsubset : Set.range (pointsMap B S hS H f) ⊆
      Set.range (pointsMap B S hS R.toFunctor R.ι) := by
    rintro x hx
    obtain ⟨y, rfl⟩ := hpoints hx
    refine ⟨pointsMap B S hS F (Subfunctor.toRange i) y, ?_⟩
    rw [← pointsMap_comp_apply, Subfunctor.toRange_ι]
  obtain ⟨g, hg⟩ := (factorsThrough_openSubspace_iff_points B S hS hG hH R hR f).2 hsubset
  refine ⟨g ≫ inv (Subfunctor.toRange i), ?_⟩
  rw [Category.assoc, hi', hg]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes with dense image induces a map with dense image on the points of the
represented algebraic spaces. -/
private theorem denseRange_pointsMap_yoneda_map {A D : BigFppfOver B S hS} (j : A ⟶ D)
    (hj : DenseRange ((BigFppfOver.toScheme B S hS).map j)) :
    letI := pointTopology B S hS (yoneda.obj D)
    DenseRange (pointsMap B S hS (yoneda.obj A) (yoneda.map j)) := by
  let := pointTopology B S hS (yoneda.obj D)
  let := pointTopology B S hS (yoneda.obj A)
  have hd := (schemePointsHomeomorph B S hS D).symm.surjective.denseRange.comp hj
    (schemePointsHomeomorph B S hS D).symm.continuous
  have he : (schemePointsHomeomorph B S hS D).symm ∘ (BigFppfOver.toScheme B S hS).map j =
      pointsMap B S hS (yoneda.obj A) (yoneda.map j) ∘ (schemePointsHomeomorph B S hS A).symm :=
    funext fun x ↦ (schemePointsHomeomorph_symm_naturality B S hS j x).symm
  rw [he] at hd
  exact hd.of_comp

/-- A quasi-separated scheme with finitely many irreducible components has a dense affine open
subset. -/
@[sga "3 VIA 3.2.1" "more general"]
private theorem exists_dense_affineOpen (X : Scheme.{u})
    [QuasiSeparatedSpace X] (hfinite : (irreducibleComponents X).Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Dense (U : Set X) := by
  classical
  let : Finite (irreducibleComponents X) := hfinite.to_subtype
  let η : irreducibleComponents X → X := fun Z ↦ Z.2.1.genericPoint
  have hη (Z : irreducibleComponents X) : IsGenericPoint (η Z) Z.1 :=
    Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
  obtain ⟨U, hU, hηU⟩ := exists_affine_open_containing_generic_points
    (fun Z : irreducibleComponents X ↦ Z.1) (fun Z ↦ Z.2) Subtype.val_injective η hη
  refine ⟨U, hU, ?_⟩
  intro x
  have hx : x ∈ irreducibleComponent x := mem_irreducibleComponent
  let Z : irreducibleComponents X := ⟨irreducibleComponent x,
    irreducibleComponent_mem_irreducibleComponents x⟩
  have hZ : Z.1 ⊆ closure (U : Set X) := by
    rw [← (hη Z).def]
    exact closure_mono (Set.singleton_subset_iff.mpr (hηU Z))
  exact hZ hx

/-- A scheme of the site with Noetherian underlying space has a dense open affine subscheme. -/
private theorem exists_dense_affine_hom (Q : BigFppfOver B S hS)
    [TopologicalSpace.NoetherianSpace ((BigFppfOver.toScheme B S hS).obj Q)] :
    ∃ (D : BigFppfOver B S hS) (j : D ⟶ Q), IsAffine ((BigFppfOver.toScheme B S hS).obj D) ∧
      IsOpenImmersion B S hS (yoneda.map j) ∧
      DenseRange ((BigFppfOver.toScheme B S hS).map j) := by
  let X := (BigFppfOver.toScheme B S hS).obj Q
  have : QuasiSeparatedSpace X :=
    ⟨fun _ _ _ _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨O, hO, hd⟩ := exists_dense_affineOpen X
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let O' : B.Schemes := ⟨O.toScheme, (Scheme.size_coe_opens_le _ O).trans_lt Q.left.2⟩
  let k : O' ⟶ Q.left := ObjectProperty.homMk O.ι
  let j : Over.mk (k ≫ Q.hom) ⟶ Q := Over.homMk k
  refine ⟨_, j, hO, isOpenImmersion_yoneda_map B S hS j
    (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion O.ι)), ?_⟩
  change Dense (Set.range O.ι)
  simpa only [Scheme.Opens.range_ι] using hd

/-- In a cartesian square of algebraic spaces $P = A \times_X D$ with $A \to X$ an open immersion
and $|D| \to |X|$ of dense image, $|P| \to |A|$ has dense image. -/
private theorem denseRange_pointsMap_fst_of_isPullback
    {P A D X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P ⟶ A} {q : P ⟶ D} {i : A ⟶ X} {j : D ⟶ X}
    (sq : IsPullback p q i j) (hi : IsOpenImmersion B S hS i)
    (hj : letI := pointTopology B S hS X
      DenseRange (pointsMap B S hS D j)) :
    letI := pointTopology B S hS A
    DenseRange (pointsMap B S hS P p) := by
  let := pointTopology B S hS X
  let := pointTopology B S hS A
  have hpre := hj.preimage (isOpenEmbedding_pointsMap B S hS i hi).isOpenMap
  refine hpre.mono ?_
  rintro a ⟨d, hd⟩
  obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS sq a d hd.symm
  exact ⟨z, hz⟩

/-- An algebraic space which is quasi-separated over the terminal scheme has a dense open subspace
represented by a scheme ([Stacks, Tag 06NH]). -/
private theorem exists_denseRange_isOpenImmersion_yoneda
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hq : IsAbsolutelyQuasiSeparated B S hS X) :
    ∃ (R : BigFppfOver B S hS) (l : yoneda.obj R ⟶ X), IsOpenImmersion B S hS l ∧
      (letI := pointTopology B S hS X
       DenseRange (pointsMap B S hS (yoneda.obj R) l)) := by
  let L := schematicLocus B S hS X
  obtain ⟨hL, hrep⟩ :=
    isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hX
  let e : yoneda.obj L.toFunctor.reprX ≅ L.toFunctor := L.toFunctor.reprW
  let P := MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  refine ⟨_, e.hom ≫ L.ι, MorphismProperty.RespectsIso.precomp P e.hom L.ι hL.2, ?_⟩
  let := pointTopology B S hS X
  let := pointTopology B S hS L.toFunctor
  have hd := (denseRange_schematicLocus_of_isZariskiLocallyQuasiSeparatedOver B S hS X hX
    (isZariskiLocallyQuasiSeparatedOver_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS hX
      (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated
        B S hS X hX hq))).comp
    (pointsMap_surjective_of_isIso B S hS e.hom).denseRange (continuous_pointsMap B S hS L.ι)
  convert hd using 1
  funext x
  exact pointsMap_comp_apply _ _ _ e.hom L.ι x

/-- Every open subspace of a Noetherian algebraic space has a dense open subspace represented by an
affine scheme. -/
theorem exists_dense_affine_openImmersion
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS X) (U : Subfunctor X) (hU : IsOpenSubspace B S hS U) :
    ∃ (D : BigFppfOver B S hS) (j : yoneda.obj D ⟶ U.toFunctor),
      IsAffine ((BigFppfOver.toScheme B S hS).obj D) ∧
      IsOpenImmersion B S hS j ∧
      (letI := pointTopology B S hS U.toFunctor
       DenseRange (pointsMap B S hS (yoneda.obj D) j)) := by
  obtain ⟨R, l, hl, hld⟩ := exists_denseRange_isOpenImmersion_yoneda B S hS X hX hN.2.1
  obtain ⟨Q, k, a, sq⟩ := hU.2.rep l
  have ha : IsOpenImmersion B S hS a :=
    have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hl
  let := pointTopology B S hS X
  let := pointTopology B S hS U.toFunctor
  let := pointTopology B S hS (yoneda.obj Q)
  have : TopologicalSpace.NoetherianSpace (points B S hS X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X hX hN.1 hN.2.2
  have : TopologicalSpace.NoetherianSpace (points B S hS (yoneda.obj Q)) :=
    (isOpenEmbedding_pointsMap B S hS (a ≫ U.ι)
      (isOpenImmersion_comp B S hS _ _ ha hU.2)).isEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace ((BigFppfOver.toScheme B S hS).obj Q) :=
    (schemePointsHomeomorph B S hS Q).symm.isEmbedding.isInducing.noetherianSpace
  obtain ⟨D, j, hD, hj, hjd⟩ := exists_dense_affine_hom B S hS Q
  refine ⟨D, yoneda.map j ≫ a, hD, isOpenImmersion_comp B S hS _ _ hj ha, ?_⟩
  have hd := (denseRange_pointsMap_fst_of_isPullback B S hS sq hU.2 hld).comp
    (denseRange_pointsMap_yoneda_map B S hS j hjd) (continuous_pointsMap B S hS a)
  convert hd using 1
  funext x
  exact pointsMap_comp_apply _ _ _ (yoneda.map j) a x

/-- For a scheme $E \cong A \sqcup D$ of the site, every point of the represented algebraic space
comes from $A$ or from $D$. -/
theorem mem_range_pointsMap_or_of_iso_coprod
    {A D E : BigFppfOver B S hS} (i : A ⟶ E) (j : D ⟶ E)
    (e : ((BigFppfOver.toScheme B S hS).obj A ⨿ (BigFppfOver.toScheme B S hS).obj D) ≅
      (BigFppfOver.toScheme B S hS).obj E)
    (hi : coprod.inl ≫ e.hom = (BigFppfOver.toScheme B S hS).map i)
    (hj : coprod.inr ≫ e.hom = (BigFppfOver.toScheme B S hS).map j)
    (x : points B S hS (yoneda.obj E)) :
    x ∈ Set.range (pointsMap B S hS (yoneda.obj A) (yoneda.map i)) ∨
    x ∈ Set.range (pointsMap B S hS (yoneda.obj D) (yoneda.map j)) := by
  obtain ⟨y, hy⟩ := e.hom.homeomorph.surjective (pointsToScheme B S hS E x)
  obtain ⟨y, rfl⟩ := (coprodMk _ _).surjective y
  rcases y with a | d
  · refine Or.inl (exists_pointsMap_yonedaMap_eq_of_mem_range B S hS i x ⟨a, ?_⟩)
    rw [← hi, Scheme.Hom.comp_apply, ← coprodMk_inl]
    exact hy
  · refine Or.inr (exists_pointsMap_yonedaMap_eq_of_mem_range B S hS j x ⟨d, ?_⟩)
    rw [← hj, Scheme.Hom.comp_apply, ← coprodMk_inr]
    exact hy

end AlgebraicGeometry.Space
