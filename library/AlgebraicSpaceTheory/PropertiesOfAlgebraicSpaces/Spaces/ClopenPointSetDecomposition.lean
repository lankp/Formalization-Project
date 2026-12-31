/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClopenPointSetDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Decomposition of an algebraic space along a clopen set of points

Let $F$ be an algebraic space over $S$ and let $T ⊆ |F|$ be open and closed. The open subspaces of
$F$ given by $T$ and by its complement (Tag 03BZ) are also closed, together they cover $F$, and
their intersection is empty.

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap`: an
  open immersion of presheaves whose image on points is closed is a closed immersion.
* `AlgebraicGeometry.Space.isClosedSubspace_openSubspaceOfPoints`: the subspace given by a clopen
  set of points is closed.
* `AlgebraicGeometry.Space.sheafify_sup_openSubspaceOfPoints_eq_top`,
  `AlgebraicGeometry.Space.inf_openSubspaceOfPoints_eq_sheafify_bot`: the union and the intersection
  of the two subspaces.
* `AlgebraicGeometry.Space.exists_clopen_subspace_decomposition_of_isClopen`: the decomposition of
  $F$.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open immersions with closed image -/

section ClosedImmersion

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f` be an open immersion of presheaves on the big fppf site of $S$ and let `q` be a section
of its target over an object `A`. The image in `A` of the base change of `f` along `q` is the
preimage along `q` of the image of `f` on points. -/
theorem range_snd_eq_image_preimage_range_pointsMap (f : F ⟶ G)
    (hopen : IsOpenImmersion B S hS f) {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ G) :
    Set.range ((BigFppfOver.toScheme B S hS).map (hopen.rep.snd q)) =
      pointsToScheme B S hS A ''
        (pointsMap B S hS (yoneda.obj A) q ⁻¹' Set.range (pointsMap B S hS F f)) := by
  have sq := hopen.rep.isPullback q
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro y ⟨z, rfl⟩
    set w := (pointsEquivScheme B S hS (hopen.rep.pullback q)).symm z with hw
    have hwz : pointsToScheme B S hS (hopen.rep.pullback q) w = z :=
      (pointsEquivScheme B S hS (hopen.rep.pullback q)).apply_symm_apply z
    refine ⟨pointsMap B S hS (yoneda.obj (hopen.rep.pullback q))
      (yoneda.map (hopen.rep.snd q)) w, ?_, ?_⟩
    · change pointsMap B S hS (yoneda.obj A) q _ ∈ Set.range (pointsMap B S hS F f)
      rw [← pointsMap_comp_apply, ← sq.w, pointsMap_comp_apply]
      exact ⟨_, rfl⟩
    · rw [pointsToScheme_pointsMap_yoneda, hwz]
  · rintro y ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := hw
    obtain ⟨r, -, hr2⟩ := exists_points_of_isPullback B S hS sq v w hv
    exact ⟨pointsToScheme B S hS (hopen.rep.pullback q) r, by
      rw [← pointsToScheme_pointsMap_yoneda, hr2]⟩

/-- An open immersion of presheaves on the big fppf site of $S$ whose image on points is closed is a
closed immersion. -/
theorem isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap (f : F ⟶ G)
    (hopen : IsOpenImmersion B S hS f)
    (hclosed : IsClosed (Set.range (pointsMap B S hS F f))) :
    IsClosedImmersion B S hS f := by
  have hRI : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative.of_exists fun {A} q ↦ ?_
  refine ⟨hopen.rep.pullback q, hopen.rep.fst q, hopen.rep.snd q, hopen.rep.isPullback q, ?_⟩
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hopen.rep.snd q)) := hopen.property_snd q
  change _root_.AlgebraicGeometry.IsClosedImmersion _
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [range_snd_eq_image_preimage_range_pointsMap B S hS f hopen q]
  exact (isClosed_pointTopology_yoneda_iff_isClosed_image B S hS A _).mp
    (hclosed.preimage (continuous_pointsMap B S hS q))

end ClosedImmersion

/-! ### The subspace given by a clopen set of points -/

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The open subspace of an algebraic space given by a clopen set of points is a closed subspace. -/
theorem isClosedSubspace_openSubspaceOfPoints (hF : IsAlgebraicSpace B S hS F)
    (T : Set (points B S hS F)) (hTo : IsOpen T) (hTc : IsClosed T) :
    IsClosedSubspace B S hS (openSubspaceOfPoints B S hS F T) :=
  ⟨(isOpenSubspace_openSubspaceOfPoints B S hS hF T hTo).1,
    isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap B S hS _
      (presheaf_isOpenImmersion_ι_openSubspaceOfPoints B S hS T hTo)
      ((range_pointsMap_ι_openSubspaceOfPoints B S hS T).symm ▸ hTc)⟩

/-! ### Union and intersection of the two subspaces -/

/-- For an open set of points `T` and a section `x` over `A`, there is an open immersion into `A`
whose image consists of the points that `x` sends to `T`. The restriction of `x` along it is a
section of the subspace given by `T`. -/
private theorem exists_restrict_mem_openSubspaceOfPoints (T : Set (points B S hS F))
    (hT : IsOpen T) (A : BigFppfOver B S hS) (x : F.obj (op A)) :
    ∃ (b : BigFppfOver B S hS) (i : b ⟶ A),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
      (∀ p : FieldValuedPoint B S hS (yoneda.obj A),
        pointsMap B S hS (yoneda.obj A) (yonedaEquiv.symm x) (p.class B S hS (yoneda.obj A)) ∈ T ↔
          schemePoint B S hS A p ∈ Set.range ((BigFppfOver.toScheme B S hS).map i)) ∧
      F.map i.op x ∈ (openSubspaceOfPoints B S hS F T).obj (op b) := by
  obtain ⟨V, hVopen, hmem⟩ := (isOpen_pointTopology_iff B S hS T).mp hT A (yonedaEquiv.symm x)
  obtain ⟨b, i, hoi, hr, -⟩ := exists_restrict_bigFppfOver A ⟨V, hVopen⟩
  have hr' : Set.range ((BigFppfOver.toScheme B S hS).map i) = V := hr
  simp only [Set.mem_preimage] at hmem
  rw [← hr'] at hmem
  refine ⟨b, i, hoi, hmem, ?_⟩
  have hkey : yonedaEquiv.symm (F.map i.op x) = yoneda.map i ≫ yonedaEquiv.symm x :=
    yonedaEquiv_symm_map i.op x
  rw [mem_openSubspaceOfPoints_iff]
  change Set.range (pointsMap B S hS (yoneda.obj b) (yonedaEquiv.symm (F.map i.op x))) ⊆ T
  rw [hkey]
  rintro y ⟨w, rfl⟩
  obtain ⟨p, rfl⟩ := Quot.exists_rep w
  rw [pointsMap_comp_apply, pointsMap_class,
    hmem (FieldValuedPoint.map B S hS (yoneda.obj b) (yoneda.map i) p),
    schemePoint_map_yoneda]
  exact ⟨_, rfl⟩

/-- A section over `A` belongs to the sheafification of the empty subfunctor if and only if the
empty sieve covers `A`. -/
private theorem mem_sheafify_bot_iff_bot_mem {A : BigFppfOver B S hS} (x : F.obj (op A)) :
    x ∈ ((⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS)).obj (op A) ↔
      (⊥ : Sieve A) ∈ BigFppfOver.topology B S hS A := by
  have hsieve : (⊥ : Subfunctor F).sieveOfSection x = ⊥ :=
    le_antisymm (fun _ _ h ↦ h) bot_le
  have h : (⊥ : Subfunctor F).sieveOfSection x ∈ BigFppfOver.topology B S hS A ↔
      (⊥ : Sieve A) ∈ BigFppfOver.topology B S hS A := by rw [hsieve]
  exact h

/-- If a section over `A` belongs to the subspaces of a set of points and of its complement, the
scheme of `A` is empty. -/
private theorem isEmpty_of_mem_inf {T : Set (points B S hS F)} {A : BigFppfOver B S hS}
    {x : F.obj (op A)}
    (hx : x ∈ (openSubspaceOfPoints B S hS F Tᶜ ⊓ openSubspaceOfPoints B S hS F T).obj (op A)) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj A) := by
  obtain ⟨hW, hV⟩ := hx
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨w, -⟩ := surjective_pointsToScheme B S hS A y
  exact hW ⟨w, rfl⟩ (hV ⟨w, rfl⟩)

/-- If the scheme of `A` is empty, each section over `A` belongs to the subspace given by any set of
points. -/
private theorem mem_openSubspaceOfPoints_of_isEmpty (T : Set (points B S hS F))
    {A : BigFppfOver B S hS} (hA : IsEmpty ((BigFppfOver.toScheme B S hS).obj A))
    (x : F.obj (op A)) : x ∈ (openSubspaceOfPoints B S hS F T).obj (op A) := by
  rintro y ⟨w, rfl⟩
  exact (hA.false (pointsToScheme B S hS A w)).elim

/-- The union of the subspaces given by a clopen set of points and by its complement has the
sheafification `⊤`. -/
theorem sheafify_sup_openSubspaceOfPoints_eq_top (T : Set (points B S hS F))
    (hTo : IsOpen T) (hTc : IsClosed T) :
    (openSubspaceOfPoints B S hS F Tᶜ ⊔ openSubspaceOfPoints B S hS F T).sheafify
      (BigFppfOver.topology B S hS) = ⊤ := by
  refine le_antisymm le_top fun Aop x _ ↦ ?_
  obtain ⟨A⟩ := Aop
  obtain ⟨bT, iT, hoiT, hT, hmemT⟩ := exists_restrict_mem_openSubspaceOfPoints B S hS T hTo A x
  obtain ⟨bC, iC, hoiC, hC, hmemC⟩ :=
    exists_restrict_mem_openSubspaceOfPoints B S hS Tᶜ hTc.isOpen_compl A x
  set Xc : Bool → BigFppfOver B S hS := fun i ↦ Bool.rec bC bT i with hXc
  set fc : ∀ i, Xc i ⟶ A := fun i ↦ Bool.rec (motive := fun j ↦ Xc j ⟶ A) iC iT i with hfc
  have hsieve : Sieve.ofArrows Xc fc ∈ BigFppfOver.topology B S hS A := by
    refine BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS fc
      (fun i ↦ by cases i <;> assumption) fun y ↦ ?_
    obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS A y
    by_cases hmem : pointsMap B S hS (yoneda.obj A) (yonedaEquiv.symm x)
        (p.class B S hS (yoneda.obj A)) ∈ T
    · exact ⟨true, hp ▸ (hT p).mp hmem⟩
    · exact ⟨false, hp ▸ (hC p).mp hmem⟩
  refine (BigFppfOver.topology B S hS).superset_covering ?_ hsieve
  rw [Sieve.generate_le_iff]
  rintro Z g ⟨i⟩
  cases i with
  | false => exact Or.inl hmemC
  | true => exact Or.inr hmemT

/-- The intersection of the subspaces given by a set of points and by its complement is the
sheafification of the empty subfunctor. -/
theorem inf_openSubspaceOfPoints_eq_sheafify_bot (T : Set (points B S hS F)) :
    openSubspaceOfPoints B S hS F Tᶜ ⊓ openSubspaceOfPoints B S hS F T
      = (⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS) := by
  refine le_antisymm ?_ ?_
  · rintro ⟨A⟩ x hx
    rw [mem_sheafify_bot_iff_bot_mem]
    exact BigFppfOver.bot_mem_topology A (isEmpty_of_mem_inf B S hS hx)
  · rintro ⟨A⟩ x hx
    rw [mem_sheafify_bot_iff_bot_mem] at hx
    have hA : IsEmpty ((BigFppfOver.toScheme B S hS).obj A) := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨Y, f, hf, -⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS hx y
      exact hf
    exact ⟨mem_openSubspaceOfPoints_of_isEmpty B S hS Tᶜ hA x,
      mem_openSubspaceOfPoints_of_isEmpty B S hS T hA x⟩

/-! ### The decomposition -/

/-- Let $F$ be an algebraic space over $S$ and let $T$ be a clopen set of its points. There are
subfunctors `W` and `V` of $F$ that are open and closed subspaces, whose union has the
sheafification $F$, whose intersection is the sheafification of the empty subfunctor, and whose sets
of points are the complement of $T$ and $T$. -/
theorem exists_clopen_subspace_decomposition_of_isClopen (hF : IsAlgebraicSpace B S hS F)
    (T : Set (points B S hS F)) (hTo : IsOpen T) (hTc : IsClosed T) :
    ∃ W V : Subfunctor F,
      IsOpenSubspace B S hS W ∧ IsClosedSubspace B S hS W ∧
      IsOpenSubspace B S hS V ∧ IsClosedSubspace B S hS V ∧
      (W ⊔ V).sheafify (BigFppfOver.topology B S hS) = ⊤ ∧
      W ⊓ V = (⊥ : Subfunctor F).sheafify (BigFppfOver.topology B S hS) ∧
      Set.range (pointsMap B S hS V.toFunctor V.ι) = T ∧
      Set.range (pointsMap B S hS W.toFunctor W.ι) = Tᶜ :=
  ⟨openSubspaceOfPoints B S hS F Tᶜ, openSubspaceOfPoints B S hS F T,
    isOpenSubspace_openSubspaceOfPoints B S hS hF Tᶜ hTc.isOpen_compl,
    isClosedSubspace_openSubspaceOfPoints B S hS hF Tᶜ hTc.isOpen_compl hTo.isClosed_compl,
    isOpenSubspace_openSubspaceOfPoints B S hS hF T hTo,
    isClosedSubspace_openSubspaceOfPoints B S hS hF T hTo hTc,
    sheafify_sup_openSubspaceOfPoints_eq_top B S hS T hTo hTc,
    inf_openSubspaceOfPoints_eq_sheafify_bot B S hS T,
    range_pointsMap_ι_openSubspaceOfPoints B S hS T,
    range_pointsMap_ι_openSubspaceOfPoints B S hS Tᶜ⟩

end AlgebraicGeometry.Space

end
