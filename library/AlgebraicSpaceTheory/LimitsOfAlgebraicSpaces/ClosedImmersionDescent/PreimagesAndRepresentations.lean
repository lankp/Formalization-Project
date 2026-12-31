/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedImmersionDescent/
PreimagesAndRepresentations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; revised, the part
on representations is in `EventualImmersion`.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnectedFiniteSeparable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendOpens
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.PointTopology
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Immersion
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Immersion
public import SchemeTheory.LimitsOfSchemes.SmallDominantIndex

/-!
# Inverse images of a subfunctor, and quasi-compact open subspaces

Let `Dg` be a diagram of functors over `Z` and `V` a subfunctor of `Z`.  The inverse image of `V` in
`lim Dg` is the limit of its inverse images in the `Dg j`.  A morphism from a quasi-compact
algebraic space factors through a quasi-compact open subspace, and an immersion with quasi-compact
source is a closed immersion into one.

## Main definitions

* `CategoryTheory.Subfunctor.preimageDiagram`, `CategoryTheory.Subfunctor.preimageCone`

## Main results

* `CategoryTheory.Subfunctor.isLimitPreimageCone`
* `AlgebraicGeometry.Space.exists_isOpenSubspace_isQuasiCompactSpace_lift`
* `AlgebraicGeometry.Space.exists_isQuasiCompactSpace_isClosedImmersion_of_isImmersion`

## References

* [Stacks Project, Tag 0828](https://stacks.math.columbia.edu/tag/0828)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Subfunctor

universe w₀ v₁ u₀ u₁

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₀} [Category.{w₀} C]
  {Dg : J ⥤ C ⥤ Type w₀} {Z : C ⥤ Type w₀} (τ : Dg ⟶ (Functor.const J).obj Z)
  (V : Subfunctor Z)

/-- If `W` is the inverse image of `G` under `p`, then `W` is the fibre product of `G` along `p`. -/
theorem isPullback_of_comp_ι_eq {F F' : C ⥤ Type w₀} (G : Subfunctor F) (p : F' ⟶ F)
    {W : Subfunctor F'} (hW : W = G.preimage p) (q : W.toFunctor ⟶ G.toFunctor)
    (hq : q ≫ G.ι = W.ι ≫ p) : IsPullback q W.ι G.ι p := by
  subst hW
  have hqe : q = G.fromPreimage p := (cancel_mono G.ι).1 (by rw [hq, fromPreimage_ι])
  rw [hqe]
  exact Subfunctor.isPullback_fromPreimage G p

/-- For `τ : Dg ⟶ Z`, the transition morphisms of `Dg` map the inverse images of `V` to each
other. -/
theorem range_le_preimage_app {j k : J} (φ : j ⟶ k) :
    range ((V.preimage (τ.app j)).ι ≫ Dg.map φ) ≤ V.preimage (τ.app k) := by
  rw [range_comp, range_ι, image_le_iff, ← preimage_comp]
  simp

/-- For `τ : Dg ⟶ Z` and a subfunctor `V` of `Z`, the diagram of the inverse images of `V` in the
`Dg j`. -/
@[simps]
def preimageDiagram : J ⥤ C ⥤ Type w₀ where
  obj j := (V.preimage (τ.app j)).toFunctor
  map {j k} φ := lift ((V.preimage (τ.app j)).ι ≫ Dg.map φ) (range_le_preimage_app τ V φ)
  map_id j := by
    apply (cancel_mono (V.preimage (τ.app j)).ι).1
    simp
  map_comp {j k l} φ ψ := by
    apply (cancel_mono (V.preimage (τ.app l)).ι).1
    simp

/-- The inverse images of `V` are cartesian over `Dg`. -/
theorem isPullback_preimageDiagram_map {j k : J} (φ : j ⟶ k) :
    IsPullback ((preimageDiagram τ V).map φ) ((V.preimage (τ.app j)).ι)
      ((V.preimage (τ.app k)).ι) (Dg.map φ) :=
  isPullback_of_comp_ι_eq _ _ (by
    rw [← preimage_comp]
    simp) _ (by simp [preimageDiagram])

variable {cg : Cone Dg} {σ : cg.pt ⟶ Z}

/-- The projections of a cone over `Dg` map the inverse image of `V` to the inverse images in the
`Dg j`. -/
theorem range_le_preimage_cone (hσ : ∀ j, cg.π.app j ≫ τ.app j = σ) (j : J) :
    range ((V.preimage σ).ι ≫ cg.π.app j) ≤ V.preimage (τ.app j) := by
  rw [range_comp, range_ι, image_le_iff, ← preimage_comp, hσ j]

/-- The cone over the inverse images of `V` whose vertex is the inverse image of `V`. -/
@[simps]
def preimageCone (hσ : ∀ j, cg.π.app j ≫ τ.app j = σ) : Cone (preimageDiagram τ V) where
  pt := (V.preimage σ).toFunctor
  π :=
    { app j := lift ((V.preimage σ).ι ≫ cg.π.app j) (range_le_preimage_cone τ V hσ j)
      naturality {j k} φ := by
        apply (cancel_mono (V.preimage (τ.app k)).ι).1
        simp [preimageDiagram, cg.w φ] }

/-- A cone over the inverse images of `V` as a cone over `Dg`. -/
@[simps]
def preimageConeDown (s : Cone (preimageDiagram τ V)) : Cone Dg where
  pt := s.pt
  π :=
    { app j := s.π.app j ≫ (V.preimage (τ.app j)).ι
      naturality {j k} φ := by
        have h : s.π.app j ≫ (preimageDiagram τ V).map φ = s.π.app k := by simpa using s.w φ
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        rw [← h]
        simp [preimageDiagram] }

/-- The inverse image of `V` in `lim Dg` is the limit of its inverse images in the `Dg j`. -/
def isLimitPreimageCone [Nonempty J] (hσ : ∀ j, cg.π.app j ≫ τ.app j = σ)
    (hcg : IsLimit cg) :
    IsLimit (preimageCone τ V hσ) where
  lift s := lift (hcg.lift (preimageConeDown τ V s)) (by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    have hα : hcg.lift (preimageConeDown τ V s) ≫ cg.π.app j₀
        = s.π.app j₀ ≫ (V.preimage (τ.app j₀)).ι := hcg.fac _ j₀
    rw [Subfunctor.le_def]
    intro A x hx
    obtain ⟨y, rfl⟩ := hx
    have h1 := ConcreteCategory.congr_hom (congr_app hα A) y
    have h2 := ((s.π.app j₀).app A y).2
    simp only [preimage_obj, Set.mem_preimage] at h2 ⊢
    simp only [NatTrans.comp_app, types_comp_apply] at h1
    rw [← hσ j₀]
    simp only [NatTrans.comp_app, types_comp_apply, h1]
    exact h2)
  fac s j := by
    apply (cancel_mono (V.preimage (τ.app j)).ι).1
    change hcg.lift (preimageConeDown τ V s) ≫ cg.π.app j
      = s.π.app j ≫ (V.preimage (τ.app j)).ι
    exact hcg.fac (preimageConeDown τ V s) j
  uniq s m hm := by
    apply (cancel_mono (V.preimage σ).ι).1
    change m ≫ (V.preimage σ).ι = hcg.lift (preimageConeDown τ V s)
    refine hcg.uniq (preimageConeDown τ V s) _ fun j => ?_
    change (m ≫ (preimageCone τ V hσ).π.app j) ≫ (V.preimage (τ.app j)).ι
      = s.π.app j ≫ (V.preimage (τ.app j)).ι
    rw [hm j]

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A compact subset of an open set `O` of points lies in a compact open subset of `O`. -/
private theorem exists_isOpen_isCompact_between (hX : IsAlgebraicSpace B S hS X)
    {K O : Set (points B S hS X)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ P : Set (points B S hS X), IsOpen P ∧ IsCompact P ∧ K ⊆ P ∧ P ⊆ O := by
  refine hK.induction_on (p := fun s ↦ ∃ P, IsOpen P ∧ IsCompact P ∧ s ⊆ P ∧ P ⊆ O)
    ⟨∅, isOpen_empty, isCompact_empty, subset_rfl, Set.empty_subset O⟩
    (fun _ _ h ⟨P, hP, hP', hs, hPO⟩ ↦ ⟨P, hP, hP', h.trans hs, hPO⟩)
    (fun _ _ ⟨P, hP, hP', hs, hPO⟩ ⟨Q, hQ, hQ', ht, hQO⟩ ↦
      ⟨P ∪ Q, hP.union hQ, hP'.union hQ', Set.union_subset_union hs ht, Set.union_subset hPO hQO⟩)
    fun x hx ↦ ?_
  obtain ⟨V, hV, hVqc, hxV, hVO⟩ :=
    exists_isQuasiCompactSpace_isOpenSubspace_range_subset B S hS hX O hO x (hKO hx)
  have hP := isOpen_range_pointsMap_of_isOpenImmersion B S hS V.ι hV.2
  have : CompactSpace (points B S hS V.toFunctor) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hV.1).1 hVqc
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (hP.mem_nhds hxV), _, hP,
    isCompact_range (continuous_pointsMap B S hS _), subset_rfl, hVO⟩

/-- A morphism from a quasi-compact algebraic space whose points map to an open set `O` factors
through a quasi-compact open subspace with points in `O`. -/
private theorem exists_isQuasiCompactSpace_lift_of_range_subset (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y) (g : Y ⟶ X)
    {O : Set (points B S hS X)} (hO : IsOpen O)
    (hgO : Set.range (pointsMap B S hS Y g) ⊆ O) :
    ∃ (U : Subfunctor X) (h : Y ⟶ U.toFunctor), IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧
        Set.range (pointsMap B S hS U.toFunctor U.ι) ⊆ O ∧ h ≫ U.ι = g := by
  have : CompactSpace (points B S hS Y) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS Y hY).1 hYqc
  obtain ⟨P, hP, hPc, hgP, hPO⟩ := exists_isOpen_isCompact_between B S hS hX
    (isCompact_range (continuous_pointsMap B S hS g)) hO hgO
  have hU := isOpenSubspace_openSubspaceOfPoints B S hS hX _ hP
  have hr := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X) P
  obtain ⟨h, hh⟩ := (factorsThrough_openSubspace_iff_points B S hS hX hY _ hU g).2 (by rwa [hr])
  exact ⟨_, h, hU, isQuasiCompactSpace_of_isCompact_range B S hS hX hU (by rwa [hr]),
    by rwa [hr], hh⟩

/-- A closed immersion into an open subspace is a closed immersion into a quasi-compact open
subspace, as soon as its source is quasi-compact. -/
theorem exists_isQuasiCompactSpace_isClosedImmersion_of_isOpenSubspace
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (W : Subfunctor X) (hW : IsOpenSubspace B S hS W)
    (g : Y ⟶ W.toFunctor) (hg : IsClosedImmersion B S hS g) :
    ∃ (U : Subfunctor X) (h : Y ⟶ U.toFunctor), IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧ IsClosedImmersion B S hS h ∧
        h ≫ U.ι = g ≫ W.ι := by
  obtain ⟨U, h, hU, hUqc, hUsub, hhι⟩ := exists_isQuasiCompactSpace_lift_of_range_subset B S hS hX
    hY hYqc (g ≫ W.ι) (isOpen_range_pointsMap_of_isOpenImmersion B S hS W.ι hW.2)
    (by rw [pointsMap_comp]; exact Set.range_comp_subset_range _ _)
  have hUW : U ≤ W := le_of_range_pointsMap_ι_subset B S hS hW hUsub
  have hfac : h ≫ Subfunctor.homOfLe hUW = g := by
    apply (cancel_mono W.ι).1
    rw [Category.assoc, Subfunctor.homOfLe_ι, hhι]
  have _ : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact ⟨U, h, hU, hUqc, MorphismProperty.of_isPullback
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 Y) (snd := h) (f := g)
      (g := Subfunctor.homOfLe hUW) ⟨(Category.id_comp g).trans hfac.symm⟩) hg, hhι⟩

/-- An immersion with quasi-compact source is a closed immersion into a quasi-compact open
subspace of its target. -/
theorem exists_isQuasiCompactSpace_isClosedImmersion_of_isImmersion
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (f : Y ⟶ X) (hf : IsImmersion B S hS f) :
    ∃ (U : Subfunctor X) (h : Y ⟶ U.toFunctor), IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧ IsClosedImmersion B S hS h ∧ h ≫ U.ι = f := by
  obtain ⟨g, hgclosed, hgι⟩ :=
    exists_isClosedImmersion_comp_ι_boundaryComplement B S hS hX hY f hf
  obtain ⟨U, h, hU, hUqc, hhclosed, hhι⟩ :=
    exists_isQuasiCompactSpace_isClosedImmersion_of_isOpenSubspace B S hS hX hY hYqc _
      (isOpenSubspace_boundaryComplement B S hS hX
        (isLocallyClosed_range_pointsMap_of_isImmersion B S hS hX f hf)) g hgclosed
  exact ⟨U, h, hU, hUqc, hhclosed, by rw [hhι, hgι]⟩

/-- A morphism from a quasi-compact algebraic space factors through a quasi-compact open subspace
of its target. -/
theorem exists_isOpenSubspace_isQuasiCompactSpace_lift
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (g : Y ⟶ X) :
    ∃ (U : Subfunctor X) (h : Y ⟶ U.toFunctor), IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧ h ≫ U.ι = g := by
  obtain ⟨U, h, hU, hUqc, -, hhι⟩ :=
    exists_isQuasiCompactSpace_lift_of_range_subset B S hS hX hY hYqc g isOpen_univ
      (Set.subset_univ _)
  exact ⟨U, h, hU, hUqc, hhι⟩

end AlgebraicGeometry.Space
