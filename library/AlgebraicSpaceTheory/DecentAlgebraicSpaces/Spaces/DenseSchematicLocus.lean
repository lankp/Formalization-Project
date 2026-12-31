/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseSchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.AtlasOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentabilityCover

/-!
# Density of the schematic locus

Let `X` be an algebraic space over a scheme `S` such that every nonempty open subspace of `X`
contains a nonempty open subspace that is a scheme. Then `X` has a dense open subspace that is a
scheme.

## Main results

* `AlgebraicGeometry.Space.exists_denseRange_isRepresentable_isOpenSubspace_of_isAlgebraicSpace`:
  the statement above
* `AlgebraicGeometry.Space.isOpenSubspace_and_isRepresentable_schematicLocus_of_size_le`: the
  schematic locus is an open subspace and a scheme, if the open subspaces that are schemes are
  covered by a small family of them of bounded size
* `AlgebraicGeometry.Space.exists_lt_cutoff_size_le_of_isOpenSubspace`: the schemes that are open
  subspaces of an algebraic space have bounded size
* `AlgebraicGeometry.Space.small_isRepresentable_isOpenSubspace`: they form a small family
* `AlgebraicGeometry.Space.eq_of_range_pointsMap_ι_eq`: an open subspace is determined by its points

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The points of an open subspace that is a scheme lie in the schematic locus. -/
theorem range_pointsMap_ι_le_schematicLocus {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (G : Subfunctor F) (hG : IsOpenSubspace B S hS G)
    (hGrep : G.toFunctor.IsRepresentable) :
    Set.range (pointsMap B S hS G.toFunctor G.ι) ⊆
      Set.range (pointsMap B S hS (schematicLocus B S hS F).toFunctor
        (schematicLocus B S hS F).ι) :=
  range_pointsMap_ι_subset_of_le B S hS (le_schematicLocus B S hS F G hG hGrep)

/-- If every nonempty open subset of `|X|` contains the points of a nonempty open subspace that is a
scheme, then the schematic locus of `X` is dense. -/
theorem denseRange_pointsMap_schematicLocus_ι {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hcore : ∀ W : Set (points B S hS X), IsOpen W → W.Nonempty →
      ∃ H : Subfunctor X, IsOpenSubspace B S hS H ∧ H.toFunctor.IsRepresentable ∧
        Set.range (pointsMap B S hS H.toFunctor H.ι) ⊆ W ∧
        (Set.range (pointsMap B S hS H.toFunctor H.ι)).Nonempty) :
    DenseRange (pointsMap B S hS (schematicLocus B S hS X).toFunctor
      (schematicLocus B S hS X).ι) := by
  refine dense_iff_inter_open.2 fun W hWopen hWne ↦ ?_
  obtain ⟨H, hH, hHrep, hHsub, x, hx⟩ := hcore W hWopen hWne
  exact ⟨x, hHsub hx, range_pointsMap_ι_le_schematicLocus B S hS H hH hHrep hx⟩

/-- If every nonempty open subspace of an algebraic space `X` contains a nonempty open subspace that
is a scheme, then the schematic locus of `X` is dense. -/
theorem denseRange_pointsMap_schematicLocus_ι_of_isAlgebraicSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hnonempty : ∀ G : Subfunctor X, IsOpenSubspace B S hS G →
      (Set.range (pointsMap B S hS G.toFunctor G.ι)).Nonempty →
      ∃ H : Subfunctor X, H ≤ G ∧ IsOpenSubspace B S hS H ∧
        H.toFunctor.IsRepresentable ∧
        (Set.range (pointsMap B S hS H.toFunctor H.ι)).Nonempty) :
    DenseRange (pointsMap B S hS (schematicLocus B S hS X).toFunctor
      (schematicLocus B S hS X).ι) := by
  refine denseRange_pointsMap_schematicLocus_ι B S hS fun W hW hWne ↦ ?_
  obtain ⟨G, hG, rfl⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hX W hW
  obtain ⟨H, hHG, hH, hHrep, hHne⟩ := hnonempty G hG hWne
  exact ⟨H, hH, hHrep, range_pointsMap_ι_subset_of_le B S hS hHG, hHne⟩

/-! ### The open subspaces of an algebraic space form a small family -/

/-- The set of points of an algebraic space over `S` is small. -/
theorem small_points {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) : Small.{u} (points B S hS X) := by
  obtain ⟨U, f, hsurj, -⟩ := hX.exists_atlas
  have : Small.{u} (points B S hS (yoneda.obj U)) :=
    small_of_injective (injective_pointsToScheme B S hS U)
  exact small_of_surjective (isSurjective_of_presheafSurjective B S hS f hsurj)

/-- An open subspace of an algebraic space is determined by its points ([Stacks, Tag 03BZ]). -/
theorem eq_of_range_pointsMap_ι_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {G H : Subfunctor X} (hG : IsOpenSubspace B S hS G) (hH : IsOpenSubspace B S hS H)
    (h : Set.range (pointsMap B S hS G.toFunctor G.ι) =
      Set.range (pointsMap B S hS H.toFunctor H.ι)) :
    G = H :=
  le_antisymm (le_of_range_pointsMap_ι_subset B S hS hH h.le)
    (le_of_range_pointsMap_ι_subset B S hS hG h.ge)

/-- A set of subsets of `|X|`, for an algebraic space `X`, has cardinality less than the cutoff of
the site. -/
theorem mk_lt_cutoff_of_injective_points {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {ι : Type u} (f : ι → Set (points B S hS X))
    (hf : Function.Injective f) : Cardinal.mk ι < B.cutoff := by
  obtain ⟨U, g, hsurj, -⟩ := hX.exists_atlas
  have he : Function.Surjective (fun x : (BigFppfOver.toScheme B S hS).obj U =>
      pointsMap B S hS (yoneda.obj U) g ((pointsEquivScheme B S hS U).symm x)) :=
    (isSurjective_of_presheafSurjective B S hS g hsurj).comp
      (pointsEquivScheme B S hS U).symm.surjective
  refine (Cardinal.mk_le_of_injective (f := fun i =>
    (fun x : (BigFppfOver.toScheme B S hS).obj U => pointsMap B S hS (yoneda.obj U) g
      ((pointsEquivScheme B S hS U).symm x)) ⁻¹' f i)
    fun a b h => hf (Set.preimage_injective.2 he h)).trans_lt ?_
  rw [Cardinal.mk_set]
  exact B.cutoff_isStrongPrelimit
    (((BigFppfOver.toScheme B S hS).obj U).mk_le_two_pow_size.trans_lt
      (B.cutoff_isStrongPrelimit U.left.property))

/-- The open subspaces of an algebraic space that are schemes form a small family. -/
theorem small_isRepresentable_isOpenSubspace {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) :
    Small.{u} {G : Subfunctor X //
      IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable} := by
  have : Small.{u} (points B S hS X) := small_points B S hS hX
  exact small_of_injective
    (f := fun G : {G : Subfunctor X //
        IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable} =>
      Set.range (pointsMap B S hS G.1.toFunctor G.1.ι))
    fun G H h => Subtype.ext (eq_of_range_pointsMap_ι_eq B S hS G.2.1 H.2.1 h)

/-! ### Unions of open subspaces -/

/-- The sheafification of a union of open subspaces is an open subspace if it is representable. -/
private theorem isOpenSubspace_sheafify_iSup_of_isRepresentable
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    [((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable] :
    IsOpenSubspace B S hS ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)) :=
  ⟨(isAlgebraicSpace_yoneda B S hS _).of_iso
      ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.reprW,
    isOpenImmersion_sheafify_iSup_ι B S hS hF X hXopen⟩

/-- Let `(X_i)` be a family of subfunctors whose union contains every open subspace that is a
scheme. If the sheafification of the union is an open subspace and a scheme, then it is the
schematic locus. -/
private theorem schematicLocus_eq_sheafify_iSup_of_isOpenSubspace
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {ι : Type u} (X : ι → Subfunctor F)
    (hcof : ∀ G : Subfunctor F, IsOpenSubspace B S hS G → G.toFunctor.IsRepresentable →
      G ≤ ⨆ i, X i)
    (hopen : IsOpenSubspace B S hS ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)))
    (hrep : ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable) :
    schematicLocus B S hS F = (⨆ i, X i).sheafify (BigFppfOver.topology B S hS) :=
  le_antisymm
    (sSup_le fun G hG => (hcof G hG.1 hG.2).trans ((⨆ i, X i).le_sheafify _))
    (le_schematicLocus B S hS F _ hopen hrep)

/-- An open subspace that is a scheme lies in the union of all of them. -/
private theorem le_iSup_equivShrink_symm {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    [Small.{u} {G : Subfunctor X // IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}]
    (G : Subfunctor X) (h1 : IsOpenSubspace B S hS G) (h2 : G.toFunctor.IsRepresentable) :
    G ≤ ⨆ i : Shrink.{u} {G : Subfunctor X //
      IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}, ((equivShrink _).symm i).1 := by
  refine le_trans (le_of_eq ?_) (le_iSup _ (equivShrink _ ⟨G, h1, h2⟩))
  rw [Equiv.symm_apply_apply]

/-- The set of the open subspaces of an algebraic space that are schemes has cardinality less than
the cutoff of the site. -/
private theorem mk_shrink_lt_cutoff {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    [Small.{u} {G : Subfunctor X // IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}] :
    Cardinal.mk (Shrink.{u} {G : Subfunctor X //
      IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}) < B.cutoff := by
  refine mk_lt_cutoff_of_injective_points B S hS hX
    (fun i => Set.range (pointsMap B S hS ((equivShrink _).symm i).1.toFunctor
      ((equivShrink _).symm i).1.ι)) fun a b h => ?_
  exact (equivShrink _).symm.injective (Subtype.ext (eq_of_range_pointsMap_ι_eq B S hS
    ((equivShrink _).symm a).2.1 ((equivShrink _).symm b).2.1 h))

/-! ### The size of an open subspace that is a scheme -/

/-- The sizes of the schemes that are open subspaces of an algebraic space are bounded by a cardinal
less than the cutoff of the site. -/
theorem exists_lt_cutoff_size_le_of_isOpenSubspace {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) :
    ∃ μ : Cardinal.{u}, μ < B.cutoff ∧ ∀ (V : BigFppfOver B S hS) (G : Subfunctor X),
      IsOpenSubspace B S hS G → Nonempty (yoneda.obj V ≅ G.toFunctor) →
      ((BigFppfOver.toScheme B S hS).obj V).size ≤ μ := by
  obtain ⟨U, a, hsurj, hetale⟩ := hX.exists_atlas
  refine ⟨(2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ ((BigFppfOver.toScheme B S hS).obj U).size,
    B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit U.left.property),
    fun V G hG ⟨e⟩ => size_le_two_pow_two_pow_size_of_atlas B S hS hsurj hetale
      (MorphismProperty.RespectsIso.precomp _ e.hom G.ι hG.2)⟩

/-! ### The schematic locus -/

/-- Let `(X_i)` be a family of open subspaces of a sheaf that are schemes. If the index set has
cardinality less than the cutoff of the site and the sizes of the `X_i` are bounded by a cardinal
less than the cutoff, then the sheafification of the union of the `X_i` is a scheme. -/
theorem isRepresentable_sheafify_iSup_of_size_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) (hι : Cardinal.mk ι < B.cutoff)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hsize : ∀ (i : ι) (T : BigFppfOver B S hS), Nonempty (yoneda.obj T ≅ (X i).toFunctor) →
      ((BigFppfOver.toScheme B S hS).obj T).size ≤ μ) :
    ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable := by
  obtain ⟨T, w, f, -, hfopen, hfls⟩ := exists_charts_sheafify_iSup B S hS X hXopen hXrep
  exact isRepresentable_of_openCharts
    ⟨((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor,
      (isSheaf_iff_isSheaf_of_type _ _).2
        ((⨆ i, X i).sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1 hF))⟩
    T f hfopen hι hμ (fun i => hsize i (T i) ⟨w i⟩) hfls

/-- Let `(X_i)` be a family of open subspaces of a sheaf that are schemes. If the index set has
cardinality less than the cutoff of the site and the sizes of the `X_i` are bounded by a cardinal
less than the cutoff, then the sheafification of the union of the `X_i` is an open subspace. -/
theorem isOpenSubspace_sheafify_iSup_of_size_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) (hι : Cardinal.mk ι < B.cutoff)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hsize : ∀ (i : ι) (T : BigFppfOver B S hS), Nonempty (yoneda.obj T ≅ (X i).toFunctor) →
      ((BigFppfOver.toScheme B S hS).obj T).size ≤ μ) :
    IsOpenSubspace B S hS ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)) := by
  have := isRepresentable_sheafify_iSup_of_size_le B S hS hF X hXopen hXrep hι hμ hsize
  exact isOpenSubspace_sheafify_iSup_of_isRepresentable B S hS hF X hXopen

/-- Let `(X_i)` be a family of open subspaces of an algebraic space that are schemes and whose union
contains every such open subspace. If the index set has cardinality less than the cutoff of the site
and the sizes of the `X_i` are bounded by a cardinal less than the cutoff, then the schematic locus
is the sheafification of the union. -/
theorem schematicLocus_eq_sheafify_iSup_of_size_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenSubspace B S hS (X i))
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable)
    (hcof : ∀ G : Subfunctor F, IsOpenSubspace B S hS G → G.toFunctor.IsRepresentable →
      G ≤ ⨆ i, X i)
    (hι : Cardinal.mk ι < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hsize : ∀ (i : ι) (T : BigFppfOver B S hS), Nonempty (yoneda.obj T ≅ (X i).toFunctor) →
      ((BigFppfOver.toScheme B S hS).obj T).size ≤ μ) :
    schematicLocus B S hS F = (⨆ i, X i).sheafify (BigFppfOver.topology B S hS) :=
  schematicLocus_eq_sheafify_iSup_of_isOpenSubspace B S hS X hcof
      (isOpenSubspace_sheafify_iSup_of_size_le B S hS hF.isSheaf X
        (fun i => (hXopen i).2) hXrep hι hμ hsize)
      (isRepresentable_sheafify_iSup_of_size_le B S hS hF.isSheaf X
        (fun i => (hXopen i).2) hXrep hι hμ hsize)

/-- Let `(X_i)` be a family of open subspaces of an algebraic space that are schemes and whose union
contains every such open subspace. If the index set has cardinality less than the cutoff of the site
and the sizes of the `X_i` are bounded by a cardinal less than the cutoff, then the schematic locus
is an open subspace and a scheme (see [Stacks, Tag 03JH]). -/
theorem isOpenSubspace_and_isRepresentable_schematicLocus_of_size_le
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenSubspace B S hS (X i))
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable)
    (hcof : ∀ G : Subfunctor F, IsOpenSubspace B S hS G → G.toFunctor.IsRepresentable →
      G ≤ ⨆ i, X i)
    (hι : Cardinal.mk ι < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hsize : ∀ (i : ι) (T : BigFppfOver B S hS), Nonempty (yoneda.obj T ≅ (X i).toFunctor) →
      ((BigFppfOver.toScheme B S hS).obj T).size ≤ μ) :
    IsOpenSubspace B S hS (schematicLocus B S hS F) ∧
      (schematicLocus B S hS F).toFunctor.IsRepresentable := by
  rw [schematicLocus_eq_sheafify_iSup_of_size_le B S hS hF X hXopen hXrep hcof hι hμ hsize]
  exact ⟨isOpenSubspace_sheafify_iSup_of_size_le B S hS hF.isSheaf X
      (fun i => (hXopen i).2) hXrep hι hμ hsize,
    isRepresentable_sheafify_iSup_of_size_le B S hS hF.isSheaf X
      (fun i => (hXopen i).2) hXrep hι hμ hsize⟩

/-- If every nonempty open subspace of an algebraic space `X` contains a nonempty open subspace that
is a scheme, then `X` has a dense open subspace that is a scheme. -/
theorem exists_denseRange_isRepresentable_isOpenSubspace_of_isAlgebraicSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hnonempty : ∀ G : Subfunctor X, IsOpenSubspace B S hS G →
      (Set.range (pointsMap B S hS G.toFunctor G.ι)).Nonempty →
      ∃ H : Subfunctor X, H ≤ G ∧ IsOpenSubspace B S hS H ∧
        H.toFunctor.IsRepresentable ∧
        (Set.range (pointsMap B S hS H.toFunctor H.ι)).Nonempty) :
    ∃ G : Subfunctor X, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      DenseRange (pointsMap B S hS G.toFunctor G.ι) := by
  classical
  obtain ⟨μ, hμ, hbound⟩ := exists_lt_cutoff_size_le_of_isOpenSubspace B S hS hX
  have hsmall := small_isRepresentable_isOpenSubspace B S hS hX
  obtain ⟨hopen, hrep⟩ := isOpenSubspace_and_isRepresentable_schematicLocus_of_size_le
    B S hS hX (fun i => ((equivShrink _).symm i).1)
    (fun i => ((equivShrink _).symm i).2.1) (fun i => ((equivShrink _).symm i).2.2)
    (le_iSup_equivShrink_symm B S hS)
    (mk_shrink_lt_cutoff B S hS hX) hμ (fun i T hT => hbound T _ ((equivShrink _).symm i).2.1 hT)
  exact ⟨schematicLocus B S hS X, hopen, hrep,
    denseRange_pointsMap_schematicLocus_ι_of_isAlgebraicSpace B S hS hX hnonempty⟩

end AlgebraicGeometry.Space

end
