/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcOpenSubspaceDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcCoveringRefinement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Constructible.Homeomorph
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Fpqc descent of open subspaces

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_preimage`: the preimage of an open subspace is an open
  subspace.
* `AlgebraicGeometry.Space.isOpen_of_fpqc_preimages`,
  `AlgebraicGeometry.Space.isOpen_of_fpqcCovering_preimages`: a set of points of a scheme or an
  algebraic space is open if its preimages under an fpqc covering are.
* `AlgebraicGeometry.Space.jointly_surjective_points_of_fpqcCovering`: an fpqc covering is jointly
  surjective on points.
* `AlgebraicGeometry.Space.existsUnique_openSubspace_of_fpqcCovering`: open subspaces of the
  members of an fpqc covering that agree on the fibre products come from a unique open subspace.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

attribute [local instance] pointTopology

/-- A point lies in the preimage of a subfunctor if and only if its image lies in the subfunctor. -/
private theorem pointsRange_preimage_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ X) (Z : Subfunctor X)
    (x : points B S hS Y) :
    x ∈ Set.range (pointsMap B S hS (Z.preimage f).toFunctor (Z.preimage f).ι) ↔
      pointsMap B S hS Y f x ∈ Set.range (pointsMap B S hS Z.toFunctor Z.ι) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨pointsMap B S hS (Z.preimage f).toFunctor (Z.fromPreimage f) q, ?_⟩
    simp only [← Function.comp_apply (f := pointsMap B S hS _ _), ← pointsMap_comp,
      Subfunctor.fromPreimage_ι]
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ :=
      exists_points_of_isPullback B S hS (Subfunctor.isPullback_preimage f Z) z x hz
    exact ⟨w, hw⟩

/-- The preimage of an open subspace under a morphism of algebraic spaces over `S` is an open
subspace. -/
theorem isOpenSubspace_preimage
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : Y ⟶ X) (Z : Subfunctor X)
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsOpenSubspace B S hS Z) :
    IsOpenSubspace B S hS (Z.preimage f) :=
  isSubspaceWith_preimage f Z hX hY hZ

/-- A subset of a scheme is open if its preimages under the members of an fpqc covering family are
open. -/
theorem isOpen_of_fpqc_preimages
    {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ Y)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage Y)
    (W : Set Y) (hW : ∀ i, IsOpen ((f i) ⁻¹' W)) : IsOpen W := by
  obtain ⟨V, heq, -⟩ := existsUnique_isOpen_preimage_eq_of_mem_fpqcPrecoverage X f hf
    (fun i ↦ ⟨(f i) ⁻¹' W, hW i⟩) (fun i j ↦ TopologicalSpace.Opens.ext (by
      change ((pullback.fst (f i) (f j)) ≫ f i) ⁻¹' W =
        ((pullback.snd (f i) (f j)) ≫ f j) ⁻¹' W
      rw [pullback.condition]))
  have hVW : (V : Set Y) = W := by
    ext y
    obtain ⟨i, x, rfl⟩ := AlgebraicGeometry.fpqc_jointly_surjective f hf y
    exact Set.ext_iff.mp
      (congrArg (fun U : (X i).Opens ↦ (U : Set (X i))) (heq i)) x
  exact hVW ▸ V.2

/-- Let the composite of a morphism `w : W ⟶ T` of schemes with `y : T ⟶ Y` be `l ≫ f`. For a point
`x` of `W` the image of `w x` under `y` is the image of `x` under `f ∘ l`. -/
private theorem pointsMap_comp_comm_symm
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {T W : BigFppfOver B S hS} {w : W ⟶ T}
    {y : yoneda.obj T ⟶ Y} {l : yoneda.obj W ⟶ X} (h : l ≫ f = yoneda.map w ≫ y)
    (x : (BigFppfOver.toScheme B S hS).obj W) :
    pointsMap B S hS (yoneda.obj T) y
        ((schemePointsHomeomorph B S hS T).symm ((BigFppfOver.toScheme B S hS).map w x)) =
      pointsMap B S hS X f
        (pointsMap B S hS (yoneda.obj W) l ((schemePointsHomeomorph B S hS W).symm x)) := by
  rw [← schemePointsHomeomorph_symm_naturality]
  simpa only [pointsMap_comp, Function.comp_apply] using
    (congrArg (fun k ↦ pointsMap B S hS _ k ((schemePointsHomeomorph B S hS W).symm x)) h).symm

/-- An fpqc covering family of algebraic spaces over `S` is jointly surjective on points. -/
theorem jointly_surjective_points_of_fpqcCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : ∀ i, X i ⟶ Y) (hf : IsFpqcCovering B S hS f)
    (y : points B S hS Y) :
    ∃ i, y ∈ Set.range (pointsMap B S hS (X i) (f i)) := by
  induction y using Quot.ind with
  | _ p =>
    let A := p.siteObject B S hS Y
    let g : yoneda.obj A ⟶ Y := yonedaEquiv.symm p.value
    let q : FieldValuedPoint B S hS (yoneda.obj A) := ⟨p.carrier, p.contained, p.toBase, 𝟙 A⟩
    have hp : pointsMap B S hS (yoneda.obj A) g q.class = p.class := by
      change (FieldValuedPoint.map B S hS (yoneda.obj A) g q).class = _
      congr 1
      change (⟨p.carrier, p.contained, p.toBase, Y.map (𝟙 A).op p.value⟩ :
        FieldValuedPoint B S hS Y) = p
      simp
    obtain ⟨W, hW, hWf⟩ := exists_fpqcCovering_refinement hf g
    obtain ⟨k, x, hx⟩ :=
      fpqc_jointly_surjective _ hW (schemePointsHomeomorph B S hS A q.class)
    obtain ⟨i, l, hl⟩ := hWf k
    refine ⟨i, pointsMap B S hS _ l ((schemePointsHomeomorph B S hS (W.X k)).symm x), ?_⟩
    rw [← pointsMap_comp_comm_symm B S hS hl, hx, Homeomorph.symm_apply_apply, hp]

/-- A set of points of an algebraic space over `S` is open if its preimages under the members of an
fpqc covering family are open. -/
theorem isOpen_of_fpqcCovering_preimages
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (f : ∀ i, X i ⟶ Y) (hf : IsFpqcCovering B S hS f)
    (T : Set (points B S hS Y))
    (hT : ∀ i, @IsOpen _ (pointTopology B S hS (X i))
      (pointsMap B S hS (X i) (f i) ⁻¹' T)) :
    @IsOpen _ (pointTopology B S hS Y) T := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hY.exists_atlas
  rw [← Set.image_preimage_eq T
    ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY U a).1 haSurj)]
  refine AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a haEtale _ ?_
  rw [← (schemePointsHomeomorph B S hS U).symm.isOpen_preimage]
  obtain ⟨W, hW, hWf⟩ := exists_fpqcCovering_refinement hf a
  refine isOpen_of_fpqc_preimages _ hW _ fun k ↦ ?_
  obtain ⟨i, l, hl⟩ := hWf k
  convert ((hT i).preimage (continuous_pointsMap B S hS l)).preimage
    (schemePointsHomeomorph B S hS (W.X k)).symm.continuous using 1
  ext x
  simp only [Set.mem_preimage, pointsMap_comp_comm_symm B S hS hl]

/-- Two open subspaces with the same points are equal. -/
private theorem openSubspace_ext
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {V W : Subfunctor F} (hV : IsOpenSubspace B S hS V)
    (hW : IsOpenSubspace B S hS W)
    (heq : Set.range (pointsMap B S hS V.toFunctor V.ι) =
      Set.range (pointsMap B S hS W.toFunctor W.ι)) : V = W := by
  let : TopologicalSpace (points B S hS F) :=
    pointTopology B S hS F
  have h := (openSubspacesOrderIso B S hS F hF).injective
    (a₁ := ⟨V, hV⟩) (a₂ := ⟨W, hW⟩) (TopologicalSpace.Opens.ext <|
      (openSubspacesOrderIso_apply B S hS F hF ⟨V, hV⟩).trans
        (heq.trans (openSubspacesOrderIso_apply B S hS F hF ⟨W, hW⟩).symm))
  exact congrArg Subtype.val h

/-- Let `Wᵢ` be subfunctors of the sources of `fᵢ : Tᵢ ⟶ T` whose preimages in the fibre products
`Tᵢ ×[T] Tⱼ` agree. The preimage in `Tⱼ` of the union of the images of the `Wᵢ` has the points of
`Wⱼ`. -/
private theorem preimage_iUnion_image_pointsRange
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {T : AlgebraicSpaces B S hS} {Tᵢ : I → AlgebraicSpaces B S hS}
    (f : ∀ i, Tᵢ i ⟶ T) (W : ∀ i, Subfunctor (Tᵢ i).1)
    (hW : ∀ i j, (W i).preimage (pullback.fst (f i).hom (f j).hom) =
      (W j).preimage (pullback.snd (f i).hom (f j).hom)) (j : I) :
    pointsMap B S hS (Tᵢ j).1 (f j).hom ⁻¹' (⋃ i, pointsMap B S hS (Tᵢ i).1 (f i).hom ''
        Set.range (pointsMap B S hS (W i).toFunctor (W i).ι)) =
      Set.range (pointsMap B S hS (W j).toFunctor (W j).ι) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_iUnion.2 ⟨j, x, hx, rfl⟩⟩
  obtain ⟨i, y, hy, hyx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨z, rfl, rfl⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback (f i).hom (f j).hom) y x hyx
  have hz := (pointsRange_preimage_iff B S hS _ (W i) z).2 hy
  rw [hW i j] at hz
  exact (pointsRange_preimage_iff B S hS _ (W j) z).1 hz

/-- **Stacks 04P1.** Let `{Tᵢ ⟶ T}` be an fpqc covering family of algebraic spaces over `S`. Open
subspaces `Wᵢ` of `Tᵢ` whose preimages in the fibre products `Tᵢ ×[T] Tⱼ` agree are the preimages
of a unique open subspace of `T`. -/
@[stacks 04P1]
theorem existsUnique_openSubspace_of_fpqcCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {T : AlgebraicSpaces B S hS}
    {Tᵢ : I → AlgebraicSpaces B S hS}
    (f : ∀ i, Tᵢ i ⟶ T)
    (hf : IsFpqcCovering B S hS (fun i ↦ (f i).hom))
    (Wᵢ : ∀ i, {W : Subfunctor (Tᵢ i).1 // IsOpenSubspace B S hS W})
    (hW : ∀ i j,
      (Wᵢ i).1.preimage (pullback.fst (f i).hom (f j).hom) =
        (Wᵢ j).1.preimage (pullback.snd (f i).hom (f j).hom)) :
    ∃! W : {W : Subfunctor T.1 // IsOpenSubspace B S hS W},
      ∀ i, W.1.preimage (f i).hom = (Wᵢ i).1 := by
  let W := ⋃ i, pointsMap B S hS (Tᵢ i).1 (f i).hom ''
    Set.range (pointsMap B S hS (Wᵢ i).1.toFunctor (Wᵢ i).1.ι)
  have hpre := preimage_iUnion_image_pointsRange B S hS f (fun i ↦ (Wᵢ i).1) hW
  have hopen : IsOpen W := by
    refine isOpen_of_fpqcCovering_preimages B S hS T.property (fun i ↦ (f i).hom) hf W fun i ↦ ?_
    rw [hpre, ← openSubspacesOrderIso_apply B S hS _ (Tᵢ i).property (Wᵢ i)]
    exact TopologicalSpace.Opens.isOpen _
  let e := openSubspacesOrderIso B S hS T.1 T.property
  let O := e.symm ⟨W, hopen⟩
  have hO : Set.range (pointsMap B S hS O.1.toFunctor O.1.ι) = W := by
    rw [← openSubspacesOrderIso_apply B S hS T.1 T.property O]
    exact congrArg (fun U : TopologicalSpace.Opens (points B S hS T.1) ↦ U.1)
      (e.apply_symm_apply ⟨W, hopen⟩)
  have hpull (i : I) : O.1.preimage (f i).hom = (Wᵢ i).1 := by
    apply openSubspace_ext B S hS (Tᵢ i).property
      (isOpenSubspace_preimage B S hS (f i).hom O.1 T.property (Tᵢ i).property O.2)
      (Wᵢ i).2
    ext x
    rw [pointsRange_preimage_iff, hO]
    exact Set.ext_iff.mp (hpre i) x
  refine ⟨O, hpull, ?_⟩
  intro O' hO'
  apply Subtype.ext
  apply openSubspace_ext B S hS T.property O'.2 O.2
  ext y
  obtain ⟨i, x, rfl⟩ := jointly_surjective_points_of_fpqcCovering B S hS
    (fun i ↦ (f i).hom) hf y
  rw [← pointsRange_preimage_iff, ← pointsRange_preimage_iff, hO' i, hpull i]

end AlgebraicGeometry.Space

end
