/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiLocallyQuasiSeparatedTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods

/-!
# Zariski locally quasi-separated algebraic spaces

For an algebraic space `F` over a scheme `S` the following are equivalent (Stacks 03W7):

1. `F` is Zariski locally quasi-separated over `S`;
2. `F` is Zariski locally quasi-separated;
3. `F` has a Zariski covering by open subspaces with a quasi-compact surjective étale morphism from
   an affine scheme;
4. the same as (3), with affine schemes that map into affine opens of `S`.

## Main definitions

* `AlgebraicGeometry.Space.HasAffineQuasiCompactEtaleCover`: condition (3).
* `AlgebraicGeometry.Space.HasAffineQuasiCompactEtaleCoverIntoAffineBase`: condition (4).

## Main results

* `AlgebraicGeometry.Space.isZariskiLocallyQuasiSeparatedOver_tfae`: the equivalence.

## References

* [Stacks Project, Tag 03W7](https://stacks.math.columbia.edu/tag/03W7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Subfunctor

/-- The restriction of a subfunctor of `F` along a functor `H`, a subfunctor of `H ⋙ F`. -/
def whiskerLeft {C : Type*} [Category* C] {D : Type*} [Category* D] (H : D ⥤ C)
    {F : C ⥤ Type*} (G : Subfunctor F) : Subfunctor (H ⋙ F) where
  obj U := G.obj (H.obj U)
  map i := G.map (H.map i)

/-- The sections of `whiskerLeft H G` over `U` are the sections of `G` over `H.obj U`. -/
@[simp]
theorem whiskerLeft_obj {C : Type*} [Category* C] {D : Type*} [Category* D] (H : D ⥤ C)
    {F : C ⥤ Type*} (G : Subfunctor F) (U : D) :
    (whiskerLeft H G).obj U = G.obj (H.obj U) := rfl

end CategoryTheory.Subfunctor

namespace CategoryTheory.OverShriek

/-- For a morphism `g : Y ⟶ X`, the unit `G ⟶ g⁻¹g_!G` for presheaves on the slice categories is a
monomorphism. -/
@[sga "4 I 5.14" "special case"]
theorem mono_relocalizeAdjunction_unit_app {C : Type u} [Category* C] {X Y : C} (g : Y ⟶ X)
    (G : (Over Y)ᵒᵖ ⥤ Type _) : Mono ((relocalizeAdjunction g).unit.app G) := by
  have hunit : (relocalizeAdjunction g).unit.app G =
      relocalizeToRestricted g (𝟙 ((relocalizePresheafFunctor g).obj G)) := by
    simp [relocalizeAdjunction]
  rw [NatTrans.mono_iff_mono_app]
  intro A
  rw [mono_iff_injective]
  intro x y h
  rw [hunit] at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2

end CategoryTheory.OverShriek

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Images of open subspaces -/

/-- Let open subspaces `U i` cover `F` and open subspaces `V i j` cover `U i`. Then the `V i j`
cover `F`. -/
theorem isZariskiCover_range_ι_comp {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (I : Type u) (U : I → Subfunctor F)
    (hU : IsZariskiCover B S hS I U) (J : I → Type u)
    (V : ∀ i, J i → Subfunctor (U i).toFunctor)
    (hV : ∀ i, IsZariskiCover B S hS (J i) (V i)) :
    IsZariskiCover B S hS (Σ i, J i)
      (fun ij ↦ Subfunctor.range ((V ij.1 ij.2).ι ≫ (U ij.1).ι)) := by
  classical
  set W : (Σ i, J i) → Subfunctor F := fun ij ↦
    Subfunctor.range ((V ij.1 ij.2).ι ≫ (U ij.1).ι)
  have hWopen : ∀ ij, IsOpenSubspace B S hS (W ij) := fun ij ↦
    isOpenSubspace_subfunctorRange B S hS ((hV ij.1).1 ij.2).1
      (isOpenImmersion_comp B S hS _ _ ((hV ij.1).1 ij.2).2 (hU.1 ij.1).2)
  refine (isZariskiCover_iff_iUnion_points B S hS F hF (Σ i, J i) W hWopen).2 ?_
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hUpts := (isZariskiCover_iff_iUnion_points B S hS F hF I U hU.1).mp hU
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp (hUpts ▸ Set.mem_univ x)
  have hVpts := (isZariskiCover_iff_iUnion_points B S hS (U i).toFunctor (hU.1 i).1
    (J i) (V i) (hV i).1).mp (hV i)
  obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp (hVpts ▸ Set.mem_univ y)
  refine Set.mem_iUnion.mpr ⟨⟨i, j⟩,
    pointsMap B S hS (V i j).toFunctor (Subfunctor.toRange ((V i j).ι ≫ (U i).ι)) z, ?_⟩
  calc pointsMap B S hS (W ⟨i, j⟩).toFunctor (W ⟨i, j⟩).ι
        (pointsMap B S hS (V i j).toFunctor (Subfunctor.toRange ((V i j).ι ≫ (U i).ι)) z)
      = pointsMap B S hS (V i j).toFunctor
          (Subfunctor.toRange ((V i j).ι ≫ (U i).ι) ≫ (W ⟨i, j⟩).ι) z := by
        rw [pointsMap_comp]; rfl
    _ = pointsMap B S hS (V i j).toFunctor ((V i j).ι ≫ (U i).ι) z := by
        rw [Subfunctor.toRange_ι]
    _ = pointsMap B S hS (U i).toFunctor (U i).ι
          (pointsMap B S hS (V i j).toFunctor (V i j).ι z) := by
        rw [pointsMap_comp]; rfl
    _ = x := by rw [hz, hy]

/-! ### Restriction of the base scheme -/

section Restrict

variable (S' : Scheme.{u}) (hS' : B.Contains S') (g : B.obj hS ⟶ B.obj hS')

/-- Restriction of a presheaf along `S ⟶ S'` preserves quasi-separatedness over the base. -/
theorem isQuasiSeparatedOver_relocalizeRestrict
    (F : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u) (hF : IsQuasiSeparatedOver B S' hS' F) :
    IsQuasiSeparatedOver B S hS ((OverShriek.relocalizeRestrict g).obj F) := by
  have : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have hrestrict := OverShriek.relative_relocalizeRestrict_map g
    (inverseImage_restrictReindexSnd B S S' hS hS' g
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})) hF
  have heq : (OverShriek.relocalizeRestrict g).map (diag F) ≫
      prodComparison (OverShriek.relocalizeRestrict g) F F =
        diag ((OverShriek.relocalizeRestrict g).obj F) := by
    refine prod.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, prodComparison_fst, prodComparison_snd, ← Functor.map_comp,
        prod.lift_fst, prod.lift_snd] <;>
      exact (OverShriek.relocalizeRestrict g).map_id F
  have hdiag := MorphismProperty.RespectsIso.postcomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    (prodComparison (OverShriek.relocalizeRestrict g) F F) _ hrestrict
  rwa [heq] at hdiag

/-- Restriction of presheaves along `S ⟶ S'` preserves local surjectivity. -/
theorem isLocallySurjective_relocalizeRestrict_map
    {F G : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S' hS') f) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      ((OverShriek.relocalizeRestrict g).map f) := by
  constructor
  intro A x
  change (Presheaf.imageSieve f x).functorPullback (Over.map g) ∈
    B.topology.over (B.obj hS) A
  rw [B.topology.mem_over_iff, Sieve.overEquiv_functorPullback_map]
  exact (B.topology.mem_over_iff _).mp (hf.imageSieve_mem x)

/-- Let subfunctors `U i` cover the presheaf `g_!F` over `S'`.  Then their preimages under the unit
`F ⟶ g⁻¹g_!F` cover `F`. -/
private theorem isLocallySurjective_sigmaDesc_preimage_unit
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) {I : Type u}
    (U : I → Subfunctor ((OverShriek.relocalizePresheafFunctor g).obj F))
    (hU : Presheaf.IsLocallySurjective (BigFppfOver.topology B S' hS')
      (Sigma.desc fun i ↦ (U i).ι)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ ((Subfunctor.whiskerLeft (Over.map g).op (U i)).preimage
        ((OverShriek.relocalizeAdjunction g).unit.app F)).ι) := by
  set η := (OverShriek.relocalizeAdjunction g).unit.app F
  let V (i : I) : Subfunctor F := (Subfunctor.whiskerLeft (Over.map g).op (U i)).preimage η
  have hd := isLocallySurjective_relocalizeRestrict_map B S hS S' hS' g _ hU
  refine ⟨fun {A} x ↦ (BigFppfOver.topology B S hS).superset_covering ?_
    (hd.imageSieve_mem (η.app (Opposite.op A) x))⟩
  rintro T k ⟨y, hy⟩
  obtain ⟨⟨i⟩, z, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves
      ((evaluation (BigFppfOver B S' hS')ᵒᵖ (Type u)).obj (Opposite.op ((Over.map g).obj T)))
      (colimit.isColimit (Discrete.functor fun i ↦ (U i).toFunctor))) y
  have hz : (U i).ι.app (Opposite.op ((Over.map g).obj T)) z =
      η.app (Opposite.op T) (F.map k.op x) :=
    ((congrArg (fun m ↦ m.app (Opposite.op ((Over.map g).obj T)) z)
      (Sigma.ι_comp_desc (fun i ↦ (U i).ι) i)).symm.trans hy).trans (η.naturality_apply k.op x).symm
  let z' : (V i).toFunctor.obj (Opposite.op T) := ⟨F.map k.op x, by
    change η.app (Opposite.op T) (F.map k.op x) ∈ (U i).obj _
    exact hz ▸ z.property⟩
  exact ⟨(Sigma.ι (fun i ↦ (V i).toFunctor) i).app (Opposite.op T) z',
    congrArg (fun m ↦ m.app (Opposite.op T) z') (Sigma.ι_comp_desc (fun i ↦ (V i).ι) i)⟩

end Restrict

/-! ### Conditions equivalent to being Zariski locally quasi-separated -/

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The presheaf `G` has a quasi-compact surjective étale morphism from an affine scheme. -/
abbrev HasAffineQuasiCompactEtaleAtlas (G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ G),
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
    IsQuasiCompact B S hS f ∧
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f ∧
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f

/-- The presheaf `G` has a quasi-compact surjective étale morphism from an affine scheme that maps
into an affine open of `S`. -/
abbrev HasAffineQuasiCompactEtaleAtlasIntoAffineBase
    (G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ G) (V : S.Opens),
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
    IsAffineOpen V ∧
    (∀ t : (BigFppfOver.toScheme B S hS).obj U, (B.inclusion.map U.hom) t ∈ V) ∧
    IsQuasiCompact B S hS f ∧
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f ∧
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f

/-- The presheaf `F` has a Zariski covering by open subspaces with a quasi-compact surjective étale
morphism from an affine scheme (Stacks 03W7, condition (3)). -/
abbrev HasAffineQuasiCompactEtaleCover (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (I : Type u) (X : I → Subfunctor F), IsZariskiCover B S hS I X ∧
    ∀ i, HasAffineQuasiCompactEtaleAtlas B S hS (X i).toFunctor

/-- The presheaf `F` has a Zariski covering by open subspaces with a quasi-compact surjective étale
morphism from an affine scheme that maps into an affine open of `S` (Stacks 03W7, condition (4)). -/
abbrev HasAffineQuasiCompactEtaleCoverIntoAffineBase
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (I : Type u) (X : I → Subfunctor F), IsZariskiCover B S hS I X ∧
    ∀ i, HasAffineQuasiCompactEtaleAtlasIntoAffineBase B S hS (X i).toFunctor

/-- If `F` has a Zariski covering by open subspaces with quasi-compact surjective étale morphisms
from affine schemes over affine opens of `S`, it has one with such morphisms from affine schemes
([Stacks, Tag 03W7], (4) implies (3)). -/
theorem hasAffineQuasiCompactEtaleCover_of_hasAffineQuasiCompactEtaleCoverIntoAffineBase
    (h : HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS F) :
    HasAffineQuasiCompactEtaleCover B S hS F := by
  obtain ⟨I, X, hcover, hdata⟩ := h
  refine ⟨I, X, hcover, fun i ↦ ?_⟩
  obtain ⟨U, f, _, hU, _, _, hqc, hsurj, hetale⟩ := hdata i
  exact ⟨U, f, hU, hqc, hsurj, hetale⟩

/-- Let `X` be a Zariski covering of an algebraic space `F` such that every étale morphism from an
affine scheme over an affine open of `S` onto an open subspace of some `X i` is quasi-compact. Then
`F` has a Zariski covering by open subspaces with quasi-compact surjective étale morphisms from
affine schemes over affine opens of `S`. -/
private theorem hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isQuasiCompact
    (hF : IsAlgebraicSpace B S hS F) (I : Type u) (X : I → Subfunctor F)
    (hX : IsZariskiCover B S hS I X)
    (hqc : ∀ i (Y : Subfunctor (X i).toFunctor), IsAlgebraicSpace B S hS Y.toFunctor →
      ∀ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ Y.toFunctor) (V : S.Opens),
        IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) f →
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) f →
        IsAffineOpen V → (∀ t : (BigFppfOver.toScheme B S hS).obj U,
          (B.inclusion.map U.hom) t ∈ V) → IsQuasiCompact B S hS f) :
    HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS F := by
  classical
  choose J Y hYcover hYdata using fun i ↦
    exists_zariski_cover_affine_etale_atlas B S hS (X i).toFunctor (hX.1 i).1
  refine ⟨Σ i, J i, fun ij ↦ Subfunctor.range ((Y ij.1 ij.2).ι ≫ (X ij.1).ι),
    isZariskiCover_range_ι_comp B S hS hF I X hX J Y hYcover, fun ij ↦ ?_⟩
  obtain ⟨U, f, V, hU, hsurj, hetale, hV, hbase⟩ := hYdata ij.1 ij.2
  have : Mono ((Y ij.1 ij.2).ι ≫ (X ij.1).ι) := inferInstance
  set e : (Y ij.1 ij.2).toFunctor ≅
      (Subfunctor.range ((Y ij.1 ij.2).ι ≫ (X ij.1).ι)).toFunctor :=
    asIso (Subfunctor.toRange ((Y ij.1 ij.2).ι ≫ (X ij.1).ι))
  have hmapsTo := hbase U (f.app (Opposite.op U) (𝟙 U))
  exact ⟨U, f ≫ e.hom, V, hU, hV, hmapsTo,
    IsQuasiCompact.postcomp_iso B S hS f e
      (hqc ij.1 (Y ij.1 ij.2) ((hYcover ij.1).1 ij.2).1 U f V hU hsurj hetale hV hmapsTo),
    MorphismProperty.RespectsIso.postcomp _ e.hom f hsurj,
    MorphismProperty.RespectsIso.postcomp _ e.hom f hetale⟩

/-- If `F` is Zariski locally quasi-separated over `S`, it has a Zariski covering by open subspaces
with quasi-compact surjective étale morphisms from affine schemes over affine opens of `S` ([Stacks,
Tag 03W7], (1) implies (4)). -/
theorem hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isZariskiLocallyQuasiSeparatedOver
    (hF : IsAlgebraicSpace B S hS F)
    (h : IsZariskiLocallyQuasiSeparatedOver B S hS F) :
    HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS F := by
  obtain ⟨I, X, hXcover, hXqs⟩ := h
  exact hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isQuasiCompact B S hS hF I X hXcover
    fun i Y hY U f V hU hsurj hetale hV hbase ↦
      isQuasiCompact_of_isQuasiSeparatedOver_affineEtaleAtlas B S hS hY U f hU
        (isAffine_prod_of_mapsTo_isAffineOpen B S hS U hU V hV hbase)
        (isQuasiSeparatedOver_subfunctor B S hS (hXqs i) Y) hsurj hetale

/-- If `F` has a Zariski covering by open subspaces with quasi-compact surjective étale morphisms
from affine schemes, it has one where these schemes lie over affine opens of `S` ([Stacks, Tag
03W7], (3) implies (4)). -/
theorem hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_hasAffineQuasiCompactEtaleCover
    (hF : IsAlgebraicSpace B S hS F) (h : HasAffineQuasiCompactEtaleCover B S hS F) :
    HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS F := by
  obtain ⟨I, X, hXcover, hXdata⟩ := h
  refine hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isQuasiCompact B S hS hF I X hXcover
    fun i Y _ U f _ hU _ _ _ _ ↦ ?_
  obtain ⟨U₀, q₀, hU₀, hq₀, hq₀surj, hq₀etale⟩ := hXdata i
  exact IsQuasiCompact.of_comp_mono B S hS f Y.ι
    (isQuasiCompact_of_isAffine_of_isQuasiCompact_atlas B S hS (hXcover.1 i).1
      U₀ q₀ hU₀ hq₀ hq₀surj hq₀etale U (f ≫ Y.ι) hU)

/-- If `F` has a Zariski covering by open subspaces with quasi-compact surjective étale morphisms
from affine schemes over affine opens of `S`, it is Zariski locally quasi-separated over `S`
([Stacks, Tag 03W7], (4) implies (1)). -/
theorem isZariskiLocallyQuasiSeparatedOver_of_hasAffineQuasiCompactEtaleCoverIntoAffineBase
    (h : HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS F) :
    IsZariskiLocallyQuasiSeparatedOver B S hS F := by
  obtain ⟨I, X, hcover, hdata⟩ := h
  refine ⟨I, X, hcover, fun i ↦ ?_⟩
  obtain ⟨U, f, V, hU, hV, hbase, hqc, hsurj, hetale⟩ := hdata i
  exact isQuasiSeparatedOver_of_isQuasiCompact_affineEtaleAtlas B S hS (hcover.1 i).1 U f hU
    (isAffine_prod_of_mapsTo_isAffineOpen B S hS U hU V hV hbase) hqc hsurj hetale

/-- If `F` has a Zariski covering by open subspaces with quasi-compact surjective étale morphisms
from affine schemes, it is Zariski locally quasi-separated over `Spec ℤ` ([Stacks, Tag 03W7], (3)
implies (2)). -/
theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_hasAffineQuasiCompactEtaleCover
    (h : HasAffineQuasiCompactEtaleCover B S hS F) :
    IsAbsolutelyZariskiLocallyQuasiSeparated B S hS F := by
  obtain ⟨I, X, hcover, hdata⟩ := h
  refine isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover B S hS F I X hcover
    fun i ↦ ?_
  obtain ⟨U, f, hU, hqc, hsurj, hetale⟩ := hdata i
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  refine isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS
    (X i).toFunctor (hcover.1 i).1 ?_
  refine isQuasiSeparated_of_etaleAtlas_quasiCompact_projection B S hS (X i).toFunctor
    (hcover.1 i).1 ⟨U, f, inferInstance, hsurj, hetale, Or.inr ?_⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f f)
    (presheafQuasiCompact_of_isQuasiCompact_affineEtaleAtlas B S hS (hcover.1 i).1 U f hU
      hqc hsurj hetale)

private theorem isZariskiLocallyQuasiSeparatedOver_of_isAbsolutelyZariskiLocallyQuasiSeparated_aux
    {B : BigFppfSite} {S : Scheme} (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {I : Type u} {U : I → Subfunctor (viewOverIntegers B S hS F)}
    (hcover : IsZariskiCover B (⊤_ Scheme) (BigFppfSite.contains_terminal B) I U) (hqs : ∀ (i : I),
      IsQuasiSeparatedOver B (⊤_ Scheme) (BigFppfSite.contains_terminal B) (U i).toFunctor)
    [(AlgebraicGeometry.IsOpenImmersion.inverseImage
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange] :
    let b : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
    let L := OverShriek.relocalizePresheafFunctor b
    let R := OverShriek.relocalizeRestrict b
    let η := (OverShriek.relocalizeAdjunction b).unit.app F
    ∀ [Mono η],
    let W (i : I) : Subfunctor (R.obj (L.obj F)) := Subfunctor.whiskerLeft (Over.map b).op (U i)
    IsAlgebraicSpace B S hS (R.obj (L.obj F)) →
    (∀ (i : I), IsAlgebraicSpace B S hS (W i).toFunctor) →
    (∀ (i : I), IsOpenImmersion B S hS (W i).ι) →
    (∀ (i : I), IsPullback ((W i).fromPreimage η) ((W i).preimage η).ι (W i).ι η) →
    IsZariskiLocallyQuasiSeparatedOver B S hS F := by
  intro b L R η _ W hRalg hWalg hWopen hpb
  classical
  refine ⟨I, fun i ↦ (W i).preimage η, ⟨fun i ↦
    ⟨(isAlgebraicSpace_pullback B S hS (W i).ι η (hWalg i) hF hRalg).of_iso
      (hpb i).isoPullback.symm, MorphismProperty.IsStableUnderBaseChange.of_isPullback (hpb i)
        (hWopen i)⟩,
    isLocallySurjective_sigmaDesc_preimage_unit B S hS _ B.contains_terminal b F U hcover.2⟩,
      fun i ↦ ?_⟩
  have : Mono ((W i).fromPreimage η) := (hpb i).mono_fst_of_mono
  exact isQuasiSeparatedOver_of_mono B S hS ((W i).fromPreimage η)
    (isQuasiSeparatedOver_relocalizeRestrict B S hS (⊤_ Scheme.{u}) B.contains_terminal b
      (U i).toFunctor (hqs i))

/-- If `F` is Zariski locally quasi-separated over `Spec ℤ`, it is so over `S` ([Stacks, Tag 03W7],
(2) implies (1)). -/
theorem isZariskiLocallyQuasiSeparatedOver_of_isAbsolutelyZariskiLocallyQuasiSeparated
    (hF : IsAlgebraicSpace B S hS F)
    (h : IsAbsolutelyZariskiLocallyQuasiSeparated B S hS F) :
    IsZariskiLocallyQuasiSeparatedOver B S hS F := by
  classical
  set b : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  set L := OverShriek.relocalizePresheafFunctor b
  set R := OverShriek.relocalizeRestrict b
  obtain ⟨I, U, hcover, hqs⟩ := h
  set η := (OverShriek.relocalizeAdjunction b).unit.app F
  have : Mono η := OverShriek.mono_relocalizeAdjunction_unit_app b F
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  let W (i : I) : Subfunctor (R.obj (L.obj F)) := Subfunctor.whiskerLeft (Over.map b).op (U i)
  have hRalg : IsAlgebraicSpace B S hS (R.obj (L.obj F)) :=
    isAlgebraicSpace_relocalizeRestrict B S (⊤_ Scheme.{u}) hS B.contains_terminal b (L.obj F)
      (isAlgebraicSpace_relocalize B ⟨S, hS⟩ ⟨⊤_ Scheme.{u}, B.contains_terminal⟩ b F hF)
  have hWalg (i : I) : IsAlgebraicSpace B S hS (W i).toFunctor :=
    isAlgebraicSpace_relocalizeRestrict B S (⊤_ Scheme.{u}) hS B.contains_terminal b (U i).toFunctor
      (hcover.1 i).1
  have hWopen (i : I) : IsOpenImmersion B S hS (W i).ι :=
    OverShriek.relative_relocalizeRestrict_map b
      (inverseImage_restrictReindexSnd B S _ hS B.contains_terminal b
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})) (hcover.1 i).2
  have hpb (i : I) : IsPullback ((W i).fromPreimage η) ((W i).preimage η).ι (W i).ι η :=
    Subfunctor.isPullback_fromPreimage (W i) η
  exact isZariskiLocallyQuasiSeparatedOver_of_isAbsolutelyZariskiLocallyQuasiSeparated_aux hS
      hF hcover hqs hRalg hWalg hWopen hpb

/-- For an algebraic space over a scheme `S`, Zariski local quasi-separatedness over `S`, Zariski
local quasi-separatedness, and the existence of a Zariski covering by open subspaces with a
quasi-compact surjective étale morphism from an affine scheme, which may be asked to map into an
affine open of `S`, are equivalent (Stacks 03W7). -/
@[stacks 03W7]
theorem isZariskiLocallyQuasiSeparatedOver_tfae (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) :
    List.TFAE
      [IsZariskiLocallyQuasiSeparatedOver B S hS X,
        IsAbsolutelyZariskiLocallyQuasiSeparated B S hS X,
        HasAffineQuasiCompactEtaleCover B S hS X,
        HasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS X] := by
  tfae_have 1 → 4 :=
    hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_isZariskiLocallyQuasiSeparatedOver
      B S hS hX
  tfae_have 4 → 1 :=
    isZariskiLocallyQuasiSeparatedOver_of_hasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS
  tfae_have 3 → 4 :=
    hasAffineQuasiCompactEtaleCoverIntoAffineBase_of_hasAffineQuasiCompactEtaleCover B S hS hX
  tfae_have 4 → 3 :=
    hasAffineQuasiCompactEtaleCover_of_hasAffineQuasiCompactEtaleCoverIntoAffineBase B S hS
  tfae_have 3 → 2 :=
    isAbsolutelyZariskiLocallyQuasiSeparated_of_hasAffineQuasiCompactEtaleCover B S hS
  tfae_have 2 → 1 :=
    isZariskiLocallyQuasiSeparatedOver_of_isAbsolutelyZariskiLocallyQuasiSeparated
      B S hS hX
  tfae_finish

end AlgebraicGeometry.Space
