/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoverAffineAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleImageSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints

/-!
# Zariski coverings by subspaces with affine étale atlases

## Main results

* `AlgebraicGeometry.Space.exists_zariski_cover_affine_etale_atlas`: an algebraic space over `S` has
  a Zariski covering by open subspaces, each with a surjective étale atlas from an affine scheme and
  mapping to an affine open of `S`.

## References

* [Stacks Project, Tag 03FY](https://stacks.math.columbia.edu/tag/03FY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- Morphisms of the big fppf site over `S` commute with the structure morphisms. -/
private theorem toScheme_map_comp_structure {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {P Q : BigFppfOver B S hS} (m : P ⟶ Q) :
    (BigFppfOver.toScheme B S hS).map m ≫ B.inclusion.map Q.hom = B.inclusion.map P.hom :=
  (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w m))

/-- If a scheme `U` over `S` maps to an open `V` of `S` and has a morphism to `X` with surjective
base changes along schemes, then every scheme over `S` with a morphism to `X` maps to `V`. -/
private theorem structure_mem_of_presheafSurjective {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    {f : yoneda.obj U ⟶ X} (hf : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) {V : S.Opens}
    (hV : ∀ y : (BigFppfOver.toScheme B S hS).obj U, (B.inclusion.map U.hom) y ∈ V)
    {T : BigFppfOver B S hS} (g : yoneda.obj T ⟶ X) (t : (BigFppfOver.toScheme B S hS).obj T) :
    (B.inclusion.map T.hom) t ∈ V := by
  obtain ⟨w, rfl⟩ := (hf.property_snd g).surj t
  rw [← Scheme.Hom.comp_apply, toScheme_map_comp_structure,
    ← toScheme_map_comp_structure (yoneda.preimage (hf.rep.fst g)), Scheme.Hom.comp_apply]
  exact hV _

/-- An algebraic space over `S` has a Zariski covering by open subspaces, each of which has a
surjective étale atlas from an affine scheme and maps to an affine open of `S`. -/
@[stacks 03FY]
theorem exists_zariski_cover_affine_etale_atlas
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    ∃ (I : Type u) (X : I → Subfunctor F),
      IsZariskiCover B S hS I X ∧
      ∀ i, ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ (X i).toFunctor) (V : S.Opens),
        IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
        (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f ∧
        (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f ∧
        IsAffineOpen V ∧
        ∀ (T : BigFppfOver B S hS) (_ : (X i).toFunctor.obj (Opposite.op T))
          (t : (BigFppfOver.toScheme B S hS).obj T), (B.inclusion.map T.hom) t ∈ V := by
  obtain ⟨U, f, I, W, j, e, hsurj, -, haff, hj, -, hetale, hbase⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS F hF
  have hopen (i : I) : IsOpen (Set.range (pointsMap B S hS _ (yoneda.map (j i) ≫ f))) :=
    (isOpenMap_pointsMap_of_presheafEtale B S hS _ (hetale i)).isOpen_range
  let X (i : I) : Subfunctor F := openSubspaceOfPoints B S hS F
    (Set.range (pointsMap B S hS _ (yoneda.map (j i) ≫ f)))
  have hX (i : I) : IsOpenSubspace B S hS (X i) :=
    isOpenSubspace_openSubspaceOfPoints B S hS hF _ (hopen i)
  have hXrange (i : I) : Set.range (pointsMap B S hS (X i).toFunctor (X i).ι) =
      Set.range (pointsMap B S hS _ (yoneda.map (j i) ≫ f)) :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS _
  refine ⟨I, X, (isZariskiCover_iff_iUnion_points B S hS F hF I X hX).2
    (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), fun i ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp hsurj x
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)).exists_eq
      (e.inv (pointsToScheme B S hS U p))
    obtain ⟨q, rfl⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS (j i) p
      ⟨y, (congrArg (fun k : _ ⟶ (BigFppfOver.toScheme B S hS).obj U ↦ k y) (hj i)).symm.trans
        ((Scheme.Hom.comp_apply _ e.hom y).trans ((congrArg e.hom hy).trans (by simp)))⟩
    exact Set.mem_iUnion.mpr ⟨i, (hXrange i).ge ⟨q, pointsMap_comp_apply B S hS _ f q⟩⟩
  · obtain ⟨V, hV, hWV⟩ := hbase i
    have hfac := factorThroughEtaleImage_comp B S hS hF (W i) _ (X i) (hX i) (hXrange i)
    have hs := surjective_factor_through_etaleImage B S hS (W i) _ (X i) (hX i) (hXrange i) _ hfac
    exact ⟨W i, _, V, haff i, hs, etale_factor_through_etaleImage B S hS (W i) _ (hetale i)
      (X i) (hX i) _ hfac, hV, fun T x ↦ structure_mem_of_presheafSurjective hs
        (fun y ↦ toScheme_map_comp_structure (j i) ▸ hWV y) (yonedaEquiv.symm x)⟩

end AlgebraicGeometry.Space

end
