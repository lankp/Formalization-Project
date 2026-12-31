/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceOfRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenImmersionSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.ModulesOnSites.RingedToposHom
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Open subspaces of a representable algebraic space are representable

## Main definitions

* `AlgebraicGeometry.Space.opensOfOpenSubspace`: the open subscheme that corresponds to an open
  subspace of a scheme.

## Main results

* `AlgebraicGeometry.Space.subspaceOfOpens_opensOfOpenSubspace`: every open subspace of a scheme
  comes from an open subscheme.
* `AlgebraicGeometry.Space.isRepresentable_of_isOpenSubspace`: an open subspace of a representable
  algebraic space is representable.
* `AlgebraicGeometry.Space.exists_openImmersion_of_isOpenSubspace`: an open subspace of a scheme is
  the image of an open immersion in the site.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The open subspace that an open subscheme defines is representable. -/
theorem isRepresentable_subspaceOfOpens (V : BigFppfOver B S hS)
    (Q : ((BigFppfOver.toScheme B S hS).obj V).Opens) :
    (subspaceOfOpens B S hS V Q).toFunctor.IsRepresentable := by
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (BigFppfOver.openSubHom B S hS V Q)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion Q.ι)
  have hpre : IsOpenImmersion B S hS
      (yoneda.map (BigFppfOver.openSubHom B S hS V Q)) :=
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hoi
  have hrep := isRepresentable_range_of_isOpenImmersion
    (BigFppfOver.openSubObj B S hS V Q) _ hpre
  rwa [range_yoneda_map_eq_subspaceOfOpens B S hS
    (BigFppfOver.openSubHom B S hS V Q) hoi Q Q.range_ι] at hrep

/-- The open subscheme that corresponds to an open subspace of a scheme `V`, the image of its
points. -/
def opensOfOpenSubspace (V : BigFppfOver B S hS) (A : Subfunctor (yoneda.obj V))
    (hA : IsOpenSubspace B S hS A) : ((BigFppfOver.toScheme B S hS).obj V).Opens where
  carrier := pointsToScheme B S hS V '' Set.range (pointsMap B S hS A.toFunctor A.ι)
  is_open' := by
    rw [← isOpen_pointTopology_yoneda_iff_isOpen_image]
    exact isOpen_range_pointsMap_of_isOpenImmersion B S hS A.ι hA.2

/-- Every open subspace of a scheme is the one that its open subscheme defines. -/
theorem subspaceOfOpens_opensOfOpenSubspace (V : BigFppfOver B S hS)
    (A : Subfunctor (yoneda.obj V)) (hA : IsOpenSubspace B S hS A) :
    subspaceOfOpens B S hS V (opensOfOpenSubspace B S hS V A hA) = A := by
  refine eq_of_image_pointsToScheme_eq B S hS
    (isOpenSubspace_subspaceOfOpens B S hS V _) hA ?_
  exact (congrArg (pointsToScheme B S hS V '' ·) (range_pointsMap_subspaceOfOpens ..)).trans
    (Set.image_preimage_eq _ (surjective_pointsToScheme B S hS V))

/-- An open subspace of a scheme is representable. -/
theorem isRepresentable_of_isOpenSubspace_yoneda (V : BigFppfOver B S hS)
    (A : Subfunctor (yoneda.obj V)) (hA : IsOpenSubspace B S hS A) :
    A.toFunctor.IsRepresentable := by
  have hrep := isRepresentable_subspaceOfOpens B S hS V (opensOfOpenSubspace B S hS V A hA)
  rwa [subspaceOfOpens_opensOfOpenSubspace B S hS V A hA] at hrep

/-- An open subspace of a representable algebraic space is representable. -/
theorem isRepresentable_of_isOpenSubspace {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : F.IsRepresentable) (A : Subfunctor F) (hA : IsOpenSubspace B S hS A) :
    A.toFunctor.IsRepresentable := by
  have _ := hF
  have hFs : IsAlgebraicSpace B S hS F :=
    (isAlgebraicSpace_yoneda B S hS F.reprX).of_iso F.reprW
  have hr : IsOpenImmersion B S hS F.reprW.hom := isOpenImmersion_of_isIso B S hS _
  have hA' : IsOpenSubspace B S hS (A.preimage F.reprW.hom) :=
    isOpenSubspace_preimage B S hS _ _ hFs (isAlgebraicSpace_yoneda B S hS F.reprX) hA
  have hA'rep : (A.preimage F.reprW.hom).toFunctor.IsRepresentable :=
    isRepresentable_of_isOpenSubspace_yoneda B S hS F.reprX _ hA'
  have hkey := isRepresentable_openSubspaceOfPoints_range_comp_of_isOpenImmersion
    B S hS hr hA' hA'rep
  have hsets : Set.range (pointsMap B S hS (A.preimage F.reprW.hom).toFunctor
        ((A.preimage F.reprW.hom).ι ≫ F.reprW.hom)) =
      Set.range (pointsMap B S hS A.toFunctor A.ι) := by
    rw [pointsMap_comp, Set.range_comp, pointsRange_preimage,
      Set.image_preimage_eq _ (bijective_pointsMap_of_isIso B S hS F.reprW.hom).2]
  have hfix : openSubspaceOfPoints B S hS F
      (Set.range (pointsMap B S hS A.toFunctor A.ι)) = A := by
    have hopen : IsOpen (Set.range (pointsMap B S hS A.toFunctor A.ι)) :=
      isOpen_range_pointsMap_of_isOpenImmersion B S hS A.ι hA.2
    have hcut := isOpenSubspace_openSubspaceOfPoints B S hS hFs _ hopen
    have hrange := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := F)
      (Set.range (pointsMap B S hS A.toFunctor A.ι))
    exact le_antisymm (le_of_range_pointsMap_ι_subset B S hS hA hrange.le)
      (le_of_range_pointsMap_ι_subset B S hS hcut hrange.ge)
  rw [hsets, hfix] at hkey
  exact hkey

/-- For an isomorphism of a scheme `U` with `F`, every open subspace of `F` is the image of an open
immersion `V ⟶ U` in the site. -/
theorem exists_openImmersion_of_isOpenImmersion_ι
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (A : Subfunctor F)
    (hA : IsOpenImmersion B S hS A.ι) {U : BigFppfOver B S hS} (r : yoneda.obj U ≅ F) :
    ∃ (V : BigFppfOver B S hS) (j : V ⟶ U) (e : yoneda.obj V ≅ A.toFunctor),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
      e.hom ≫ A.ι = yoneda.map j ≫ r.hom := by
  have h := hA.rep.isPullback r.hom
  have _ : IsIso (hA.rep.fst r.hom) := h.isIso_fst_of_isIso
  exact ⟨hA.rep.pullback r.hom, hA.rep.snd r.hom, asIso (hA.rep.fst r.hom),
    hA.property_snd r.hom, h.w⟩

/-- Every open subspace of a scheme `U` is the image of an open immersion `V ⟶ U` in the site. -/
theorem exists_openImmersion_of_isOpenSubspace (U : BigFppfOver B S hS)
    (A : Subfunctor (yoneda.obj U)) (hA : IsOpenSubspace B S hS A) :
    ∃ (V : BigFppfOver B S hS) (j : V ⟶ U) (e : yoneda.obj V ≅ A.toFunctor),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
      e.hom ≫ A.ι = yoneda.map j := by
  obtain ⟨V, j, e, hj, he⟩ :=
    exists_openImmersion_of_isOpenImmersion_ι B S hS A hA.2 (Iso.refl (yoneda.obj U))
  exact ⟨V, j, e, hj, he.trans (Category.comp_id _)⟩

end AlgebraicGeometry.Space
