/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverFromAffineChartsAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocusRelativeSizeBound

/-!
# Sheaves that are affine over the affine opens of an atlas

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_isAffineHom_of_atlas`: a sheaf over an
  algebraic space whose base changes to the affine opens of an atlas are affine schemes of bounded
  size is an algebraic space, affine over the base.

## References

* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `F` be a sheaf over an algebraic space `Y` whose base changes to the affine opens of an
atlas `U` are affine schemes of size at most `μ`, for a cardinal `μ` below the cutoff.  The base
change of `F` to `U` is representable and affine over `U`. -/
private theorem presheaf_isAffineHom_pullback_snd
    {Y F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) (π : F ⟶ Y)
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ Y} {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (h : ∀ (V : BigFppfOver B S hS) (u : V ⟶ U),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ (W : BigFppfOver B S hS) (p : yoneda.obj W ⟶ F) (q : W ⟶ V),
        IsPullback p (yoneda.map q) π (yoneda.map u ≫ a) ∧
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
          ((BigFppfOver.toScheme B S hS).obj W).size ≤ μ) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd π a) := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsAffineHom.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  choose V u hu hurange hV using fun O ↦ BigFppfOver.exists_affineOpen_restrict B S hS U O
  choose W p q hpb hW hWsize using fun O ↦ h (V O) (u O) (hu O) (hV O)
  have hpbU := IsPullback.of_hasPullback π a
  obtain ⟨Y₀, e, P, hP, hQP⟩ := exists_representing_over_of_openCover_of_size_le B S hS
    isZariskiLocalAtTarget_isAffineHom
    (BigFppfOver.isSheaf_pullback_yoneda_obj π a hF hY.isSheaf) (pullback.snd π a) hu
    (fun y ↦ by
      obtain ⟨O, hO⟩ := TopologicalSpace.Opens.mem_iSup.1
        ((iSup_affineOpens_eq_top ((BigFppfOver.toScheme B S hS).obj U)).ge (Set.mem_univ y))
      exact ⟨O, by rwa [hurange O]⟩)
    (fun O ↦ IsPullback.of_right' (hpb O) hpbU)
    (fun O ↦ by
      have := hV O
      have := hW O
      infer_instance)
    hμ hWsize
  rw [show pullback.snd π a = e.hom ≫ yoneda.map P by rw [← hP, Iso.hom_inv_id_assoc]]
  exact MorphismProperty.RespectsIso.precomp _ e.hom _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ P).2 hQP)

/-- Let `F` be a sheaf over an algebraic space `Y` whose base changes to the affine opens of a
surjective étale atlas are affine schemes of size at most `μ`, for a cardinal `μ` below the cutoff.
Then `F` is an algebraic space, representable and affine over `Y`. -/
theorem isAlgebraicSpace_and_presheaf_isAffineHom_of_atlas
    {Y F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) (π : F ⟶ Y)
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (h : ∀ (V : BigFppfOver B S hS) (u : V ⟶ U),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ (W : BigFppfOver B S hS) (p : yoneda.obj W ⟶ F) (q : W ⟶ V),
        IsPullback p (yoneda.map q) π (yoneda.map u ≫ a) ∧
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
          ((BigFppfOver.toScheme B S hS).obj W).size ≤ μ) :
    IsAlgebraicSpace B S hS F ∧
      (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf π := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsAffineHom.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent
    (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS) hF hY hs he
      (presheaf_isAffineHom_pullback_snd B S hS hY hF π hμ h)

end AlgebraicGeometry.Space

end
