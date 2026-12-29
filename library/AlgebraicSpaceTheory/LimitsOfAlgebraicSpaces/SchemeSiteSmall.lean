/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SchemeSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Scheme
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendOpens
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.OpenSubspaceCoveringLimitSiteSmall
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SchematicLocusPreimage

/-!
# Representability on the schematic locus, under the site-containment hypothesis

For a cofiltered inverse system of quasi-compact algebraic spaces over `S` with affine transition
morphisms, if every point of the limit lies in the inverse image of the schematic locus of some
stage, then some stage is representable by a scheme. This is proved here under a smallness
hypothesis on the system and under `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.

## Main results

In namespace `AlgebraicGeometry.Space`:

* `exists_isRepresentable_obj_of_forall_mem_schematicLocus_of_siteContainsBaseChangeLimits`: the
  representability criterion under `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An algebraic space whose schematic locus is everything is representable. -/
private theorem isRepresentable_of_schematicLocus_eq_top
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hi : schematicLocus B S hS F = ⊤) : F.IsRepresentable := by
  have _ : (schematicLocus B S hS F).toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  have _ : IsIso (schematicLocus B S hS F).ι := (Subfunctor.eq_top_iff_isIso _).mp hi
  exact isRepresentable_of_natIso (schematicLocus B S hS F).toFunctor
    (asIso (schematicLocus B S hS F).ι)

/-! ### Under the chapter's standing convention -/

/-- **A stage of a limit is a scheme as soon as the stages' schematic loci see every point of the
limit, under the chapter's standing convention.** For a cofiltered inverse system of quasi-compact
algebraic spaces over `S` with affine transition morphisms whose limit is an algebraic space, if
every point of `limit D` lies in the inverse image of the schematic locus of some stage, then some
stage is representable by a scheme.

This is `exists_isRepresentable_obj_of_forall_mem_schematicLocus_of_isSiteSmall` with its smallness
hypothesis replaced by the convention of Section 70.2 (tag 07SD),
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`; nothing is asked of the index. -/
theorem exists_isRepresentable_obj_of_forall_mem_schematicLocus_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hlim : IsAlgebraicSpace B S hS (limit D))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hCompact : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (hpoint : ∀ x : points B S hS (limit D), ∃ i,
      pointsMap B S hS (limit D) (limit.π D i) x ∈
        Set.range (pointsMap B S hS (schematicLocus B S hS (D.obj i)).toFunctor
          (schematicLocus B S hS (D.obj i)).ι)) :
    ∃ i, (D.obj i).IsRepresentable := by
  obtain ⟨i, hi⟩ := exists_eq_top_of_covering_limit_of_siteContainsBaseChangeLimits B S hS D
    hconv hlim hD hAffine hCompact
    (fun i => schematicLocus B S hS (D.obj i))
    (fun i =>
      (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS (hD i)).1)
    (fun {i j} f => preimage_schematicLocus_le B S hS (D.map f) (hD j) (hD i) (hAffine f))
    hpoint
  exact ⟨i, isRepresentable_of_schematicLocus_eq_top B S hS (hD i) hi⟩

end AlgebraicGeometry.Space

end
