/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SchemeSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, documentation and imports revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendOpens
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.OpenSubspaceCoveringLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SchematicLocusPreimage

/-!
# Descending the property of being a scheme, under the site convention

Let `X` be the limit of a cofiltered system of quasi-compact algebraic spaces over `S` with affine
transition morphisms that is small for the site and satisfies
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. If every point of `X` lies in the inverse
image of the schematic locus of some stage, then some stage is a scheme.

## Main results

* `Space.exists_isRepresentable_obj_of_forall_mem_schematicLocus_of_siteContainsBaseChangeLimits`:
  let `D` be a cofiltered inverse system of quasi-compact algebraic spaces over `S` with affine
  transition morphisms, which satisfies the site convention and whose limit is an algebraic space.
  If every point of `limit D` lies in the inverse image of the schematic locus of some stage, then
  some stage is a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An algebraic space which equals its schematic locus is a scheme. -/
private theorem isRepresentable_of_schematicLocus_eq_top
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hi : schematicLocus B S hS F = ⊤) : F.IsRepresentable := by
  have _ : (schematicLocus B S hS F).toFunctor.IsRepresentable :=
    (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hF).2
  have _ : IsIso (schematicLocus B S hS F).ι := (Subfunctor.eq_top_iff_isIso _).mp hi
  exact isRepresentable_of_natIso (schematicLocus B S hS F).toFunctor
    (asIso (schematicLocus B S hS F).ι)

/-- Let `D` be a cofiltered inverse system of quasi-compact algebraic spaces over `S` with affine
transition morphisms, which satisfies the site convention and whose limit is an algebraic space. If
every point of `limit D` lies in the inverse image of the schematic locus of some stage, then some
stage is a scheme. -/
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
    (fun i ↦ schematicLocus B S hS (D.obj i))
    (fun i ↦
      (isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS (hD i)).1)
    (fun {i j} f ↦ preimage_schematicLocus_le B S hS (D.map f) (hD j) (hD i) (hAffine f))
    hpoint
  exact ⟨i, isRepresentable_of_schematicLocus_eq_top B S hS (hD i) hi⟩

end AlgebraicGeometry.Space

end
