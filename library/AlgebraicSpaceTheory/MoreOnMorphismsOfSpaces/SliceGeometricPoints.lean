/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Geometric points of the slices of the small étale site

## Main results

* `isConservativeFamilyOfPoints_etaleSitePointOver`: the geometric points over an étale chart `V`
  form a conservative family of points of the slice of the small étale site over `V`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- Let `V` be an étale chart of an algebraic space `F`.  The geometric points of `F` with a lift to
`V` form a conservative family of points of the slice over `V` of the small étale site. -/
theorem isConservativeFamilyOfPoints_etaleSitePointOver (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtale B S hS F) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj
        (fun ψ : Σ x : GeometricPoint B S hS F, (etaleSitePoint B S hS F x hF).fiber.obj V ↦
          (etaleSitePoint B S hS F ψ.1 hF).over ψ.2)) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro Y T hT
  obtain ⟨Y, g, rfl⟩ := Over.mk_surjective Y
  obtain ⟨T, rfl⟩ := (Sieve.overEquiv (Over.mk g)).symm.surjective T
  rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
  refine smallEtale_sieve_of_pointwise_covering B S hS F Y T fun z ↦ ?_
  obtain ⟨x, p, z', hz⟩ := exists_geo_lift_at_chart_point B S hS F Y z
  have hmem := ObjectProperty.ofObj_apply
    (fun ψ : Σ y : GeometricPoint B S hS F, (etaleSitePoint B S hS F y hF).fiber.obj V ↦
      (etaleSitePoint B S hS F ψ.1 hF).over ψ.2)
    ⟨x, (etaleSitePoint B S hS F x hF).fiber.map g p⟩
  obtain ⟨W, h, hh, w, hw⟩ := hT ⟨_, hmem⟩
    ⟨p, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr rfl⟩
  refine ⟨W.left, h.left, (Sieve.overEquiv_symm_iff T h).1 hh,
    (BigFppfOver.toScheme B S hS).map w.val.val z', ?_⟩
  have hm : w.val.val ≫ (SmallEtale.toOver B S hS F).map h.left = p.val :=
    congrArg Subtype.val (congrArg Subtype.val hw)
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hm]
  exact hz

end AlgebraicGeometry.Space
