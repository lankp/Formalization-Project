/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Geometric points over a point

## Main results

* `AlgebraicGeometry.Space.exists_geometricRepresentative`: every point of a presheaf on the big
  fppf site is the image of a geometric point.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

/-- Every point of a presheaf on the big fppf site is the image of a geometric point. -/
theorem exists_geometricRepresentative
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (y : points B S hS G) :
    ∃ p : GeometricPoint B S hS G, p.image = y := by
  classical
  obtain ⟨p₀, hp₀⟩ := Quot.exists_rep y
  let K := AlgebraicClosure p₀.carrier
  have hKsite : B.Contains (Spec (.of K)) := by
    have hk : (Spec (.of p₀.carrier)).size < B.cutoff := p₀.contained
    rw [Scheme.size_Spec] at hk
    change (Spec (.of K)).size < B.cutoff
    rw [Scheme.size_Spec]
    exact max_lt B.aleph0_lt_cutoff ((Algebra.IsAlgebraic.cardinalMk_le_max p₀.carrier K).trans_lt
      (max_lt ((le_max_right _ _).trans_lt hk) B.aleph0_lt_cutoff))
  let a : p₀.carrier →+* K := algebraMap p₀.carrier K
  let g : Spec (.of K) ⟶ Spec (.of p₀.carrier) :=
    Scheme.Spec.map (CommRingCat.ofHom a).op
  let b : Spec (.of K) ⟶ S := g ≫ p₀.toBase
  let e : B.obj hKsite ⟶ B.obj p₀.contained := B.inclusion.preimage
    (show B.inclusion.obj (B.obj hKsite) ⟶ B.inclusion.obj (B.obj p₀.contained) from g)
  let eOver : Over.mk (⟨b⟩ : B.obj hKsite ⟶ B.obj hS) ⟶ p₀.siteObject :=
    Over.homMk e (by
      apply B.inclusion.map_injective
      change B.inclusion.map e ≫ B.inclusion.map p₀.siteObject.hom = b
      rw [Functor.map_preimage]
      simp [FieldValuedPoint.siteObject, b])
  let q : FieldValuedPoint B S hS G :=
    { carrier := K
      contained := hKsite
      toBase := b
      value := G.map eOver.op p₀.value }
  exact ⟨⟨q, inferInstance⟩, (FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS G
    ⟨q, FieldValuedPoint.dominates_refl B S hS G q, ⟨eOver, rfl⟩⟩).trans hp₀⟩

end AlgebraicGeometry.Space

end
