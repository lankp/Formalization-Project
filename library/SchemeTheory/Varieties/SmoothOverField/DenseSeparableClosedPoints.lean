/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/SmoothOverField/DenseSeparableClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.Varieties.SmoothOverField.SeparableClosedPoints

/-!
# Density of the finite separable closed points of a smooth scheme

In a scheme smooth over a field, the closed points whose residue fields are finite separable
extensions of the field are dense.

## Main results

* `AlgebraicGeometry.dense_closedPoints_with_finite_separable_residueField_of_smooth`: the
  statement above.

## References

* [Stacks Project, Tag 056U](https://stacks.math.columbia.edu/tag/056U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be an étale morphism of schemes over a field `k`. If the residue field of `Y` at
`f x` is separable over `k`, then so is that of `X` at `x`. -/
private lemma isSeparable_residueField_of_etale {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Spec (.of k)) (x : X)
    (h : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
      Algebra.IsSeparable k (Y.residueField (f x))) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
    Algebra.IsSeparable k (X.residueField x) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have := isScalarTower_residueField_comp f g x
  exact Algebra.IsSeparable.trans k (Y.residueField (f x)) _

/-- A point of a scheme smooth over `S`, with `S` affine, has an open neighbourhood with an étale
`S`-morphism to an affine space over `S`. -/
private lemma exists_open_etale_affineSpace {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [Smooth f]
    (x : X) : ∃ (d : ℕ) (U : X.Opens) (_ : x ∈ U)
      (π : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) S),
      Etale π ∧ π ≫ (AffineSpace (ULift.{u} (Fin d)) S ↘ S) = U.ι ≫ f := by
  obtain ⟨d, U, -, hxU, hUS, π, _, hcomp⟩ := exists_affine_open_etale_affineSpace f x ⊤
    (isAffineOpen_top _) (by simp) (InfinitesimalLifting.smoothAt_of_smooth f x)
  have : IsIso (AffineSpace.map (ULift.{u} (Fin d)) (⊤ : S.Opens).ι) :=
    have : IsIso (⊤ : S.Opens).ι := inferInstanceAs (IsIso S.topIso.hom)
    (AffineSpace.isPullback_map _).isIso_fst_of_isIso
  refine ⟨d, U, hxU, π ≫ AffineSpace.map _ (⊤ : S.Opens).ι, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hcomp, Scheme.Hom.resLE_comp_ι]

/-- Let `X` be a scheme smooth over a field `k`. The closed points of `X` whose residue fields are
finite separable extensions of `k` are dense in `X`. -/
@[stacks 056U]
theorem dense_closedPoints_with_finite_separable_residueField_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] :
    Dense {x : X | x ∈ closedPoints X ∧
      letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Module.Finite k (X.residueField x) ∧
        Algebra.IsSeparable k (X.residueField x)} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨x, hx⟩
  obtain ⟨d, U, hxU, π, _, hπ⟩ := exists_open_etale_affineSpace f x
  obtain ⟨_, ⟨y, hyO, rfl⟩, -, -, hsep⟩ := exists_closedPoint_finite_separable_residueField
    (π '' (U.ι ⁻¹' O)) (π.isOpenMap _ (hO.preimage U.ι.continuous)) ⟨_, ⟨x, hxU⟩, hx, rfl⟩
  have hsep := isSeparable_residueField_of_etale π _ y hsep
  rw [hπ] at hsep
  have hsep := isSeparable_residueField_apply U.ι f y hsep
  obtain ⟨hclosed, hfin⟩ := mem_closedPoints_and_finite_residueField_of_isSeparable f _ hsep
  exact ⟨U.ι y, hyO, hclosed, hfin, hsep⟩

end AlgebraicGeometry
