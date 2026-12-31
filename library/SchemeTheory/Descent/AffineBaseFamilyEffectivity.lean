/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseFamilyEffectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.Descent.AffineStandardFpqcDescent
public import SchemeTheory.Descent.DescendingTypesOfMorphisms
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.MorphismsOfSchemes.SigmaMap

/-!
# Effectivity of descent for affine morphisms over an affine base

A descent datum for an fpqc covering of an affine scheme is effective if the structure morphisms of
its components are affine.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_of_isAffineHom_of_affineBase`: the statement
  above.

## References

* [Stacks Project, Tag 023X](https://stacks.math.columbia.edu/tag/023X)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.DescentData

open CategoryTheory CategoryTheory.Limits

/-- A finite disjoint union of affine morphisms is affine. -/
private lemma isAffineHom_sigmaMap {J : Type u} [Finite J] {Y Z : J → Scheme.{u}}
    (g : ∀ j, Y j ⟶ Z j) (hg : ∀ j, IsAffineHom (g j)) : IsAffineHom (Limits.Sigma.map g) :=
  have := DCAG.Morphisms.isAffineHom_isZariskiLocalAtTarget
  IsZariskiLocalAtTarget.sigmaMap (P := @IsAffineHom) g hg

/-- A descent datum with affine structure morphisms for a finite flat covering of an affine
scheme by affine schemes is effective. -/
theorem isFamilyEffective_of_isAffineHom_of_finiteAffineFlat {I : Type u} [Finite I]
    {S : Scheme.{u}} [IsAffine S] {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hX : ∀ i, IsAffine (X i)) (hflat : ∀ i, Flat (f i))
    (hcov : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hD : ∀ i, IsAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  have := hflat
  isFamilyEffective_of_finiteAffine (P := @IsAffineHom) (Q := @Flat) (𝒱 := ⟨I, X, f⟩)
    (fun g hg ↦ isAffineHom_sigmaMap g hg)
    (fun _ hsurj hflat E hE ↦
      E.isEffective_of_isAffineHom_of_surjective_of_flat hsurj hflat hE) hX
    (Surjective.sigmaDesc_of_union_range_eq_univ (Set.iUnion_eq_univ_iff.mpr
      ((Scheme.ofArrows_mem_precoverage_iff _).1 hcov.2).1)) inferInstance D hD

/-- A descent datum with affine structure morphisms for an fpqc covering of an affine scheme is
effective. -/
theorem isFamilyEffective_of_isAffineHom_of_affineBase {I : Type u} {S : Scheme.{u}} [IsAffine S]
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hcov : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hD : ∀ i, IsAffineHom (D.obj i).hom) :
    D.IsFamilyEffective :=
  isFamilyEffective_affineBase_fpqc_of_affineSingleton (P := @IsAffineHom)
    (fun g hg ↦ isAffineHom_sigmaMap g hg)
    (fun _ hsurj hflat E hE ↦
      E.isEffective_of_isAffineHom_of_surjective_of_flat hsurj hflat hE) ⟨I, X, f⟩ hcov D hD

end AlgebraicGeometry.DescentData

end

end
