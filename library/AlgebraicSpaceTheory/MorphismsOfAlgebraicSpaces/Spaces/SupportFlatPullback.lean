/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackFlatReflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Morphisms.FaithfullyFlatLocalHom
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The support of a flat pullback

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`: the support of the pullback
  of a quasi-coherent module along a flat morphism is the inverse image of the support.

## References

* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

/-- A faithfully flat base change of a nonzero module is nonzero. -/
theorem nontrivial_extendScalars_of_faithfullyFlat {R T : Type v} [CommRing R] [CommRing T]
    {φ : R →+* T} (hφ : φ.FaithfullyFlat) (M : ModuleCat.{v} R) [Nontrivial M] :
    Nontrivial ((ModuleCat.extendScalars φ).obj M) := by
  let : Algebra R T := φ.toAlgebra
  have : Module.FaithfullyFlat R T := hφ
  exact (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right R T).mpr ‹Nontrivial M›

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X' X : AlgebraicSpaces B S hS}

/-- The support of the pullback of a quasi-coherent module along a flat morphism is the inverse
image of the support. -/
theorem supportOfSheaf_modulePullback_eq_of_isFlat (g : X' ⟶ X) (hg : IsFlat B S hS g.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hqc : F.IsQuasicoherentOnSite) :
    supportOfSheaf B S hS X'.1
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g).obj F)) =
      pointsMap B S hS X'.1 g.hom ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) := by
  have := hqc
  refine Set.Subset.antisymm
    (supportOfSheaf_modulePullback_subset_preimage B S hS g F) fun pt hpt ↦ ?_
  rw [mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X' _ pt]
  obtain ⟨ybar, hyb⟩ := exists_geometricRepresentative B S hS X'.1 pt
  have : Nontrivial (geometricModuleStalk B S hS X (geometricPointMap g.hom ybar) F) :=
    (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS X F
      (geometricPointMap g.hom ybar) (pointsMap B S hS X'.1 g.hom pt)
      ((geometricPointMap_image g.hom ybar).trans (congrArg _ hyb))).1 hpt
  refine ⟨ybar, hyb, ?_⟩
  exact (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      (geometricModuleStalkPullbackIso B S hS g ybar F).hom)).nontrivial_congr.2
    (nontrivial_extendScalars_of_faithfullyFlat
      (faithfullyFlat_etaleLocalRingMap B S hS X'.2 X.2 g.hom hg ybar) _)

end AlgebraicGeometry.Space

end
