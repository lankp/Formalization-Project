/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/LargeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison

/-!
# Perfect and compact objects over modules in a larger universe

Here the modules may lie in a universe larger than that of the ring `R`. The results are transported
along the equivalence of `R`-modules with modules over a lift of `R`.

## Main results

* `DCAG.Perfect.isPerfect_restrictScalars_ringEquiv`: restriction of scalars along an isomorphism of
  rings preserves perfect objects.
* `DCAG.Perfect.moduleCat_hasExactLimitsOfShape_discrete_nat`: countable products of modules are
  exact.
* `DCAG.Perfect.isPerfect_iff_isCompactObject_max`: the perfect objects are the compact ones.

## References

* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Perfect

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along an isomorphism of rings preserves perfect objects. -/
theorem isPerfect_restrictScalars_ringEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Small.{w} R] [Small.{w} S] (e : S ≃+* R)
    (K : DerivedCategory (ModuleCat.{w} R)) (hK : IsPerfect K) :
    IsPerfect ((ModuleCat.restrictScalars.{w} e.toRingHom).mapDerivedCategory.obj K) := by
  let F := ModuleCat.restrictScalars.{w} e.toRingHom
  have : F.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  obtain ⟨P, a, b, _, _, hf, hp, ⟨ei⟩⟩ := hK
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P, a, b, inferInstance, inferInstance,
    fun i ↦ ?_, fun i ↦ ?_,
    ⟨F.mapDerivedCategory.mapIso ei ≪≫ F.mapDerivedCategoryFactors.app P⟩⟩
  · have := hf i
    let f : P.X i →ₛₗ[e.symm.toRingHom] F.obj (P.X i) :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := by intro r x; change r • x = e (e.symm r) • x; rw [e.apply_symm_apply] }
    exact Module.Finite.of_surjective f fun x ↦ ⟨x, rfl⟩
  · have := hp i
    change Module.Projective S (F.obj (P.X i))
    exact ModuleCat.projective_of_module_projective _

/-- Countable products of `R`-modules in a universe larger than that of `R` are exact. -/
theorem moduleCat_hasExactLimitsOfShape_discrete_nat {R : Type u} [CommRing R] :
    HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{max u v} R) :=
  HasExactLimitsOfShape.domain_of_functor (Discrete ℕ)
    (DCAG.TorAmplitude.scalarLift.{u, v} (R := R))

attribute [local instance] moduleCat_hasExactLimitsOfShape_discrete_nat

/-- The perfect objects of the derived category of `R`-modules, in a universe larger than that of
`R`, are the compact objects. -/
theorem isPerfect_iff_isCompactObject_max {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) :
    IsPerfect K ↔ IsCompactObject.{max u v} K := by
  let F := DCAG.TorAmplitude.scalarLift.{u, v} (R := R)
  have he : IsCompactObject.{max u v} K ↔
      IsCompactObject.{max u v} (F.mapDerivedCategory.obj K) :=
    isCompactObject_iff_isCompactObject_obj F.mapDerivedCategory K
  have hp := isPerfect_iff_isCompactObject (F.mapDerivedCategory.obj K)
  refine ⟨fun h ↦ he.mpr (hp.mp (isPerfect_restrictScalars_ringEquiv
    (ULift.ringEquiv : ULift.{v} R ≃+* R) K h)), fun h ↦ ?_⟩
  let G := ModuleCat.restrictScalars.{max u v}
    (ULift.ringEquiv.symm : R ≃+* ULift.{v} R).toRingHom
  have hP : IsPerfect (G.mapDerivedCategory.obj (F.mapDerivedCategory.obj K)) :=
    isPerfect_restrictScalars_ringEquiv (ULift.ringEquiv.symm : R ≃+* ULift.{v} R) _
      (hp.mpr (he.mp h))
  let P := DerivedCategory.Q.objPreimage K
  let ei := DerivedCategory.Q.objObjPreimageIso K
  let e₀ : F ⋙ G ≅ 𝟭 (ModuleCat.{max u v} R) :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv : ULift.{v} R ≃+* R)).unitIso.symm
  let eP := (Functor.mapHomologicalComplexCompIso e₀ (ComplexShape.up ℤ)).app P ≪≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)).app P
  exact isPerfect_of_iso (ei.symm ≪≫ (DerivedCategory.Q.mapIso eP).symm ≪≫
    (G.mapDerivedCategoryFactors.app _).symm ≪≫
    G.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app P).symm ≪≫
    G.mapDerivedCategory.mapIso (F.mapDerivedCategory.mapIso ei)) hP

end DCAG.Perfect
