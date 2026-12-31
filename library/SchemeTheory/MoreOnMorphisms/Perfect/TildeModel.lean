/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to one statement; names of
modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree

/-!
# Strictly perfect complexes representing perfect modules on affine schemes

## Main results

* `AlgebraicGeometry.exists_isStrictlyPerfect_tilde_model`: the sheaf associated to a perfect
  module, placed in degree zero, is represented by a strictly perfect complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `M` be a perfect module over a ring `R`. The sheaf on `Spec R` associated to `M`, placed in
degree zero, is represented by a strictly perfect complex of modules. -/
theorem exists_isStrictlyPerfect_tilde_model {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (hM : DCAG.Perfect.IsPerfectModule (R := R) M) :
    ∃ P : CochainComplex (OXMod.{u, u} (Spec R).toRingedSpace) ℤ,
      IsStrictlyPerfect P ∧ Nonempty (DerivedCategory.Q.obj P ≅
        (DerivedCategory.singleFunctor (OXMod.{u, u} (Spec R).toRingedSpace) 0).obj
          ((tilde.functor R).obj M)) := by
  obtain ⟨P, a, b, _, _, hfinite, hprojective, ⟨e⟩⟩ := hM
  let F : ModuleCat.{u} R ⥤ OXMod.{u, u} (Spec R).toRingedSpace := tilde.functor R
  have : F.Additive := inferInstanceAs (tilde.functor R).Additive
  have : PreservesFiniteLimits F := tilde.preservesFiniteLimits R
  have : PreservesFiniteColimits F := DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor R
  have hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite := (Set.finite_Icc a b).subset fun i hi ↦
    ⟨le_of_not_gt fun h ↦ hi (P.isZero_of_isStrictlyGE a i h),
      le_of_not_gt fun h ↦ hi (P.isZero_of_isStrictlyLE b i h)⟩
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    DCAG.AffineTilde.isStrictlyPerfect_tildeComplex_of_projective P hP
      fun i ↦ ⟨hfinite i, hprojective i⟩,
    ⟨(F.mapDerivedCategoryFactors.app P).symm ≪≫ F.mapDerivedCategory.mapIso e.symm ≪≫
      (F.mapDerivedCategorySingleFunctor 0).app M⟩⟩

end AlgebraicGeometry
