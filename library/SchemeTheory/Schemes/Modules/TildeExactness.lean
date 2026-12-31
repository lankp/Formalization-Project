/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TildeExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Schemes.Affine.Functoriality

/-!
# Exactness of the associated sheaf on an affine scheme

For a commutative ring `R`, the functor `M ↦ M̃` from `R`-modules to sheaves of modules on `Spec R`
is exact.  It is a left adjoint; here it is shown to preserve finite limits.

## Main results

* `AlgebraicGeometry.tilde.preservesFiniteLimits`

## Implementation notes

The criterion for exactness on stalks is stated for `SheafOfModules (Spec R).ringCatSheaf`, of which
`(Spec R).Modules` is a non-reducible copy; `sheafOfModulesFunctor` is the functor with values in
the former.

## References

* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.tilde

/-- The associated-sheaf functor, read in the category of sheaves of modules over the structure
sheaf of `Spec R` rather than in the definitionally equal `(Spec R).Modules`. -/
private noncomputable abbrev sheafOfModulesFunctor (R : CommRingCat.{u}) :
    ModuleCat.{u} R ⥤ SheafOfModules.{u} (Spec R).ringCatSheaf := tilde.functor R

private instance sheafOfModulesFunctorAdditive (R : CommRingCat.{u}) :
    (sheafOfModulesFunctor R).Additive where
  map_add := by
    intro X Y f g
    change tilde.map (f + g) = tilde.map f + tilde.map g
    exact tilde.map_add f g

/-- The map that `M ↦ M̃` induces on the stalks at `y` is the localization at `y`. -/
private theorem stalkFunctor_map_sheafOfModulesFunctor {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (y : PrimeSpectrum.Top R) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
        (Scheme.Modules.Hom.mapPresheaf (tilde.map f)) : _ → _) =
      IsLocalizedModule.map y.asIdeal.primeCompl (tilde.toStalk M y).hom (tilde.toStalk N y).hom
        f.hom :=
  funext (tilde.toStalk_map f y)

/-- The functor `M ↦ M̃` preserves exact sequences. -/
private theorem exact_map_sheafOfModulesFunctor {R : CommRingCat.{u}}
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact) :
    (S.map (sheafOfModulesFunctor R)).Exact := by
  refine (SheafOfModules.exact_iff_stalkShortComplex_exact (Spec R).ringCatSheaf _).2
    fun (y : PrimeSpectrum.Top R) ↦ (ShortComplex.ab_exact_iff_function_exact _).2 ?_
  have : y.asIdeal.IsPrime := y.isPrime
  have h := IsLocalizedModule.map_exact y.asIdeal.primeCompl (tilde.toStalk S.X₁ y).hom
    (tilde.toStalk S.X₂ y).hom (tilde.toStalk S.X₃ y).hom S.f.hom S.g.hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)
  rw [← stalkFunctor_map_sheafOfModulesFunctor, ← stalkFunctor_map_sheafOfModulesFunctor] at h
  exact h

/-- The functor `M ↦ M̃` from `R`-modules to sheaves of modules on `Spec R` preserves finite
limits. -/
instance preservesFiniteLimits (R : CommRingCat.{u}) :
    PreservesFiniteLimits (tilde.functor R) := by
  have h := ((Functor.exact_tfae (sheafOfModulesFunctor R)).out 2 4).mp
    fun _ ↦ exact_map_sheafOfModulesFunctor
  exact h.1

end AlgebraicGeometry.tilde
