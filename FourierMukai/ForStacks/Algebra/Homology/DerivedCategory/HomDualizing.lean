/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Linear.HomDualizing
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import StacksFrontier.Algebra.Homology.DerivedCategory.HomToSingleInjective
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# The dualizing object of the derived category of a self-injective ring

Let `R` be a commutative ring which is injective as a module over itself, for example a field.  A
morphism `A ⟶ R[0]` in the derived category of `R` is a linear form on $H^0(A)$, and a morphism
`R[0] ⟶ A` is an element of $H^0(A)$.  Hence `R[0]` is dualizing for every object of $D(R)$.

## Main results

* `CategoryTheory.isHomDualizing_singleFunctor`
-/

public section

namespace CategoryTheory

universe w u

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- For a commutative ring `R` which is injective as a module over itself, for example a field, the
object `R` of $D(R)$ is dualizing for every object. -/
theorem isHomDualizing_singleFunctor [Injective (ModuleCat.of R R)]
    (A : DerivedCategory (ModuleCat.{u} R)) :
    IsHomDualizing ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
      A := by
  let O := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let o : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj O :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of R R)).hom
      (1 : R)
  have : Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} R)
  have key (X : DerivedCategory (ModuleCat.{u} R)) : Function.Bijective
      fun s : O ⟶ X ↦ ((DerivedCategory.homologyFunctor _ 0).map s).hom o := by
    have h := DerivedCategory.bijective_homologyFromSingle_of_projective (ModuleCat.of R R) X 0
    refine ⟨fun s t hst ↦ h.1 (ModuleCat.hom_ext (LinearMap.ext_ring hst)), fun x ↦ ?_⟩
    obtain ⟨s, hs⟩ := h.2 (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
    exact ⟨s, (congrArg (fun f ↦ f.hom (1 : R)) hs).trans (one_smul R x)⟩
  exact .of_corepresentable (DerivedCategory.homologyFunctor _ 0) o (key O) (key A)
    (DerivedCategory.bijective_homologyFunctor_map_singleFunctor_of_injective _ A)


end CategoryTheory
