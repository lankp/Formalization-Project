/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/SheafBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.BaseChangeComparison

/-!
# Base change of the sections of a coproduct of copies of the structure sheaf

## Main results

* `SheafOfModules.bijective_liftBaseChange_of_tautBasis`: if the images of the unit sections are
  bases over `T` and `W`, then the sections over `W` are the base change of those over `T`.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {T W : C}

/-- Let `M` receive morphisms from copies of the structure sheaf such that the images of the unit
sections are bases of the sections over `T` and `W`. Then the sections over `W` are the base change
of those over `T`. -/
theorem bijective_liftBaseChange_of_tautBasis {I : Type w} {M : SheafOfModules.{max t r} R}
    (μ : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ M) (h : W ⟶ T)
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module A (M.val.obj (op T))] [Module A (M.val.obj (op W))] [Module B (M.val.obj (op W))]
    [IsScalarTower A B (M.val.obj (op W))]
    (basT : Module.Basis I A (M.val.obj (op T))) (basW : Module.Basis I B (M.val.obj (op W)))
    (hbasT : ∀ i, basT i = tautGen μ i (op T)) (hbasW : ∀ i, basW i = tautGen μ i (op W))
    (rM : M.val.obj (op T) →ₗ[A] M.val.obj (op W))
    (hrM : ∀ x, rM x = M.val.restrictₛₗ h.op x) :
    Function.Bijective (rM.liftBaseChange B) :=
  Module.BaseChange.bijective_liftBaseChange_of_basis basT basW rM fun i ↦ by
    rw [hbasT, hrM, restrict_tautGen, hbasW]

end SheafOfModules
