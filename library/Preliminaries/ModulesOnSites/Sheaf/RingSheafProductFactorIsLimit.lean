/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedIdempotents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor

/-!
# A product presentation of a sheaf of rings is a product

## Main definitions

* `DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation.isLimit`: a sheaf of commutative
  rings with a product presentation is the product of the factors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {ι : Type*}
  {R : Sheaf J CommRingCat.{u}} {factor : ι → Sheaf J CommRingCat.{u}}
  (hp : ProductPresentation R factor)

/-- The section of $R$ with given components in the factors. -/
def glue (U : Cᵒᵖ) (a : ∀ n, (factor n).obj.obj U) : R.obj.obj U :=
  (hp.surjective U a).choose

/-- The components of `glue` are the given ones. -/
theorem π_glue (U : Cᵒᵖ) (a : ∀ n, (factor n).obj.obj U) (n : ι) :
    (hp.π n).hom.app U (glue hp U a) = a n :=
  (hp.surjective U a).choose_spec n

/-- The morphism to $R$ with given components. -/
def lift (s : Fan factor) : s.pt ⟶ R :=
  ObjectProperty.homMk
    { app := fun U ↦ CommRingCat.ofHom
        { toFun := fun t ↦ glue hp U fun n ↦ (s.proj n).hom.app U t
          map_one' := hp.injective fun n ↦ by rw [π_glue]; simp
          map_mul' := fun t t' ↦ hp.injective fun n ↦ by
            rw [map_mul, π_glue, π_glue, π_glue]; simp
          map_zero' := hp.injective fun n ↦ by rw [π_glue]; simp
          map_add' := fun t t' ↦ hp.injective fun n ↦ by
            rw [map_add, π_glue, π_glue, π_glue]; simp }
      naturality := fun U V f ↦ by
        ext t
        refine hp.injective fun n ↦ ?_
        have h1 := π_glue hp V (fun n ↦ (s.proj n).hom.app V (s.pt.obj.map f t)) n
        have h2 := hp.app_map n f (glue hp U fun n ↦ (s.proj n).hom.app U t)
        rw [π_glue] at h2
        exact h1.trans ((ConcreteCategory.congr_hom ((s.proj n).hom.naturality f) t).trans
          h2.symm) }

/-- The components of `lift` are the given ones. -/
theorem lift_π (s : Fan factor) (n : ι) : lift hp s ≫ hp.π n = s.proj n := by
  ext U t
  exact π_glue hp U _ n

/-- $R$ is the product of the factors in the category of sheaves of commutative rings. -/
def isLimit : IsLimit (Fan.mk R hp.π) :=
  Fan.IsLimit.mk _ (lift hp) (lift_π hp) fun s m hm ↦ by
    ext U t
    refine hp.injective fun n ↦ ?_
    have h1 := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.hom.app U) (hm n)) t
    have h2 := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.hom.app U) (lift_π hp s n)) t
    exact h1.trans h2.symm

end DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation

end
