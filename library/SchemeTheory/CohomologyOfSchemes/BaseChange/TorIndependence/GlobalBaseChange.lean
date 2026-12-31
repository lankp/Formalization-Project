/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/GlobalBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic

/-!
# The derived base change map of a pair of complexes

Let `X' = X ×_S S'` with `g' : X' ⟶ X`, `f' : X' ⟶ S'`, let `K` and `K'` be complexes on `X` and
`X'`, and `φ : L(g')^* K ⟶ K'`.  They define a morphism `Lg^* Rf_* K ⟶ Rf'_* K'`.

## Main definitions

* `AlgebraicGeometry.derivedBaseChangeComp`: this morphism.
* `AlgebraicGeometry.PointwiseBaseChange`: the condition that `φ` induces isomorphisms on the stalks
  of the cohomology sheaves after base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08HY, 0DJ7, 0DJ8, 0DJ9
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.Cohomology.DerivedBaseChange

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}}

/-- A commutative square of schemes is one of ringed spaces. -/
theorem comp_toShHom_of_comm {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom := by
  simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom] using
    congrArg (fun k : X' ⟶ S ↦ k.toLRSHom.toShHom) w

/-- The composite `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K ⟶ Rf'_* K'` of the base change map and `Rf'_* φ`.
-/
def derivedBaseChangeComp (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g) (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') :
    (derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforward f.toLRSHom.toShHom).obj K) ⟶
      (derivedPushforward f'.toLRSHom.toShHom).obj K' :=
  derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom
      g.toLRSHom.toShHom (comp_toShHom_of_comm w) K ≫
    (derivedPushforward f'.toLRSHom.toShHom).map φ

/-- The maps on the stalks of the cohomology sheaves given by `φ` are invertible after base change,
at every point of `X'` and in every degree. -/
abbrev PointwiseBaseChange (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g) (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') : Prop :=
  ∀ (x' : X') (n : ℤ), IsIso (baseChangeCohomologyMap f g f' g' w K K' φ x' n)

end AlgebraicGeometry
