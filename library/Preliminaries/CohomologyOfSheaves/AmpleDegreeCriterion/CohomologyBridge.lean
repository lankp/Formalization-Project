/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CohomologyBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic

/-!
# Cohomology over a field and cohomology in abelian groups

For a scheme `X` over a field `k` and an `𝒪_X`-module `ℱ` the `k`-module `Hⁿ(X, ℱ)` and the abelian
group `Hⁿ(X, ℱ)` have the same underlying group, naturally in `ℱ`.

## Main definitions

* `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup`: the additive equivalence of the two.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup_naturality`: it is natural in the module.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `k`-module `Hⁿ(X, ℱ)` and the abelian group `Hⁿ(X, ℱ)` have the same underlying additive
group ([Stacks, Tag 01F1], part (1)). -/
public def cohomologyOverFieldAddEquivHgroup (F : X.Modules) (n : ℕ) :
    (cohomologyOverField k f F n : Type u) ≃+ (Hgroup X.ringCatSheaf ⊤ n F : Type u) :=
  ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
    X.ringCatSheaf ⊤ n).app F).addCommGroupIsoToAddEquiv

/-- The map induced on cohomology over a field is the derived map on elements. -/
public theorem cohomologyOverFieldMap_apply {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (x : (cohomologyOverField k f F n : Type u)) :
    cohomologyOverFieldMap k f φ n x =
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).map φ) x := by
  rw [cohomologyOverFieldMap]
  exact ModuleCat.restrictScalars.map_apply _ _ x

/-- The cohomology with values in modules over the global sections, as a functor to abelian groups.
It is reducible since it only abbreviates a composite. -/
public abbrev derivedSectionsForget (X : Scheme.{u}) (n : ℕ) :=
  (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n ⋙
    forget₂ (ModuleCat.{u} ↑(X.ringCatSheaf.obj.obj (op (⊤ : X.Opens)))) AddCommGrpCat.{u}

/-- The map induced by a morphism of modules does not depend on the module structure of the
cohomology. -/
public theorem derivedSectionsForget_map_apply {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (y : ((derivedSectionsForget X n).obj F : Type u)) :
    (derivedSectionsForget X n).map φ y =
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).map φ) y :=
  rfl

/-- The comparison isomorphism is natural, on elements. -/
public theorem rightDerivedEvaluationForgetIso_naturality_apply {F G : X.Modules} (φ : F ⟶ G)
    (n : ℕ) (y : ((derivedSectionsForget X n).obj F : Type u)) :
    (DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf ⊤ n).hom.app G ((derivedSectionsForget X n).map φ y) =
      (Hfunctor X.ringCatSheaf ⊤ n).map φ
        ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
          X.ringCatSheaf ⊤ n).hom.app F y) :=
  NatTrans.naturality_apply
    (DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
      X.ringCatSheaf ⊤ n).hom φ y

/-- A morphism of modules induces the same map on the cohomology over `k` and on the cohomology in
abelian groups. -/
public theorem cohomologyOverFieldAddEquivHgroup_naturality {F G : X.Modules} (φ : F ⟶ G)
    (n : ℕ) (x : (cohomologyOverField k f F n : Type u)) :
    cohomologyOverFieldAddEquivHgroup k f G n (cohomologyOverFieldMap k f φ n x) =
      (Hfunctor X.ringCatSheaf ⊤ n).map φ
        (cohomologyOverFieldAddEquivHgroup k f F n x) :=
  (congrArg (cohomologyOverFieldAddEquivHgroup k f G n)
      ((cohomologyOverFieldMap_apply k f φ n x).trans
        (derivedSectionsForget_map_apply φ n x).symm)).trans
    (rightDerivedEvaluationForgetIso_naturality_apply φ n x)

end AlgebraicGeometry

end
