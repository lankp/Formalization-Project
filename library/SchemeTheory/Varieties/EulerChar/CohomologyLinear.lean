/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/CohomologyLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology of a scheme over a field is a linear functor

Let `X` be a scheme over a field `k`. The category of modules on `X` is `k`-linear, and so is each
cohomology functor `Hⁿ(X, -)`. In degree zero, `H⁰(X, M)` is the space of morphisms `𝒪_X ⟶ M`.

## Main definitions

* `AlgebraicGeometry.modulesLinearOverField`: the `k`-linear structure on the category of modules.
* `AlgebraicGeometry.unitHomLinearEquivCohomologyZero`: the `k`-linear isomorphism
  `Hom(𝒪_X, M) ≃ H⁰(X, M)`.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldMap_smul`: `Hⁿ(X, c • φ) = c • Hⁿ(X, φ)`.
* `AlgebraicGeometry.bijective_sections_eval_top`: a global section of a sheaf of modules is the
  same as an element of its value on `X`.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `k`-linear structure on the category of modules on a scheme `X` over `k`: a scalar acts on a
morphism as its image in the functions on each open. It is reducible, so that it unfolds to
`AlgebraicGeometry.modulesLinear`. -/
abbrev modulesLinearOverField : Linear k X.Modules :=
  AlgebraicGeometry.modulesLinear k (Over.mk f)

/-- The cohomology of modules on a scheme over `k` is `k`-linear: `Hⁿ(X, c • φ) = c • Hⁿ(X, φ)` for
every morphism `φ` of modules. -/
theorem cohomologyOverFieldMap_smul (c : k) {F G : X.Modules} (φ : F ⟶ G) (n : ℕ) :
    letI := modulesLinearOverField k f
    cohomologyOverFieldMap k f (c • φ) n = c • cohomologyOverFieldMap k f φ n := by
  let := modulesLinearOverField k f
  let := DCAG.Cohomology.AffineBase.baseSectionsAlgebra k (Over.mk f)
  have h : ((moduleGlobalSections (Over.mk f).left).rightDerived
      n).map (c • φ) =
      c • ((moduleGlobalSections (Over.mk f).left).rightDerived
        n).map φ :=
    (DCAG.Cohomology.AffineBase.linear_rightDerived_moduleGlobalSections k (Over.mk f) n).map_smul
      φ c
  unfold cohomologyOverFieldMap
  ext x
  refine (congrArg (fun g ↦ g.hom x) h).trans ?_
  set g := ((moduleGlobalSections (Over.mk f).left).rightDerived
    n).map φ
  change (algebraMap k Γ((Over.mk f).left, ⊤) c) • (g.hom x) =
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom c) • (g.hom x)
  congr 1

/-- Evaluation on `X` is a bijection from the global sections of a sheaf of modules, as compatible
families, to its value on `X`. -/
theorem bijective_sections_eval_top (M : X.Modules) :
    Function.Bijective (fun s : M.sections ↦ s.val (op ⊤)) := by
  refine ⟨fun s t hst ↦ ?_, fun m ↦ ?_⟩
  · apply Subtype.ext
    funext U
    rw [← s.property (homOfLE (le_top : U.unop ≤ ⊤)).op,
      ← t.property (homOfLE (le_top : U.unop ≤ ⊤)).op]
    exact congrArg _ hst
  · refine ⟨⟨fun U ↦ M.val.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m, fun g ↦ ?_⟩,
      congrArg (fun φ ↦ φ.hom m) (M.val.presheaf.map_id (op (⊤ : X.Opens)))⟩
    exact congrArg (fun φ ↦ φ.hom m)
      (M.val.presheaf.map_comp (homOfLE (le_top : _ ≤ (⊤ : X.Opens))).op g).symm

/-- The action of `k` on the functions on `X` defined by the structure morphism is the composite of
`k ⟶ Γ(Spec k, ⊤)` with the map on global functions. -/
private theorem baseRingToSections_top (c : k) :
    (show X.ringCatSheaf.obj.obj (op ⊤) from
      AlgebraicGeometry.baseRingToSections k (Over.mk f) (op ⊤) c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom c :=
  congrArg (fun φ ↦ φ.hom (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom c))
    (X.ringCatSheaf.obj.map_id (op (⊤ : X.Opens)))

/-- The `k`-linear isomorphism `Hom(𝒪_X, M) ≃ H⁰(X, M)` for a module `M` on a scheme `X` over `k`,
given by evaluation at the global section `1`. -/
@[ega "0 5.1.1" "Hom(O_X, special case"]
def unitHomLinearEquivCohomologyZero (M : X.Modules) :
    letI := modulesLinearOverField k f
    (structureSheafModule X ⟶ M) ≃ₗ[k] cohomologyOverField k f M 0 := by
  let := modulesLinearOverField k f
  let ev : (structureSheafModule X ⟶ M) → cohomologyOverField k f M 0 :=
    fun g ↦ (cohomologyOverFieldZeroIsoSections k f M).inv.hom
      (g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)))
  have hbij : Function.Bijective ev :=
    (ConcreteCategory.bijective_of_isIso (cohomologyOverFieldZeroIsoSections k f M).inv).comp
      ((bijective_sections_eval_top M).comp M.unitHomEquiv.bijective)
  exact .ofBijective
    { toFun := ev
      map_add' := fun g h ↦ by
        change (cohomologyOverFieldZeroIsoSections k f M).inv.hom
          ((g.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤)) +
            (h.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤))) = _
        exact map_add _ _ _
      map_smul' := fun c g ↦ by
        change (cohomologyOverFieldZeroIsoSections k f M).inv.hom ((g.val.app (op ⊤)).hom
          ((show X.ringCatSheaf.obj.obj (op ⊤) from
            AlgebraicGeometry.baseRingToSections k (Over.mk f) (op ⊤) c) •
              (1 : X.ringCatSheaf.obj.obj (op ⊤)))) =
          c • (cohomologyOverFieldZeroIsoSections k f M).inv.hom
            ((g.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤)))
        rw [baseRingToSections_top]
        refine (congrArg (cohomologyOverFieldZeroIsoSections k f M).inv.hom
          ((g.val.app (op ⊤)).hom.map_smul _ _)).trans ?_
        exact (cohomologyOverFieldZeroIsoSections k f M).inv.hom.map_smul c _ } hbij

end AlgebraicGeometry

end
