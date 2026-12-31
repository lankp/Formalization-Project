/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSectionsPresheafCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.Descent.AmitsurComplex
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import SchemeTheory.Descent.BigSiteColimits.FiniteDisjointSections
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Base change of the sections of a presheaf cokernel

Let `K ⟶ P` be a morphism of modules on an algebraic space and `C` its cokernel as a presheaf. If
the sections of `K` and `P` over a chart are obtained by base change from those over a larger chart,
then so are the sections of `C`.

## Main definitions

* `AlgebraicGeometry.Space.chartPresheafSectionsModule`,
  `AlgebraicGeometry.Space.chartPresheafRestrictLinear`: the restriction of scalars and of sections
  along a morphism of charts, for a presheaf of modules.

## Main results

* `AlgebraicGeometry.Space.exists_baseChangeEquiv_sections_of_isPresheafCokernel`: the statement
  above.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- For a morphism of charts `V ⟶ U`, the sections over `V` of a presheaf of modules as a module
over the ring of `U`. -/
@[instance_reducible]
def chartPresheafSectionsModule
    (C : PresheafOfModules.{m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    Module (chartRing B S hS F hF U) (C.obj (op V)) :=
  Module.compHom _ (chartRestrict f)

/-- The restriction of sections of a presheaf of modules along a morphism of charts `V ⟶ U`, as a
map linear over the ring of `U`. -/
def chartPresheafRestrictLinear
    (C : PresheafOfModules.{m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    letI := chartPresheafSectionsModule C f
    (C.obj (op U) : Type m) →ₗ[chartRing B S hS F hF U] (C.obj (op V) : Type m) :=
  let := chartPresheafSectionsModule C f
  { toFun := fun n ↦ C.map f.op n
    map_add' := map_add (C.map f.op).hom
    map_smul' := fun c n ↦ (C.map_smul f.op c n).symm ▸ rfl }

/-- Let `C` be the presheaf cokernel of a morphism `K ⟶ P` of `𝒪_F`-modules and `V ⟶ U` a morphism
of charts. If the maps `𝒪(V) ⊗ K(U) ⟶ K(V)` and `𝒪(V) ⊗ P(U) ⟶ P(V)` are bijective, then
`𝒪(V) ⊗ C(U)` is isomorphic to `C(V)` by a map with `1 ⊗ n ↦ n|_V`. -/
theorem exists_baseChangeEquiv_sections_of_isPresheafCokernel
    {K P : Modules.{u, m} B S hS F hF}
    {C : PresheafOfModules.{m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj}
    (a : K ⟶ P) (π : P.val ⟶ C) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hK : Function.Bijective (sectionsBaseChange K f))
    (hP : Function.Bijective (sectionsBaseChange P f)) :
    letI := chartAlgebra (hF := hF) f
    ∃ e : TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V)
          (C.obj (op U)) ≃ₗ[chartRing B S hS F hF V] (C.obj (op V) : Type m),
      ∀ n, e (TensorProduct.tmul _ (1 : chartRing B S hS F hF V) n) = C.map f.op n := by
  let _ := chartAlgebra (hF := hF) f
  let _ := chartSectionsModule K f
  let _ := chartSectionsModule P f
  let _ := chartPresheafSectionsModule C f
  have _ := chartSections_isScalarTower K f
  have _ := chartSections_isScalarTower P f
  have _ : IsScalarTower (chartRing B S hS F hF U) (chartRing B S hS F hF V)
      (C.obj (op V)) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨Module.BaseChange.baseChangeEquivOfPresentation
    (a.val.app (op U)).hom (π.app (op U)).hom (a.val.app (op V)).hom (π.app (op V)).hom
    (chartRestrictLinear K f) (chartRestrictLinear P f) (chartPresheafRestrictLinear C f)
    (fun x ↦ (PresheafOfModules.naturality_apply a.val f.op x).symm)
    (fun x ↦ (PresheafOfModules.naturality_apply π f.op x).symm)
    hK hP (hπ.surjective (op U)) (hπ.surjective (op V))
    (fun x ↦ hπ.app_app_eq_zero (op U) x)
    (fun x hx ↦ (hπ.exact (op V) x).mp hx), fun n ↦ ?_⟩
  exact Module.BaseChange.baseChangeEquivOfPresentation_one_tmul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n

end AlgebraicGeometry.Space
