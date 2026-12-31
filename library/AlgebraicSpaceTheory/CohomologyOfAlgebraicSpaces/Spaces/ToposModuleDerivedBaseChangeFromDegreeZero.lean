/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeFromDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import Preliminaries.ModulesOnSites.Sheaf.PullbackRightExact
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.MoreOnAlgebra.DerivedCategory.RightDerivedInjectiveModel
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection

/-!
# The base change map in the derived category from the one of modules

## References

* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] HasDerivedCategory.standard enoughInjectives_modules

/-- A natural transformation that is an isomorphism at an object is one at every isomorphic object.
-/
private theorem isIso_app_of_iso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F G : 𝒞 ⥤ 𝒟}
    (α : F ⟶ G) {A A' : 𝒞} (e : A ≅ A') (h : IsIso (α.app A)) : IsIso (α.app A') := by
  have heq : α.app A' = F.map e.inv ≫ α.app A ≫ G.map e.hom := by
    rw [← α.naturality e.hom, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
      Category.id_comp]
  rw [heq]
  have := h
  infer_instance

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' Y Y' : AlgebraicSpaces B S hS}

/-! ### Injective modules -/

/-- The inverse image of modules along an étale morphism preserves injective objects. -/
theorem preservesInjectiveObjects_modulePullback_of_isEtale (i : X' ⟶ X)
    (hi : IsEtale B S hS i.hom) :
    (modulePullback B S hS i).PreservesInjectiveObjects where
  injective_obj {M} hM := by
    have := preservesInjectiveObjects_etaleModulePullback B S hS i hi
    have h : Injective ((etaleModulePullback.{u, u} B S hS i hi).obj M) :=
      Functor.injective_obj_of_injective _ hM
    exact Injective.of_iso ((modulePullbackIsoEtaleModulePullback B S hS i hi).app M).symm h

/-! ### The base change map -/

section Square

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]
    [PreservesFiniteLimits (modulePullback B S hS g')]
    [PreservesFiniteColimits (modulePullback B S hS g')]

omit [PreservesFiniteLimits (modulePullback B S hS g')]
  [PreservesFiniteColimits (modulePullback B S hS g')] in
/-- If `(g')^*` preserves injective modules and `g^*f_*N ⟶ f'_*(g')^*N` is an isomorphism for every
injective `N`, then `g^*Rf_*M ⟶ Rf'_*(g')^*M` is one for every `M` in `D⁺(𝒪_X)`. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_of_isIso_toposModuleBaseChangeMap_app_injective
    (comm : g' ≫ f = f' ≫ g)
    [(modulePullback B S hS g').PreservesInjectiveObjects]
    (hcomp : ∀ N : Modules.{u, u} B S hS X.1 X.2, Injective N →
      IsIso ((toposModuleBaseChangeMap f g f' g' comm).app N))
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2)) :
    IsIso ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M) := by
  obtain ⟨n, hn⟩ := M.2
  have hMn : M.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff M n).1 hn
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso M n
  refine isIso_app_of_iso _ (DCAG.InjectiveModel.plusQhIsoPlusQ
    ((InjectiveObject.ι (Modules.{u, u} B S hS X.1 X.2)).mapCochainComplexPlus.obj L) ≪≫ e) ?_
  have hinj : ∀ i : ℤ, Injective (((HomotopyCategory.Plus.quotient
      (Modules.{u, u} B S hS X.1 X.2)).obj
      ((InjectiveObject.ι (Modules.{u, u} B S hS X.1 X.2)).mapCochainComplexPlus.obj
        L)).obj.as.X i) := fun _ ↦ inferInstance
  refine DCAG.Cohomology.BaseChange.isIso_derived_app_Qh_of_acyclic
    (toposModulePushforward f) (toposModulePushforward f') (modulePullback B S hS g)
    (modulePullback B S hS g') (toposModuleBaseChangeMap f g f' g' comm)
    (asIso (modulePullback B S hS g).rightDerivedFunctorPlusUnith) _ ?_ ?_ ?_ ?_
  · infer_instance
  · infer_instance
  · have hinj' : ∀ i : ℤ, Injective ((((modulePullback B S hS g').mapHomotopyCategoryPlus).obj
        ((HomotopyCategory.Plus.quotient (Modules.{u, u} B S hS X.1 X.2)).obj
          ((InjectiveObject.ι (Modules.{u, u} B S hS X.1 X.2)).mapCochainComplexPlus.obj
            L))).obj.as.X i) := fun i ↦
      Functor.injective_obj_of_injective (modulePullback B S hS g') (hinj i)
    infer_instance
  · intro i
    exact hcomp _ (hinj i)

end Square

end AlgebraicGeometry.Space
