/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/SiteEquivalenceCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# Cohomology of sheaves of modules and equivalences of sites

Let `e : C' ≌ C` be an equivalence of categories that is continuous in both directions for
topologies on `C'` and `C`, and `R` a sheaf of rings on `C`. Restriction along `e` is an equivalence
`Φ` from sheaves of `R`-modules to sheaves of modules over the restriction `R'` of `R`. It keeps the
global sections and the cohomology.

## Main definitions

* `DCAG.Cohomology.SiteModules.reindexGlobalSectionRingHom`: the homomorphism `Γ(C, R) ⟶ Γ(C', R')`.
* `DCAG.Cohomology.SiteModules.reindexGlobalSectionsIso`: the isomorphism `Γ(C, M) ≅ Γ(C', Φ M)`.
* `DCAG.Cohomology.SiteModules.reindexGlobalModuleCohomologyIso`: the isomorphism
  `H^n(C, M) ≅ H^n(C', Φ M)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{r})

/-- The homomorphism `Γ(C, R) ⟶ Γ(C', R')` that restricts a global section along an equivalence of
sites, where `R'` is the restriction of `R`. -/
def reindexGlobalSectionRingHom :
    GlobalSectionRing R →+* GlobalSectionRing (DCAG.SheafOfModules.reindexRing J' e R) where
  toFun s := ⟨fun X ↦ s.1 (e.functor.op.obj X), fun f ↦ s.2 (e.functor.op.map f)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [e.inverse.IsContinuous J J'] in
/-- The values of the restriction of a global section. -/
@[simp]
theorem reindexGlobalSectionRingHom_apply_val (s : GlobalSectionRing R) (X : C'ᵒᵖ) :
    (reindexGlobalSectionRingHom J' e R s).1 X = s.1 (e.functor.op.obj X) :=
  rfl

/-- The global sections of a sheaf of `R`-modules are those of its restriction along an equivalence
of sites, as modules over `Γ(C, R)`. -/
def reindexGlobalSectionsIso :
    globalSectionsFunctor.{u, v, r, w} R ≅
      (DCAG.SheafOfModules.reindexEquivalence.{r, w} (J' := J') e R).functor ⋙
        globalSectionsFunctor.{u, v, r, w} (DCAG.SheafOfModules.reindexRing J' e R) ⋙
        ModuleCat.restrictScalars (reindexGlobalSectionRingHom J' e R) :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      (LinearEquiv.ofBijective
        ({ toFun := fun s ↦ ⟨fun X ↦ s.1 (e.functor.op.obj X), fun f ↦ s.2 (e.functor.op.map f)⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          (globalSectionsFunctor.{u, v, r, w} R).obj M →ₗ[GlobalSectionRing R]
            ((DCAG.SheafOfModules.reindexEquivalence.{r, w} (J' := J') e R).functor ⋙
              globalSectionsFunctor.{u, v, r, w} (DCAG.SheafOfModules.reindexRing J' e R) ⋙
              ModuleCat.restrictScalars (reindexGlobalSectionRingHom J' e R)).obj M)
        (by
          have h := Functor.bijective_sectionsPrecomp e.functor.op (M.val.presheaf ⋙ forget _)
          refine ⟨fun s t hst ↦ h.1 (Subtype.ext (congrArg Subtype.val hst)), fun t ↦ ?_⟩
          obtain ⟨s, hs⟩ := h.2 ⟨t.1, t.2⟩
          exact ⟨s, Subtype.ext (congrArg Subtype.val hs)⟩)))
    (fun _ ↦ rfl)

/-- The cohomology of a sheaf of `R`-modules is that of its restriction along an equivalence of
sites, as a module over `Γ(C, R)`. -/
def reindexGlobalModuleCohomologyIso (M : SheafOfModules.{max u v r w} R) (n : ℕ) :
    (globalModuleCohomology.{u, v, r, w} R n).obj M ≅
      (ModuleCat.restrictScalars (reindexGlobalSectionRingHom J' e R)).obj
        ((globalModuleCohomology.{u, v, r, w} (DCAG.SheafOfModules.reindexRing J' e R) n).obj
          ((DCAG.SheafOfModules.reindexEquivalence.{r, max u v r w} (J' := J') e R).functor.obj
            M)) := by
  let Φ := (DCAG.SheafOfModules.reindexEquivalence.{r, max u v r w} (J' := J') e R).functor
  let res := ModuleCat.restrictScalars.{max u v r w} (reindexGlobalSectionRingHom J' e R)
  let Γ' := globalSectionsFunctor.{u, v, r, max u v r w}
    (DCAG.SheafOfModules.reindexRing J' e R)
  have : Φ.IsEquivalence := inferInstance
  have : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
  have : PreservesFiniteLimits Φ := inferInstance
  have : PreservesFiniteColimits Φ := inferInstance
  have hres := ((Functor.exact_tfae res).out 2 4).mp fun S hS ↦ by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢; assumption
  have : PreservesFiniteLimits res := hres.1
  have : PreservesFiniteColimits res := hres.2
  have : res.PreservesHomology := Functor.preservesHomologyOfExact res
  exact (Functor.rightDerivedIsoOfNatIso
      (reindexGlobalSectionsIso.{u, v, r, max u v r w} J' e R) n).app M ≪≫
    DCAG.RightDerivedComp.objIso Φ (injectiveResolution M)
      (Functor.isZero_rightDerived_of_exact Φ M) (Γ' ⋙ res) n ≪≫
    (Functor.rightDerivedCompIso Γ' res n).app (Φ.obj M)

end DCAG.Cohomology.SiteModules

end
