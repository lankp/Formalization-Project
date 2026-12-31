/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.Divisors.InternalHomCoherent.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.InternalHomTilde.Basic

/-!
# The internal Hom on an affine scheme

Let `M` be a finitely presented module and `N` a module over a ring `R`.  The internal Hom of the
sheaves `M^~` and `N^~` on `Spec R` is the sheaf of the module `Hom_R(M, N)`.

## Main definitions

* `AlgebraicGeometry.InternalHomTildeIso`: an isomorphism of the two sheaves which maps the section
  of `f : M ⟶ N` to the morphism `f^~`.
* `AlgebraicGeometry.internalHomTildeIso`: the isomorphism for `M` finitely presented.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 0AXZ](https://stacks.math.columbia.edu/tag/0AXZ)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry

/-- The internal Hom from `M^~` to `N^~` is quasi-coherent if `M^~` is of finite presentation. -/
@[ega "I 9.1.1" "special case"]
private theorem sheafHomObj_isQuasicoherent (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    [(tilde M).IsFinitePresentation]
    (H : SheafHom (Spec R).sheaf (tilde M) (tilde N)) :
    H.obj.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (SheafHom.objIso (DCAG.SheafOfModules.SheafHomStalk.internalSheafHom
      (Spec R).toTopCat (Spec R).sheaf (tilde M) (tilde N)) H)
    (sheafHom_isQuasicoherent (tilde M) (tilde N))

/-- An isomorphism from the internal Hom of `M^~` and `N^~` to the sheaf of `Hom_R(M, N)` whose
inverse maps the section of `f : M ⟶ N` to the section of the internal Hom that is `f^~`. -/
@[stacks 01I8 "internal_hom"]
structure InternalHomTildeIso (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (H : SheafHom (Spec R).sheaf (tilde M) (tilde N)) where
  /-- The isomorphism of sheaves of modules. -/
  iso : H.obj ≅ tilde (ModuleCat.of R (M ⟶ N))
  /-- The inverse maps the section of `f` to `f^~`. -/
  inv_app_toOpen (f : M ⟶ N) :
    H.sectionsEquiv ⊤
        (iso.inv.val.app (op ⊤)
          (tilde.toOpen (ModuleCat.of R (M ⟶ N)) ⊤ f)) =
      (tilde.map f).over ⊤

/-- For `M` finitely presented, the internal Hom of `M^~` and `N^~` is isomorphic to the sheaf of
`Hom_R(M, N)`. -/
@[stacks 01I8 "internal_hom", no_expose, ega "I 1.3.12" "(ii)"]
noncomputable def internalHomTildeIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R)
    [Module.FinitePresentation R M]
    (H : SheafHom (Spec R).sheaf (tilde M) (tilde N)) :
    InternalHomTildeIso R M N H := by
  have : (tilde M).IsFinitePresentation :=
    (tilde_isFinitePresentation_iff M).2 ‹Module.FinitePresentation R M›
  have : (tilde N).IsQuasicoherent := inferInstance
  have : H.obj.IsQuasicoherent := sheafHomObj_isQuasicoherent R M N H
  let e := AlgebraicGeometry.sheafHomTildeΓLinearEquiv R M N H
  let eₘ : moduleSpecΓFunctor.obj H.obj ≅ ModuleCat.of R (M ⟶ N) := e.toModuleIso
  have : IsIso (Scheme.Modules.fromTildeΓ H.obj) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent H.obj
  refine ⟨(asIso (Scheme.Modules.fromTildeΓ H.obj)).symm ≪≫
    (tilde.functor R).mapIso eₘ, ?_⟩
  intro f
  have h_inv : eₘ.inv.hom f =
      (H.sectionsEquiv ⊤).symm ((tilde.map f).over ⊤) := rfl
  rw [← (H.sectionsEquiv ⊤).apply_symm_apply ((tilde.map f).over ⊤)]
  apply congrArg (H.sectionsEquiv ⊤)
  dsimp only [Iso.trans, Iso.symm, Functor.mapIso]
  rw [← h_inv]
  have hcanon := congrArg (fun k : ModuleCat.of R (M ⟶ N) ⟶ moduleSpecΓFunctor.obj H.obj ↦ k f)
    (AlgebraicGeometry.tilde_adjunction_unit_map_counit (R := R) H.obj eₘ.inv)
  convert hcanon using 1
  all_goals rfl

end AlgebraicGeometry
