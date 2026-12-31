/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/IdealSubsheafLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.AdicQuotientModuleTower
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Local description of the sheafification of a submodule

Let `M` be a sheaf of modules on a site and `N` a submodule of the underlying presheaf of modules. A
section of `M` lies in the smallest submodule of `M` that contains `N` if and only if its
restrictions along a covering sieve lie in `N`.

## Main definitions

* `DCAG.SheafOfModules.Submodule.sheafify`: the submodule of the sections that lie in `N` locally.

## Main results

* `DCAG.SheafOfModules.sheafifySubmodule_eq_sheafify`,
  `DCAG.SheafOfModules.mem_sheafifySubmodule_iff`: this description.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u v

namespace DCAG.PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {M : PresheafOfModules.{w} R} {J : GrothendieckTopology C}

/-- A section lies in `sheafify N J` if and only if its restrictions along a covering sieve lie in
`N`. -/
theorem mem_sheafify_iff {N : M.Submodule} {X : Cᵒᵖ} {x : M.obj X} :
    x ∈ (sheafify N J).obj X ↔
      ∃ S : Sieve X.unop, S ∈ J X.unop ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.map f.op x ∈ N.obj (op Y) := by
  refine ⟨fun hx => ⟨N.toSubfunctor.sieveOfSection x, hx, fun _ _ hf => hf⟩, ?_⟩
  rintro ⟨S, hS, hx⟩
  exact J.superset_covering (fun _ f hf => hx f hf) hS

/-- The submodule `N` is contained in `sheafify N J`. -/
theorem le_sheafify (N : M.Submodule) : N ≤ sheafify N J :=
  N.toSubfunctor.le_sheafify J

end DCAG.PresheafOfModules.Submodule

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{w} R}

/-- A section of `M` lies in a submodule `P` of the sheaf of modules `M` if its restrictions along a
covering sieve lie in a submodule `N ≤ P`. -/
theorem mem_of_sieveOfSection_mem (P : M.Submodule) {N : M.val.Submodule}
    (h : N ≤ P.toSubmodule) {X : Cᵒᵖ} {x : M.val.obj X}
    (hx : N.toSubfunctor.sieveOfSection x ∈ J X.unop) : x ∈ P.obj X :=
  P.isSheaf x (J.superset_covering (fun _ _ hf => h _ hf) hx)

/-- The submodule of the sheaf of modules `M` whose sections lie in `N` locally. -/
def Submodule.sheafify (N : M.val.Submodule) : M.Submodule where
  toSubmodule := DCAG.PresheafOfModules.Submodule.sheafify N J
  isSheaf _ _ hs := (N.toSubfunctor.sheafify_sheafify (isSheaf_forgetPresheaf M)).le _ hs

/-- The submodule underlying `Submodule.sheafify N`. -/
@[simp]
theorem Submodule.sheafify_toSubmodule (N : M.val.Submodule) :
    (Submodule.sheafify (M := M) N).toSubmodule =
      DCAG.PresheafOfModules.Submodule.sheafify N J :=
  rfl

/-- The smallest submodule of the sheaf of modules `M` that contains `N` consists of the sections
that lie in `N` locally. -/
theorem sheafifySubmodule_eq_sheafify (N : M.val.Submodule) :
    sheafifySubmodule N = Submodule.sheafify N :=
  le_antisymm (sheafifySubmodule_le (DCAG.PresheafOfModules.Submodule.le_sheafify N))
    (_root_.SheafOfModules.Submodule.le_iff.2 fun _ _ hx =>
      mem_of_sieveOfSection_mem _ (le_sheafifySubmodule N) hx)

/-- A section lies in `sheafifySubmodule N` if and only if its restrictions along a covering sieve
lie in `N`. -/
theorem mem_sheafifySubmodule_iff {N : M.val.Submodule} {X : Cᵒᵖ} {x : M.val.obj X} :
    x ∈ (sheafifySubmodule N).obj X ↔
      ∃ S : Sieve X.unop, S ∈ J X.unop ∧
        ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y) := by
  rw [sheafifySubmodule_eq_sheafify]
  exact DCAG.PresheafOfModules.Submodule.mem_sheafify_iff

/-- A section whose restrictions along a covering sieve lie in `N` lies in `sheafifySubmodule N`. -/
theorem mem_sheafifySubmodule_of_mem {N : M.val.Submodule} {X : Cᵒᵖ} {x : M.val.obj X}
    {S : Sieve X.unop} (hS : S ∈ J X.unop)
    (hx : ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y)) :
    x ∈ (sheafifySubmodule N).obj X :=
  mem_sheafifySubmodule_iff.2 ⟨S, hS, hx⟩

/-- A section of `sheafifySubmodule N` has restrictions in `N` along a covering sieve. -/
theorem exists_sieve_of_mem_sheafifySubmodule {N : M.val.Submodule} {X : Cᵒᵖ}
    {x : M.val.obj X} (hx : x ∈ (sheafifySubmodule N).obj X) :
    ∃ S : Sieve X.unop, S ∈ J X.unop ∧
      ∀ ⦃Y : C⦄ (f : Y ⟶ X.unop), S f → M.val.map f.op x ∈ N.obj (op Y) :=
  mem_sheafifySubmodule_iff.1 hx

/-- The inclusions of submodules are compatible with composition. -/
@[reassoc]
theorem Submodule.homOfLE_comp_homOfLE {N₁ N₂ N₃ : M.Submodule} (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃) :
    Submodule.homOfLE h₁₂ ≫ Submodule.homOfLE h₂₃ = Submodule.homOfLE (h₁₂.trans h₂₃) :=
  rfl

end DCAG.SheafOfModules

end
