/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/Compose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# A submodule of a submodule as a submodule

Let `M` be a sheaf of modules on a site, `N` a submodule of `M` and `G` a submodule of `N`.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.compose`: `G` as a submodule of `M`
* `DCAG.AlgebraicGeometry.SubmodulePrimitives.composeIso`: the two are isomorphic modules

## Main results

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.compose_obj_of_eq_top`: where `G` is all of `N`, the
  sections are those of `N`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v v₁ u₁ u

namespace DCAG.AlgebraicGeometry.SubmodulePrimitives

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{v} R}

/-- The sections of `G` over `U` as a submodule of the sections of `M`. -/
def composeObj (N : M.Submodule) (G : N.toSheafOfModules.Submodule) (U : Cᵒᵖ) :
    Submodule ↑(R.obj.obj U) ↑(M.val.obj U) :=
  Submodule.map (N.obj U).subtype (G.obj U)

/-- A section of `M` lies in `composeObj N G U` if and only if it lies in `N` and, as a section of
`N`, in `G`. -/
theorem mem_composeObj_iff (N : M.Submodule) (G : N.toSheafOfModules.Submodule)
    (U : Cᵒᵖ) (s : ↑(M.val.obj U)) :
    s ∈ composeObj N G U ↔ ∃ h : s ∈ N.obj U, (⟨s, h⟩ : ↥(N.obj U)) ∈ G.obj U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hG⟩
    exact ⟨⟨s, h⟩, hG, rfl⟩

/-- The submodule `composeObj N G U` is contained in the sections of `N`. -/
theorem composeObj_le (N : M.Submodule) (G : N.toSheafOfModules.Submodule) (U : Cᵒᵖ) :
    composeObj N G U ≤ N.obj U := by
  rintro s ⟨y, _, rfl⟩
  exact y.2

/-- A section in `composeObj N G U` lies in `G` as a section of `N`. -/
theorem mem_of_mem_composeObj (N : M.Submodule) (G : N.toSheafOfModules.Submodule) (U : Cᵒᵖ)
    {s : ↑(M.val.obj U)} (hs : s ∈ composeObj N G U) :
    (⟨s, composeObj_le N G U hs⟩ : ↥(N.obj U)) ∈ G.obj U := by
  obtain ⟨_, hG⟩ := (mem_composeObj_iff N G U s).1 hs
  exact hG

/-- The submodules `composeObj N G U` as a submodule of the presheaf of modules. -/
def preCompose (N : M.Submodule) (G : N.toSheafOfModules.Submodule) : M.val.Submodule where
  obj U := composeObj N G U
  map {U V} g := by
    rintro s ⟨y, hy, rfl⟩
    exact ⟨N.toSheafOfModules.val.map g y, G.map_mem g hy, rfl⟩

/-- The submodule `G` of `N` as a submodule of `M`. -/
def compose (N : M.Submodule) (G : N.toSheafOfModules.Submodule) : M.Submodule where
  toSubmodule := preCompose N G
  isSheaf := by
    intro U s hs
    have hsN : s ∈ N.obj U := by
      refine N.isSheaf s (J.superset_covering (fun V i hi ↦ ?_) hs)
      exact composeObj_le N G _ hi
    refine (mem_composeObj_iff N G U s).2 ⟨hsN, ?_⟩
    refine G.isSheaf (⟨s, hsN⟩ : ↥(N.obj U)) (J.superset_covering (fun V i hi ↦ ?_) hs)
    have key : (⟨M.val.map i.op s, composeObj_le N G _ hi⟩ : ↥(N.obj (op V))) ∈ G.obj (op V) :=
      mem_of_mem_composeObj N G _ hi
    exact key

/-- If `G` contains all sections of `N` over `U`, then the sections of `compose N G` over `U` are
those of `N`. -/
theorem compose_obj_of_eq_top (N : M.Submodule) (G : N.toSheafOfModules.Submodule)
    {U : Cᵒᵖ} (hG : G.obj U = ⊤) : (compose N G).obj U = N.obj U := by
  refine le_antisymm (composeObj_le N G U) fun s hs ↦ ?_
  refine (mem_composeObj_iff N G U s).2 ⟨hs, ?_⟩
  rw [hG]
  trivial

/-- The sections of `G` over `U` are isomorphic to `composeObj N G U`. -/
def composeEquiv (N : M.Submodule) (G : N.toSheafOfModules.Submodule) (U : Cᵒᵖ) :
    ↥(G.obj U) ≃ₗ[↑(R.obj.obj U)] ↥(composeObj N G U) where
  toFun y := ⟨(y.1 : ↥(N.obj U)).1, Submodule.mem_map_of_mem (f := (N.obj U).subtype) y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨(⟨x.1, composeObj_le N G U x.2⟩ : ↥(N.obj U)), mem_of_mem_composeObj N G U x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The module `compose N G` is isomorphic to `G`. -/
def composeIso (N : M.Submodule) (G : N.toSheafOfModules.Submodule) :
    (compose N G).toSheafOfModules ≅ G.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (composeEquiv N G U).symm.toModuleIso)
      (fun {U V} g ↦ by
        ext x
        refine Subtype.ext (Subtype.ext ?_)
        rfl))

end DCAG.AlgebraicGeometry.SubmodulePrimitives
