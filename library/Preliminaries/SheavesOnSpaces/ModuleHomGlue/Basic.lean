/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleHomGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing

/-!
# Glueing morphisms of sheaves of modules on a scheme

Let `M` and `N` be sheaves of modules on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleHomGlue.localModuleHomOfApp`: the morphism `M|_U ⟶ N|_U` given by
  linear maps on sections that are compatible with restriction.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_cover`,
  `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_cover_app`: morphisms on the members
  of an open covering that agree on the intersections come from a unique morphism `M ⟶ N`.

## References

* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

variable {X : Scheme.{u}}

/-- The morphism `M|_U ⟶ N|_U` given by linear maps `Γ(M, V) ⟶ Γ(N, V)` for `V ≤ U` that are
compatible with restriction. -/
def localModuleHomOfApp {M N : X.Modules} (U : X.Opens)
    (g : ∀ V : X.Opens, V ≤ U → (Γ(M, V) ⟶ Γ(N, V)))
    (hsmul : ∀ (V : X.Opens) (hV : V ≤ U) (r : Γ(X, V)) (s : Γ(M, V)),
      g V hV (r • s) = r • g V hV s)
    (hres : ∀ (V W : X.Opens) (hV : V ≤ U) (hWV : W ≤ V) (s : Γ(M, V)),
      g W (hWV.trans hV) (M.presheaf.map (homOfLE hWV).op s) =
        N.presheaf.map (homOfLE hWV).op (g V hV s)) :
    TopCat.Sheaf.LocalModuleHom M.val N.val U where
  app V hV := ModuleCat.ofHom
    { toFun := g V hV
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := hsmul V hV }
  naturality hV hWV s := hres _ _ hV hWV s

/-- Let `U i` be an open covering of `X`. Morphisms `M|_{U i} ⟶ N|_{U i}` that agree on the
intersections come from a unique morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_cover {M N : X.Modules} {ι : Type u} {U : ι → X.Opens}
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, TopCat.Sheaf.LocalModuleHom M.val N.val (U i))
    (hf : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j),
      (f i).app V hVi = (f j).app V hVj) :
    ∃! φ : M ⟶ N, ∀ (i : ι) (V : X.Opens) (hV : V ≤ U i),
      φ.val.app (op V) = (f i).app V hV := by
  obtain ⟨ψ, hψ, huniq⟩ :=
    TopCat.Sheaf.existsUnique_hom_of_localModuleHom U hU M.val N.val N.isSheaf f hf
  exact ⟨⟨ψ⟩, hψ, fun φ' hφ' ↦ SheafOfModules.hom_ext (huniq φ'.val hφ')⟩

/-- Let `U i` be an open covering of `X`. Linear maps `Γ(M, V) ⟶ Γ(N, V)` for all `V ≤ U i` that are
compatible with restriction and do not depend on `i` come from a unique morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_cover_app {M N : X.Modules} {ι : Type u} {U : ι → X.Opens}
    (hU : ⨆ i, U i = ⊤)
    (g : ∀ (i : ι) (V : X.Opens), V ≤ U i → (Γ(M, V) ⟶ Γ(N, V)))
    (hsmul : ∀ (i : ι) (V : X.Opens) (hV : V ≤ U i) (r : Γ(X, V)) (s : Γ(M, V)),
      g i V hV (r • s) = r • g i V hV s)
    (hres : ∀ (i : ι) (V W : X.Opens) (hV : V ≤ U i) (hWV : W ≤ V) (s : Γ(M, V)),
      g i W (hWV.trans hV) (M.presheaf.map (homOfLE hWV).op s) =
        N.presheaf.map (homOfLE hWV).op (g i V hV s))
    (hg : ∀ (i j : ι) (V : X.Opens) (hVi : V ≤ U i) (hVj : V ≤ U j), g i V hVi = g j V hVj) :
    ∃! φ : M ⟶ N, ∀ (i : ι) (V : X.Opens) (hV : V ≤ U i), φ.app V = g i V hV := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_hom_of_cover hU
    (fun i ↦ localModuleHomOfApp (U i) (g i) (hsmul i) (hres i))
    (fun i j V hVi hVj ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ congr($(hg i j V hVi hVj) s)))
  refine ⟨φ, fun i V hV ↦ ?_, fun φ' hφ' ↦ huniq φ' fun i V hV ↦ ?_⟩
  · ext s
    exact congr($(hφ i V hV) s)
  · exact ModuleCat.hom_ext (LinearMap.ext fun s ↦ congr($(hφ' i V hV) s))

end DCAG.AlgebraicGeometry.ModuleHomGlue
