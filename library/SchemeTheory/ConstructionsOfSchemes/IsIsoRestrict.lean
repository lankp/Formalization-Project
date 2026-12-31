/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# Isomorphisms of sheaves of modules are local

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrictFunctor_map`: a morphism of sheaves of
  modules on a scheme is an isomorphism if its restrictions along a jointly surjective family of
  open immersions are.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A morphism of sheaves of modules on a scheme is an isomorphism if its restrictions along a
jointly surjective family of open immersions are. -/
theorem isIso_of_isIso_restrictFunctor_map {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) {I : Type*} {Y : I → Scheme.{u}} (j : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hcov : ∀ x : X, ∃ (i : I) (y : Y i), j i y = x)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (j i)).map φ)) : IsIso φ := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk φ fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcov x
  have : IsIso ((Scheme.Modules.restrictFunctor (j i)).map φ) := h i
  have h3 : IsIso ((Scheme.Modules.restrictFunctor (j i) ⋙ Scheme.Modules.toPresheaf _ ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ) :=
    Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y) _
  have h2 : IsIso ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M ≫
      (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (j i y)).map φ) := by
    rw [← (Scheme.Modules.restrictStalkNatIso (j i) y).hom.naturality φ]
    infer_instance
  have h2' : IsIso ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M ≫
      (TopCat.Presheaf.stalkFunctor Ab.{u} (j i y)).map φ.mapPresheaf) := h2
  exact (isIso_comp_left_iff ((Scheme.Modules.restrictStalkNatIso (j i) y).hom.app M) _).mp h2'

end AlgebraicGeometry.Scheme.Modules

end
