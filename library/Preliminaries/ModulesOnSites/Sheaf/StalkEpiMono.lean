/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkEpiMono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOfModules.Colimits

/-!
# Epimorphisms of sheaves of modules on a space

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace DCAG.SheafOfModules.StalkEpiMono

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The homomorphism of the stalks at `x` of a morphism of sheaves of modules. -/
noncomputable def stalkMap {M N : SheafOfModules.{u} O} (f : M ⟶ N) (x : X) :
    TopCat.Presheaf.stalk M.val.presheaf x ⟶ TopCat.Presheaf.stalk N.val.presheaf x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf O.obj).map f.val)

/-- An epimorphism of sheaves of modules is surjective on stalks. -/
theorem stalk_surjective_of_epi {M N : SheafOfModules.{u} O} (f : M ⟶ N) [Epi f] (x : X) :
    Function.Surjective (stalkMap f x) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1
    (EpiMono.isLocallySurjective_of_epi f) x

/-- A morphism of sheaves of modules is an epimorphism if every section of `N` is locally the image
of a section of `M`. -/
theorem epi_of_exists_sections {M N : SheafOfModules.{u} O} (f : M ⟶ N)
    (h : ∀ (U : Opens X) (t : N.val.obj (op U)) (x : X), x ∈ U →
      ∃ (V : Opens X) (hVU : V ≤ U) (_ : x ∈ V) (s : M.val.obj (op V)),
        f.val.app (op V) s = N.val.map (homOfLE hVU).op t) :
    Epi f := by
  refine EpiMono.epi_of_isLocallySurjective f
    ((TopCat.Presheaf.isLocallySurjective_iff _).2 fun U t x hx ↦ ?_)
  obtain ⟨V, hVU, hxV, s, hs⟩ := h U t x hx
  exact ⟨V, hVU, ⟨s, hs⟩, hxV⟩

/-- If `f : M ⟶ N` is an epimorphism of sheaves of modules, then every section of `N` is locally the
image of a section of `M`. -/
theorem exists_sections_of_epi {M N : SheafOfModules.{u} O} (f : M ⟶ N) [Epi f]
    (U : Opens X) (t : N.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (_ : x ∈ V) (s : M.val.obj (op V)),
      f.val.app (op V) s = N.val.map (homOfLE hVU).op t := by
  obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).1 (EpiMono.isLocallySurjective_of_epi f) U t x hx
  exact ⟨V, hVU, hxV, s, hs⟩

end DCAG.SheafOfModules.StalkEpiMono
