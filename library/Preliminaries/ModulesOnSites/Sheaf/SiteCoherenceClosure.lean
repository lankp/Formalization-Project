/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Closure properties of coherence on a site

Stacks 01BY (1) says that a subsheaf of finite type of a coherent sheaf of modules is coherent.
This file proves it over a ringed site, for the predicate `SheafOfModules.IsCoherentOnSite` of
Stacks 03DL(8), together with its local forms.

## Main definitions

* `DCAG.SheafOfModules.presheafRelationsIsoOfInjective`: the presheaf of relations among a
  finite family of sections is unchanged by a map of presheaves of modules that is injective on
  sections.

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_of_mono`: a subsheaf of finite type of a coherent
  sheaf of modules on a site is coherent.

## Implementation notes

`SheafOfModules.IsCoherentOnSite` is defined over an arbitrary site, so coherence of the
restriction `M.over U` to a slice site is stated in the same vocabulary, and heredity is the
theorem `DCAG.SheafOfModules.isCoherentOnSite_over`.

For a map `ι : M ⟶ N` that is injective on sections, the relations among `s` and among `ι s`
are the same submodule of `R(V)^n` at every object `V`, so `presheafRelationsIsoOfInjective` is
the identity on elements.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

section Relations

variable {C : Type u} [Category.{v} C] {S : Cᵒᵖ ⥤ RingCat.{w}}

/-- The presheaf of relations among a finite family of sections `s` is isomorphic to the presheaf
of relations among `φ ∘ s`, for a map `φ` of presheaves of modules that is injective on sections:
at every object the two relation modules are the same submodule of the module of coefficient
tuples. -/
noncomputable def presheafRelationsIsoOfInjective {M N : PresheafOfModules.{m} S} (φ : M ⟶ N)
    (hφ : ∀ V : Cᵒᵖ, Function.Injective (φ.app V)) {U : C} {n : ℕ}
    (s : Fin n → M.obj (op U)) :
    PresheafOfModules.relations M s ≅
      PresheafOfModules.relations N (fun i ↦ φ.app (op U) (s i)) := by
  let e (V : (Over U)ᵒᵖ) :
      (PresheafOfModules.relations M s).obj V ≅
        (PresheafOfModules.relations N (fun i ↦ φ.app (op U) (s i))).obj V := by
    refine LinearEquiv.toModuleIso (LinearEquiv.ofEq _ _ (Submodule.ext fun a ↦ ?_))
    have key : Fintype.linearCombination (S.obj (op V.unop.left))
          (fun i ↦ N.restrictₛₗ V.unop.hom.op (φ.app (op U) (s i))) a =
        φ.app (op V.unop.left) (Fintype.linearCombination (S.obj (op V.unop.left))
          (fun i ↦ M.restrictₛₗ V.unop.hom.op (s i)) a) := by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      exact (congrArg (fun y ↦ a i • y)
        (PresheafOfModules.naturality_apply φ V.unop.hom.op (s i))).symm
    simp only [LinearMap.mem_ker, key]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hφ _ (by rw [h, map_zero])⟩
  refine PresheafOfModules.isoMk e ?_
  intro V W f
  ext a
  rfl

end Relations

section Subsheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A subsheaf of finite type of a coherent sheaf of modules on a site is coherent. -/
theorem isCoherentOnSite_of_mono {M N : SheafOfModules.{m} R} (ι : M ⟶ N) [Mono ι]
    (hN : SheafOfModules.IsCoherentOnSite N)
    (hM : PresheafOfModules.IsFiniteType J M.val) :
    SheafOfModules.IsCoherentOnSite M :=
  .mk' hM fun U n s ↦ isFiniteType_of_presheafIso
    (presheafRelationsIsoOfInjective ((SheafOfModules.forget R).map ι)
      (injective_app_of_mono ι) s).symm
    (hN.kernel_isFiniteType U n fun i ↦ ((SheafOfModules.forget R).map ι).app (op U) (s i))

end Subsheaf

end DCAG.SheafOfModules

end
