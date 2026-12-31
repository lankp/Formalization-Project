/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Divisors.Norm.Basic

/-!
# Pullback of a finite locally free sheaf of modules

The pullback of a finite locally free sheaf of modules is finite locally free.

## Main results

* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback`: The pullback of a finite locally
  free sheaf of modules is finite locally free.
* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme`: The pullback of a finite
  locally free module along a morphism of schemes is finite locally free.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree

/-- The pullback of a finite locally free sheaf of modules is finite locally free. -/
theorem pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : _root_.SheafOfModules.{u} S)
    (h : IsFiniteLocallyFree.{u, u, u} M) :
    IsFiniteLocallyFree.{u, u, u} ((_root_.SheafOfModules.pullback φ).obj M) := by
  obtain ⟨q, hq, hfinite⟩ := h.exists_isFiniteLocallyFreeData
  obtain ⟨q', hq', e, -, hI⟩ := DCAG.Divisors.local_generators_pullback f φ M q hq
  refine ⟨q', hq', ⟨fun i ↦ ?_⟩⟩
  have : Finite (q.generators (e i)).I := (hfinite.isFiniteType (e i)).finite
  exact ⟨Finite.of_equiv _ (Equiv.cast (hI i).symm)⟩

/-- The pullback of a finite locally free module along a morphism of schemes is finite locally free.
-/
theorem pullback_scheme {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)
    (h : IsFiniteLocallyFree.{u, u, u} M) :
    IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj M) :=
  pullback g.base g.toRingCatSheafHom M h

end AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
