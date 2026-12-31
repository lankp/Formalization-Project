/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocus.lean and
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeAtGenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.Varieties.ComponentDegrees.Rank

/-!
# The locus where a module is free of a given rank

## Main definitions

* `AlgebraicGeometry.FreeAtPointOfRank`: a module is finite locally free of rank `p` on a
  neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.invertibleRank_pullback`: the pullback of a module that is finite locally free
  of rank `p` is finite locally free of rank `p`.
* `AlgebraicGeometry.isOpen_setOf_freeAtPointOfRank`: the points near which a module is free of rank
  `p` form an open.
* `AlgebraicGeometry.freeAtPointOfRank_unique`: the rank is determined by the point.

## References

* [Stacks Project, Tag 05MP](https://stacks.math.columbia.edu/tag/05MP)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The module `F` is finite locally free of rank `p` on a neighbourhood of `x`. -/
abbrev FreeAtPointOfRank {X : Scheme.{u}} (F : X.Modules) (x : X) (p : ℕ) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback U.ι).obj F) p

/-- The two definitions of finite locally free modules of rank `p` agree, first direction. -/
private theorem isFiniteLocallyFreeOfRank_of_invertible {X : Scheme.{u}} {M : X.Modules} {p : ℕ}
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M p :=
  ⟨h.exists_isFiniteLocallyFreeOfRankData⟩

/-- The two definitions of finite locally free modules of rank `p` agree, second direction. -/
private theorem invertible_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} {M : X.Modules} {p : ℕ}
    (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p :=
  ⟨h.exists_isFiniteLocallyFreeOfRankData⟩

/-- A module that is isomorphic to a finite locally free module of rank `p` is finite locally free
of rank `p`. -/
theorem invertibleRank_of_moduleIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (p : ℕ)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} N p :=
  invertible_of_isFiniteLocallyFreeOfRank
    (SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e
      (isFiniteLocallyFreeOfRank_of_invertible h))

/-- The pullback of a finite locally free module of rank `p` is finite locally free of rank `p`. -/
theorem invertibleRank_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (p : ℕ)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj M) p := by
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact invertible_of_isFiniteLocallyFreeOfRank
    (DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData f.base f.toRingCatSheafHom M p
      (isFiniteLocallyFreeOfRank_of_invertible h))

/-- If the pullback of a module along `b` is finite locally free of rank `p`, then so is that along
every composite `a ≫ b`. -/
theorem invertibleRank_pullback_comp {X Y Z : Scheme.{u}} (F : X.Modules) (p : ℕ)
    {b : Z ⟶ X} {a : Y ⟶ Z} {d : Y ⟶ X} (hd : a ≫ b = d)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback b).obj F) p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback d).obj F) p :=
  invertibleRank_of_moduleIso ((Scheme.Modules.pullbackComp a b).app F ≪≫
    eqToIso (congrArg (fun k : Y ⟶ X => (Scheme.Modules.pullback k).obj F) hd)) p
    (invertibleRank_pullback a _ p h)

/-- If a module is finite locally free of rank `p` on an open, then so it is on every smaller open.
-/
theorem invertibleRank_pullback_of_le {X : Scheme.{u}} (F : X.Modules) (p : ℕ) {U V : X.Opens}
    (hUV : U ≤ V)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback V.ι).obj F) p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj F) p :=
  invertibleRank_pullback_comp F p (Scheme.homOfLE_ι X hUV) h

/-- The points near which a module is free of rank `p` form an open. -/
theorem isOpen_setOf_freeAtPointOfRank {X : Scheme.{u}} (F : X.Modules) (p : ℕ) :
    IsOpen {x : X | FreeAtPointOfRank F x p} :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hxU, hU⟩ => ⟨U, fun _ hy => ⟨U, hy, hU⟩, U.2, hxU⟩

/-- The rank of a module that is free near a point is determined by the point.  See also
[SGA, 6 I 6.10]. -/
theorem freeAtPointOfRank_unique {X : Scheme.{u}} (F : X.Modules) {x : X} {n m : ℕ}
    (hn : FreeAtPointOfRank F x n) (hm : FreeAtPointOfRank F x m) : n = m := by
  obtain ⟨U, hxU, hU⟩ := hn
  obtain ⟨V, hxV, hV⟩ := hm
  exact Scheme.Modules.isFiniteLocallyFreeOfRank_unique
    ((Scheme.Modules.pullback (U ⊓ V).ι).obj F)
    (isFiniteLocallyFreeOfRank_of_invertible
      (invertibleRank_pullback_of_le F n (inf_le_left : U ⊓ V ≤ U) hU))
    (isFiniteLocallyFreeOfRank_of_invertible
      (invertibleRank_pullback_of_le F m (inf_le_right : U ⊓ V ≤ V) hV))
    ⟨x, ⟨hxU, hxV⟩⟩

end AlgebraicGeometry
