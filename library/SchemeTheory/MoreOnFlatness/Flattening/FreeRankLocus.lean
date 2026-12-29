/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.FreeAtGenericPoints
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.Varieties.ComponentDegrees.Rank
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The locus where a module is free of a fixed rank, and its image in the base

For an `𝒪_X`-module `F` on a scheme, the set of points near which `F` is free of rank `p` is
open, and the rank is determined by the point. For the family of Situation 05MP and a scheme `T`
over its base, the image in `T` of that locus for the module pulled back to `X ×_S T` is again
open, because the base change of a smooth family is universally open; and a point of `T` lies in
that image exactly when the module is free of rank `p` near the generic point of the fibre over
that point. The generic-point condition of Situation 05MP therefore says precisely that this
image is everything, and the image grows under base change.

## Main definitions

* `AlgebraicGeometry.FreeAtGenericPointsSituation.freeRankLocus` is the locus in `X ×_S T` where
  the pulled-back module is free of rank `p`.
* `AlgebraicGeometry.FreeAtGenericPointsSituation.baseRankLocus` is its image in `T`.

## Main results

* `AlgebraicGeometry.isOpen_setOf_freeAtPointOfRank` and
  `AlgebraicGeometry.freeAtPointOfRank_unique`: freeness of a fixed rank near a point is an open
  condition, and the rank is determined.

## Implementation notes

`AlgebraicGeometry.FreeAtPointOfRank` is spelled with
`DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank`, whose single field is the same as
that of `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`; the three transport lemmas
`invertibleRank_of_moduleIso`, `invertibleRank_pullback` and `invertibleRank_pullback_comp` state
invariance under an isomorphism of modules, stability under pullback, and the combination of the
two that compares pullbacks along a composite with pullbacks along its factors. The last is what
lets a witness open be shrunk (`invertibleRank_pullback_of_le`) and transported along a transition
morphism of base changes.

Openness of the free-rank locus needs no hypothesis on the module: a witness neighbourhood of one
of its points is a neighbourhood of all of its points, so the locus is a union of opens. That the
rank is determined is read off the fibre rank on the intersection of two witnesses, which is
nonempty because it contains the point.

That a point of the base lies in the image of the locus exactly when the module is free of rank
`p` near the fibre's generic point is the only place where irreducibility of the fibres is used:
a point of the locus over `t` lies in the fibre over `t`, so the preimage in that fibre of its
witness neighbourhood is a nonempty open, and a nonempty open of an irreducible space contains
its generic point.

## References

* [Stacks Project, Tag 05MP](https://stacks.math.columbia.edu/tag/05MP)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Transport of finite local freeness of a fixed rank -/

/-- The `DCAG` version of finite local freeness of a fixed rank implies the Mathlib-style one. -/
private theorem isFiniteLocallyFreeOfRank_of_invertible {X : Scheme.{u}} {M : X.Modules} {p : ℕ}
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M p :=
  ⟨h.exists_isFiniteLocallyFreeOfRankData⟩

/-- The Mathlib-style version of finite local freeness of a fixed rank implies the `DCAG` one. -/
private theorem invertible_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} {M : X.Modules} {p : ℕ}
    (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p :=
  ⟨h.exists_isFiniteLocallyFreeOfRankData⟩

/-- Finite local freeness of a fixed rank is invariant under an isomorphism of modules. -/
theorem invertibleRank_of_moduleIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (p : ℕ)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} N p :=
  invertible_of_isFiniteLocallyFreeOfRank
    (SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e
      (isFiniteLocallyFreeOfRank_of_invertible h))

/-- Finite local freeness of a fixed rank is stable under pullback. -/
theorem invertibleRank_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (p : ℕ)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u} M p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj M) p := by
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact invertible_of_isFiniteLocallyFreeOfRank
    (DCAG.AlgebraicGeometry.ComponentDegrees.rankPullbackData f.base f.toRingCatSheafHom M p
      (isFiniteLocallyFreeOfRank_of_invertible h))

/-- If the pullback of a module along a morphism is finite locally free of rank `p`, then so is
its pullback along that morphism precomposed with any other. -/
theorem invertibleRank_pullback_comp {X Y Z : Scheme.{u}} (F : X.Modules) (p : ℕ)
    {b : Z ⟶ X} {a : Y ⟶ Z} {d : Y ⟶ X} (hd : a ≫ b = d)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback b).obj F) p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback d).obj F) p :=
  invertibleRank_of_moduleIso ((Scheme.Modules.pullbackComp a b).app F ≪≫
    eqToIso (congrArg (fun k : Y ⟶ X => (Scheme.Modules.pullback k).obj F) hd)) p
    (invertibleRank_pullback a _ p h)

/-- Finite local freeness of a fixed rank on an open set passes to a smaller open set. -/
theorem invertibleRank_pullback_of_le {X : Scheme.{u}} (F : X.Modules) (p : ℕ) {U V : X.Opens}
    (hUV : U ≤ V)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback V.ι).obj F) p) :
    DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj F) p :=
  invertibleRank_pullback_comp F p (Scheme.homOfLE_ι X hUV) h

/-! ### Freeness of a fixed rank near a point -/

/-- The locus where a module is free of a fixed rank is open: a witness neighbourhood of one of
its points witnesses the condition at every point of that neighbourhood. -/
theorem isOpen_setOf_freeAtPointOfRank {X : Scheme.{u}} (F : X.Modules) (p : ℕ) :
    IsOpen {x : X | FreeAtPointOfRank F x p} :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hxU, hU⟩ => ⟨U, fun _ hy => ⟨U, hy, hU⟩, U.2, hxU⟩

/-- The rank of a module free of a fixed rank near a point is determined: on the intersection of
two witness neighbourhoods, which contains the point, both ranks are the fibre rank. -/
@[sga "6 I 6.10" "special case"]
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

end
