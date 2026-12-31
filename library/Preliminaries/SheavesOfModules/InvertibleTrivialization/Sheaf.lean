/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleTrivialization/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic

/-!
# Invertible sheaves of modules are finite locally free of rank one

## Main results

* `DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible`: an invertible sheaf of
  modules on a ringed space with local stalks is finite locally free of rank one.
* `DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: a sheaf of modules on
  a scheme is invertible if and only if it is finite locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- Let `a` be a section of `L` over `W` such that `c ↦ c • a` is a bijection `𝒪(V) → L(V)` for
every open `V ⊆ W`.  Then `L` is isomorphic to the structure sheaf over `W`. -/
noncomputable def isoUnitOver (W : Opens X.carrier) (a : L.val.obj (op W))
    (ha : ∀ (V : Opens X.carrier) (hVW : V ≤ W),
      Function.Bijective fun c : X.presheaf.obj (op V) ↦ c • (L.val.map (homOfLE hVW).op a)) :
    L.over W ≅ SheafOfModules.unit ((structureSheafRing X).over W) :=
  ((SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun A ↦
      (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton _ _ (L.val.map (homOfLE (leOfHom A.unop.hom)).op a))
        (ha A.unop.left (leOfHom A.unop.hom))).toModuleIso)
      (fun A B f ↦ by
        ext
        simp only [ModuleCat.hom_comp]
        change (((O X).map (f.unop.left).op).hom (1 : X.presheaf.obj (op A.unop.left)))
              • (L.val.map (homOfLE (leOfHom B.unop.hom)).op).hom a
            = (L.val.map (f.unop.left).op).hom
                ((1 : X.presheaf.obj (op A.unop.left))
                  • (L.val.map (homOfLE (leOfHom A.unop.hom)).op).hom a)
        rw [map_one, one_smul, one_smul, ← PresheafOfModules.map_comp_apply]
        exact L.val.congr_map_apply (Subsingleton.elim _ _) a)).symm

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- An invertible sheaf of modules on a ringed space with local stalks is finite locally free of
rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (C := Opens X.carrier) (J := Opens.grothendieckTopology X.carrier) L 1 :=
  have := Invertible.isLocallyTrivial_of_isInvertible L
  Invertible.isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial L

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules

/-- A sheaf of modules on a scheme is invertible if and only if it is finite locally free of rank
one. -/
theorem Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one (Y : Scheme.{u}) (L : Y.Modules) :
    IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L ↔
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        (C := Opens Y) (J := Opens.grothendieckTopology Y) L 1 :=
  have : ∀ x : Y.toRingedSpace.carrier, IsLocalRing (ringStalk Y.toRingedSpace x) :=
    fun x ↦ Y.isLocalRing x
  ⟨fun h ↦
      have := h
      isFiniteLocallyFreeOfRank_one_of_isInvertible (X := Y.toRingedSpace) L,
    fun _ ↦ DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one Y.toRingedSpace L⟩

end DCAG.SheafOfModules

end
