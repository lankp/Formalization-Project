/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/ModuleIsoFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.MorphismsOfSchemes.Flat.Module

/-!
# Flatness over the base under isomorphisms

## Main results

* `AlgebraicGeometry.isFlatOver_of_moduleIso`: a module isomorphic to a flat module is flat.
* `AlgebraicGeometry.isFlatOver_comp_iso_iff`: flatness over the target does not change when the
  morphism is composed with an isomorphism.
* `AlgebraicGeometry.isFlatOver_overPullback_map_iff`: for `X` over `T` and `U ⟶ T`, a module on
  `X ×_T U` is flat over `T ×_T U` if and only if it is flat over `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- A module isomorphic to a module flat over the target is flat over the target. -/
theorem isFlatOver_of_moduleIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {F G : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ G)
    (hF : IsFlatOver f F) : IsFlatOver f G :=
  fun x ↦ isFlatOverAt_of_moduleIso f e x (hF x)

/-- A module flat over `Y` is flat over every scheme isomorphic to `Y`. -/
theorem isFlatOver_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFlatOver f.toLRSHom.toShHom M) :
    IsFlatOver (f ≫ e.hom).toLRSHom.toShHom M := fun x ↦
  IsFlatOverAt.comp f.toLRSHom.toShHom e.hom.toLRSHom.toShHom M x (hM x)
    (Flat.stalkMap e.hom _)

/-- A module is flat over `Y` if and only if it is flat over a scheme isomorphic to `Y`. -/
theorem isFlatOver_comp_iso_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z)
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    IsFlatOver f.toLRSHom.toShHom M ↔ IsFlatOver (f ≫ e.hom).toLRSHom.toShHom M := by
  refine ⟨isFlatOver_comp_iso f e M, fun h ↦ ?_⟩
  simpa using isFlatOver_comp_iso (f ≫ e.hom) e.symm M h

/-- For a scheme `X` over `T` and a morphism `b : U ⟶ T`, a module on `X ×_T U` is flat over
`T ×_T U` if and only if it is flat over `U`. -/
theorem isFlatOver_overPullback_map_iff {T U : Scheme.{u}} (X : Over T) (b : U ⟶ T)
    (N : SheafOfModules.{u} (structureSheafRing (pullback X.hom b).toRingedSpace)) :
    IsFlatOver ((Over.pullback b).map
          (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left.toLRSHom.toShHom N ↔
      IsFlatOver (pullback.snd X.hom b).toLRSHom.toShHom N := by
  have hm : ((Over.pullback b).map (Over.homMk X.hom : X ⟶ Over.mk (𝟙 T))).left ≫
      (asIso (pullback.snd (𝟙 T) b)).hom = pullback.snd X.hom b := by
    dsimp only [Over.pullback, asIso_hom, Comma.mapLeft_obj_hom, Functor.id_obj,
      Over.map_obj_left, Over.map_obj_hom, Over.homMk_left]
    exact pullback.lift_snd _ _ _
  rw [isFlatOver_comp_iso_iff _ (asIso (pullback.snd (𝟙 T) b)) N, hm]

end AlgebraicGeometry
