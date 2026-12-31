/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/PullbackFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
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
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness and pullback along a flat morphism

Let `X ⟶ Y ⟶ S` be morphisms of schemes and `G` a module on `Y`. At a point where `X ⟶ Y` is flat,
flatness of `G` over `S` is equivalent to flatness of the pullback of `G` over `S`. If `X ⟶ Y` is
surjective and flat, the equivalence holds globally.

## Main results

* `AlgebraicGeometry.isFlatOverAt_iff_modulePullback_isFlatOverAt`: the equivalence at a point.
* `AlgebraicGeometry.isFlatOver_iff_modulePullback_isFlatOver`: the global equivalence.

## References

* [Stacks Project, Tag 02JZ](https://stacks.math.columbia.edu/tag/02JZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry

open RingedSpaceModuleAdjunction

universe u

/-- **Stacks 02JZ.** If `f : X ⟶ Y` is flat at `x`, a module `G` on `Y` is flat over `S` at `f x` if
and only if its pullback to `X` is flat over `S` at `x`. -/
@[stacks 02JZ "pointwise equivalence"]
public theorem isFlatOverAt_iff_modulePullback_isFlatOverAt
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (x : X) (hf : AlgebraicGeometry.IsFlatAt f.toLRSHom.toShHom x) :
      AlgebraicGeometry.IsFlatOverAt q.toLRSHom.toShHom G (f.base x) ↔
      AlgebraicGeometry.IsFlatOverAt (f ≫ q).toLRSHom.toShHom
        ((modulePullback f.toLRSHom.toShHom).obj G) x := by
  let A := S.presheaf.stalk (q.base (f.base x))
  let B := Y.presheaf.stalk (f.base x)
  let C := X.presheaf.stalk x
  let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf (f.base x)
  let P := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
    ((modulePullback f.toLRSHom.toShHom).obj G).val.presheaf x
  let h : A →+* B := (q.stalkMap (f.base x)).hom
  let g : B →+* C := (f.stalkMap x).hom
  have hcomp : ((f ≫ q).stalkMap x).hom = g.comp h := by
    simpa [h, g, RingHom.comp_apply] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f q x)
  let : Algebra A B := h.toAlgebra
  let : Algebra B C := g.toAlgebra
  let k : A →+* C := ((f ≫ q).stalkMap x).hom
  let : Algebra A C := k.toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, k, hcomp]
  let : Module A M := Module.compHom _ h
  let : IsScalarTower A B M := IsScalarTower.of_compHom A B M
  let : Module A P := Module.compHom _ k
  let : IsScalarTower A C P := IsScalarTower.of_compHom A C P
  have : Module.Flat B C := hf
  have : IsLocalHom (algebraMap B C) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨e, _⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom G x
  change Module.Flat A M ↔ Module.Flat A P
  exact (Module.Flat.tensorProduct_iff_of_faithfullyFlat (R := A) (S := B)
    (S' := C) (M := M)).symm.trans (Module.Flat.equiv_iff (e.restrictScalars A)).symm

/-- **Stacks 02JZ.** If `f : X ⟶ Y` is surjective and flat, a module on `Y` is flat over `S` if and
only if its pullback to `X` is flat over `S`. -/
@[stacks 02JZ "global equivalence"]
public theorem isFlatOver_iff_modulePullback_isFlatOver
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    (G : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    [Surjective f] [Flat f] :
    AlgebraicGeometry.IsFlatOver q.toLRSHom.toShHom G ↔
      AlgebraicGeometry.IsFlatOver (f ≫ q).toLRSHom.toShHom
        ((modulePullback f.toLRSHom.toShHom).obj G) := by
  refine ⟨fun h x => (isFlatOverAt_iff_modulePullback_isFlatOverAt f q G x
    (Flat.stalkMap f x)).mp (h (f.base x)), fun h y => ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  exact (isFlatOverAt_iff_modulePullback_isFlatOverAt f q G x (Flat.stalkMap f x)).mpr (h x)

end AlgebraicGeometry
