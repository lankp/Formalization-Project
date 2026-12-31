/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSource/Fpqc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.RingHom.Injective
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion

/-!
# Flatness and injectivity on local rings are fpqc local on the source

## Main results

* `AlgebraicGeometry.flat_isLocalAtSource_fpqc`: a morphism is flat if and only if its composites
  with the members of an fpqc covering of its source are.
* `AlgebraicGeometry.stalkwiseInjective_isLocalAtSource_fpqc`: the same for injectivity of all maps
  of local rings.

## References

* [Stacks Project, Tag 036K](https://stacks.math.columbia.edu/tag/036K)
* [Stacks Project, Tag 036L](https://stacks.math.columbia.edu/tag/036L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For ring homomorphisms `f : A → B` and `g : B → C` with `g` flat and local, `f` is flat if and
only if `g.comp f` is. See also [EGA, 0 6.6.4]. -/
private theorem flat_iff_flat_comp_of_local_homs
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing B] [IsLocalRing C]
    (f : A →+* B) (g : B →+* C) [IsLocalHom g]
    (hg : g.Flat) : f.Flat ↔ (g.comp f).Flat := by
  refine ⟨fun hf ↦ RingHom.Flat.comp hf hg, fun hcomp ↦ ?_⟩
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat A C := hcomp
  have : Module.Flat B C := hg
  have : IsLocalHom (algebraMap B C) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat (R := A) (S := B) C

/-- Flatness of morphisms of schemes is local on the source for fpqc coverings. -/
@[stacks 036K]
instance flat_isLocalAtSource_fpqc :
    MorphismProperty.IsLocalAtSource (@Flat : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)).toRespects
  refine MorphismProperty.IsLocalAtSource.mk_of_iff fun {X Y} f R hR ↦ ?_
  change R ∈ (Scheme.qcPrecoverage ⊓
    Scheme.precoverage (@Flat : MorphismProperty Scheme.{u})) X at hR
  constructor
  · intro hf U g hg
    exact MorphismProperty.comp_mem (@Flat : MorphismProperty Scheme.{u}) g f
      (hR.2.2 hg) hf
  · intro h
    refine Flat.of_stalkMap f fun x ↦ ?_
    obtain ⟨U, g, hg, ⟨y, hy⟩⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
        (F := Scheme.forget)).mp hR.2.1 x
    obtain rfl : g y = x := by simpa only [Scheme.forget_map'] using hy
    have : Flat (g ≫ f) := h hg
    have hgf' := Flat.stalkMap (g ≫ f) y
    rw [Scheme.Hom.stalkMap_comp] at hgf'
    change ((g.stalkMap y).hom.comp (f.stalkMap (g y)).hom).Flat at hgf'
    have : Flat g := hR.2.2 hg
    exact (flat_iff_flat_comp_of_local_homs
      (f.stalkMap (g y)).hom (g.stalkMap y).hom (Flat.stalkMap g y)).2 hgf'

/-- Injectivity of all maps of local rings of a morphism of schemes is local on the source for fpqc
coverings. -/
@[stacks 036L]
instance stalkwiseInjective_isLocalAtSource_fpqc :
    MorphismProperty.IsLocalAtSource
      (stalkwise (fun f ↦ Function.Injective f) : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  have : (stalkwise (fun f ↦ Function.Injective f) : MorphismProperty Scheme.{u}).RespectsIso :=
    stalkwise_respectsIso RingHom.injective_respectsIso
  refine MorphismProperty.IsLocalAtSource.mk_of_iff fun {X Y} f R hR ↦ ?_
  change R ∈ (Scheme.qcPrecoverage ⊓ Scheme.precoverage
    (@Flat : MorphismProperty Scheme.{u})) X at hR
  constructor
  · intro hf U g hg y
    have : Flat g := hR.2.2 hg
    rw [Scheme.Hom.stalkMap_comp]
    change Function.Injective ((g.stalkMap y).hom.comp (f.stalkMap (g y)).hom)
    have hinj : Function.Injective (g.stalkMap y).hom := by
      have hgy : (g.stalkMap y).hom.Flat := Flat.stalkMap g y
      let := (g.stalkMap y).hom.toAlgebra
      have : IsLocalHom
          (algebraMap ↑(X.presheaf.stalk (g.base y)) ↑(U.presheaf.stalk y)) := by
        rw [RingHom.algebraMap_toAlgebra]
        infer_instance
      have : Module.Flat ↑(X.presheaf.stalk (g.base y)) ↑(U.presheaf.stalk y) := hgy
      exact RingHom.FaithfullyFlat.injective Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact fun a b hab ↦ hf (g y) (hinj hab)
  · intro h x
    obtain ⟨U, g, hg, ⟨y, hy⟩⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
        (F := Scheme.forget)).mp hR.2.1 x
    obtain rfl : g y = x := by simpa only [Scheme.forget_map'] using hy
    have hcomp := h hg y
    rw [Scheme.Hom.stalkMap_comp] at hcomp
    exact fun a b hab ↦ hcomp (congrArg (g.stalkMap y).hom hab)

end AlgebraicGeometry
