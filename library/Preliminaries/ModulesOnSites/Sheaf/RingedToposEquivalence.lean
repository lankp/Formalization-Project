/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of topoi whose direct image is an equivalence

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe v u w v' u' w'

/-- If the direct image of a morphism of topoi is an equivalence, then so is the inverse image. -/
@[sga "4 IV 3.4" "partial"]
instance MorphismOfTopoi.isEquivalence_inverseImage {E : Type u} [Category.{v} E] {F : Type u'}
    [Category.{v'} F] (f : MorphismOfTopoi E F) [f.pushforward.IsEquivalence] :
    f.inverseImage.IsEquivalence :=
  f.adj.isEquivalence_left_of_isEquivalence_right

/-- If `f_*` is an equivalence, then the unit of `f⁻¹ ⊣ f_*` is an isomorphism. -/
instance MorphismOfTopoi.isIso_adj_unit {E : Type u} [Category.{v} E] {F : Type u'}
    [Category.{v'} F] (f : MorphismOfTopoi E F) [f.pushforward.IsEquivalence] :
    IsIso f.adj.unit :=
  f.adj.unit_isIso_of_L_fully_faithful

/-- If `f_*` is an equivalence, then the counit of `f⁻¹ ⊣ f_*` is an isomorphism. -/
instance MorphismOfTopoi.isIso_adj_counit {E : Type u} [Category.{v} E] {F : Type u'}
    [Category.{v'} F] (f : MorphismOfTopoi E F) [f.pushforward.IsEquivalence] :
    IsIso f.adj.counit :=
  f.adj.counit_isIso_of_R_fully_faithful

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- If `f_*` is an equivalence and `f^♯` an isomorphism, then `f⁻¹ O_Y ⟶ O_X` is an isomorphism. -/
instance isIso_fSharpInverseImage (f : RingedToposHom X Y)
    [f.toToposHom.pushforward.IsEquivalence] [IsIso f.fSharp] :
    IsIso f.fSharpInverseImage := by
  suffices IsIso (X.forgetRing.map f.fSharpInverseImage) from
    isIso_of_reflects_iso f.fSharpInverseImage X.forgetRing
  have h0 : IsIso (Y.forgetRing.map f.fSharp) := Functor.map_isIso Y.forgetRing f.fSharp
  have h1 : IsIso (f.toToposHom.inverseImage.map (Y.forgetRing.map f.fSharp)) :=
    Functor.map_isIso f.toToposHom.inverseImage (Y.forgetRing.map f.fSharp)
  have h2 : IsIso (f.toToposHom.adj.counit.app (X.forgetRing.obj X.O)) := inferInstance
  rw [fSharpInverseImage_forget]
  exact IsIso.comp_isIso' h1 h2

end AlgebraicGeometry.RingedToposHom
