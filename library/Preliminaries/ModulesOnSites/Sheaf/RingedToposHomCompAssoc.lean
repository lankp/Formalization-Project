/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposHomCompAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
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
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Composition of morphisms of ringed topoi is associative

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w' v'' u'' w'' v₃ u₃ w₃

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}} {W : RingedTopos.{v₃, u₃, w₃}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [W.J.HasSheafCompose (forget RingCat.{w₃})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [W.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]

/-- The direct image along `g ∘ f` is on morphisms the composition of those along `f` and `g`. -/
theorem toToposHom_pushforward_map_comp (f : RingedToposHom X Y) (g : RingedToposHom Y Z)
    {A B : X.Topos} (a : A ⟶ B) :
    (g.comp f).toToposHom.pushforward.map a =
      g.toToposHom.pushforward.map (f.toToposHom.pushforward.map a) :=
  rfl

/-- Associativity of a composition of three morphisms, the last two of which are direct images. -/
theorem pushforward_map_comp_assoc (g : RingedToposHom X Y) (h : RingedToposHom Y Z)
    {V : Z.Topos} {A : Y.Topos} {A' B' : X.Topos} (a : V ⟶ h.toToposHom.pushforward.obj A)
    (b : A ⟶ g.toToposHom.pushforward.obj A') (c : A' ⟶ B') :
    a ≫ h.toToposHom.pushforward.map (b ≫ g.toToposHom.pushforward.map c) =
      (a ≫ h.toToposHom.pushforward.map b) ≫ (h.comp g).toToposHom.pushforward.map c := by
  rw [toToposHom_pushforward_map_comp g h, CategoryTheory.Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Composition of morphisms of ringed topoi is associative. -/
@[stacks 01D3 "part (3): composition is associative"]
theorem comp_assoc (f : RingedToposHom X Y) (g : RingedToposHom Y Z) (h : RingedToposHom Z W) :
    h.comp (g.comp f) = (h.comp g).comp f := by
  rw [RingedToposHom.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [MorphismOfTopoi.mk.injEq]
    refine ⟨rfl, rfl, ?_⟩
    apply heq_of_eq
    apply Adjunction.ext
    apply NatTrans.ext
    funext V
    change (h.toToposHom.adj.comp (g.toToposHom.adj.comp f.toToposHom.adj)).unit.app V =
      ((h.toToposHom.adj.comp g.toToposHom.adj).comp f.toToposHom.adj).unit.app V
    simp only [Adjunction.comp_unit_app, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map, Category.assoc]
  · apply heq_of_eq
    apply W.forgetRing.map_injective
    change W.forgetRing.map (h.comp (g.comp f)).fSharp =
      W.forgetRing.map ((h.comp g).comp f).fSharp
    simp only [comp_fSharp_forget]
    exact pushforward_map_comp_assoc g h _ _ _

end AlgebraicGeometry.RingedToposHom
