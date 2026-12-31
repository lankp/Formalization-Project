/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/
AdditivityOfDirectAndInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Topology.Sheaves.Init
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
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties

/-!
# Additivity of the direct and inverse images of sheaves of modules

The inverse image of sheaves of modules along a functor of categories of sheaves of sets that
preserves finite products is additive. So are the direct images along a morphism of topoi and along
a morphism of ringed topoi.

## Main results

* `DCAG.Sheaves.ToposPullback.additive_pullbackModuleFunctor`: the inverse image.
* `DCAG.Sheaves.ToposPushforward.additive_pushforwardModuleFunctor`: the direct image along a
  morphism of topoi.
* `DCAG.Sheaves.RingedToposModules.additive_pushforwardModules`: the direct image along a morphism
  of ringed topoi.

## References

* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Functor

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'}) {G G' : SheafOfModules.{ww'} O}

omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})] [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  [PreservesFiniteProducts Φ] in
/-- A functor `P` to sets that preserves finite products carries the pair of two morphisms followed
by `c` to the pair of their images followed by `P(c)`. -/
private lemma map_lift_comp_apply {P : Sheaf K (Type ww') ⥤ Type ww} [PreservesFiniteProducts P]
    {A B E Z : Sheaf K (Type ww')} (a : Z ⟶ A) (b : Z ⟶ B) (c : A ⨯ B ⟶ E) (x : P.obj Z) :
    P.map (Limits.prod.lift a b ≫ c) x = P.map c (P.prodObjMk (P.map a x) (P.map b x)) := by
  rw [Functor.map_comp_apply, Functor.map_lift_apply]

omit [K.HasSheafCompose (forget RingCat.{ww'})] in
/-- On the underlying sheaves of sets, the sum of two morphisms of sheaves of modules is the pair of
the two morphisms followed by the addition of the target. -/
lemma moduleSheafFunctor_map_add (φ ψ : G ⟶ G') :
    (moduleSheafFunctor O).map (φ + ψ) =
      Limits.prod.lift ((moduleSheafFunctor O).map φ) ((moduleSheafFunctor O).map ψ) ≫
        Sheaf.moduleAddHom O G' :=
  Sheaf.hom_ext_sections fun X s ↦ ((map_lift_comp_apply ((moduleSheafFunctor O).map φ)
    ((moduleSheafFunctor O).map ψ) _ s).trans
      (Sheaf.sectionsFunctor_map_moduleAddHom O G' X _ _)).symm

/-- The inverse image of sheaves of modules along a functor between categories of sheaves of sets
that preserves finite products is additive. Source: [Stacks Project, Tag 03D2]. -/
instance additive_pullbackModuleFunctor : (pullbackModuleFunctor J Φ O).Additive where
  map_add {_ _ φ ψ} :=
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun X ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (congrArg (fun m ↦ (Φ ⋙ Sheaf.sectionsFunctor J X).map m x)
          (moduleSheafFunctor_map_add O φ ψ)).trans
            (map_lift_comp_apply (P := Φ ⋙ Sheaf.sectionsFunctor J X) _ _ _ x)))

end DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPushforward

open DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf J RingCat.{ww})

/-- The direct image of sheaves of modules along a morphism of topoi is additive. Source:
[Stacks Project, Tag 03D1]. -/
instance additive_pushforwardModuleFunctor : (pushforwardModuleFunctor f O).Additive :=
  inferInstanceAs (pullbackModuleFunctor K f.pushforward O).Additive

end DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.RingedToposModules

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- The direct image, from modules over the inverse image of a sheaf of rings `O` to `O`-modules, is
additive. -/
instance additive_directImageModules
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (O : Sheaf K RingCat.{w'}) :
    (directImageModules f O).Additive :=
  inferInstanceAs (pushforwardModuleFunctor f (inverseImageRingSheaf f O) ⋙
    SheafOfModules.restrictScalars (ringUnit f O)).Additive

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- The direct image of sheaves of modules along a morphism of ringed topoi is additive. Source:
[Stacks Project, Tag 03D6]. -/
instance additive_pushforwardModules (f : RingedToposHom X Y) :
    (pushforwardModules f).Additive :=
  inferInstanceAs (SheafOfModules.restrictScalars f.fSharpInverseImage ⋙
    directImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).Additive

end DCAG.Sheaves.RingedToposModules

end
