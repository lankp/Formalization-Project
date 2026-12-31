/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/MorphismOfTopoiRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing

/-!
# Morphisms of topoi and sheaves of commutative rings

Let `f : Sh(C) → Sh(D)` be a morphism of topoi. Both `f_*` and `f⁻¹` preserve finite products, so
they act on sheaves of commutative rings.

## Main definitions

* `MorphismOfTopoi.inverseImageRing`, `MorphismOfTopoi.pushforwardRing`: the inverse and the
  direct image of sheaves of commutative rings.
* `MorphismOfTopoi.ringAdjunction`: they are adjoint.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' w'' v v' v'' u u' u''

namespace MorphismOfTopoi

section Images

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The inverse image of sheaves of commutative rings along a morphism of topoi: `f⁻¹` of the sheaf
of sets, with the induced ring operations. -/
noncomputable def inverseImageRing : Sheaf K CommRingCat.{w'} ⥤ Sheaf J CommRingCat.{w} :=
  inverseImageCommRingFunctor.{w, w', v, u, v', u'} f

/-- The direct image of sheaves of commutative rings along a morphism of topoi: `f_*` of the sheaf
of sets, with the induced ring operations. -/
noncomputable def pushforwardRing : Sheaf J CommRingCat.{w} ⥤ Sheaf K CommRingCat.{w'} :=
  pushforwardCommRingFunctor.{w, w', v, u, v', u'} f

/-- The direct image of a morphism of sheaves of commutative rings is `f_*` of the morphism of
sheaves of sets. -/
lemma pushforwardRing_map_forget {O O' : Sheaf J CommRingCat.{w}} (a : O ⟶ O') :
    (sheafCompose K (forget CommRingCat.{w'})).map (f.pushforwardRing.map a) =
      f.pushforward.map ((sheafCompose J (forget CommRingCat.{w})).map a) := by
  exact underlyingRingSheaf_map_pullbackCommRingSheafMap.{w', w, v', u', v, u} K f.pushforward a

/-- The inverse image of sheaves of commutative rings is left adjoint to the direct image. -/
noncomputable def ringAdjunction : f.inverseImageRing ⊣ f.pushforwardRing :=
  commRingImageAdjunction.{w, w', v, u, v', u'} f

end Images

end MorphismOfTopoi
