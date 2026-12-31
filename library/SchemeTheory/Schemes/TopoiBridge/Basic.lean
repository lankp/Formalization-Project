/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/TopoiBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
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
public import Mathlib.CategoryTheory.Subterminal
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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SitesAndSheaves.MorphismOfSites.TopologicalComparison

/-!
# The ringed topos of a ringed space

## Main definitions

* `DCAG.ToposBridge.ringedTopos`: the ringed topos of a ringed space.
* `DCAG.ToposBridge.morphismOfTopoi`: the morphism of topoi of a morphism of ringed spaces.
* `DCAG.ToposBridge.pushforwardModulesIso`: the direct image of modules along the morphism of topoi
  is isomorphic to the direct image along the morphism of ringed spaces.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00X2](https://stacks.math.columbia.edu/tag/00X2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe u

namespace DCAG.ToposBridge

/-- The ringed topos of a ringed space: the sheaves on its open sets, with the structure sheaf. -/
def ringedTopos (X : RingedSpace.{u, u}) : RingedTopos.{u, u, u} where
  C := Opens X.carrier
  J := Opens.grothendieckTopology X.carrier
  O := X.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism of topoi of a morphism of ringed spaces, given by `V ↦ f⁻¹ V`. -/
def morphismOfTopoi : MorphismOfTopoi (ringedTopos X).Topos (ringedTopos Y).Topos :=
  (DCAG.ZariskiSite.isMorphismOfSites_opensMap f.hom.base).morphismOfTopoi

/-- The map of sheaves of rings from `𝒪_Y` to the direct image of `𝒪_X` along the morphism of topoi
of `f`. -/
def toposStructureRingMap :
    structureSheafRing Y ⟶
      pushforwardRingSheaf.{u, u, u, u, u, u} (morphismOfTopoi f)
        (structureSheafRing X) :=
  RingedSpaceModuleAdjunction.structureSheafHom f ≫
    (restrictionRingIso (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier) (Opens.map f.hom.base)
      (structureSheafRing X)).inv

/-- The direct image of modules along the morphism of topoi of `f` is isomorphic to the direct image
along `f`. -/
def pushforwardModulesIso :
    DCAG.Sheaves.PushforwardEssentialImage.pushforwardModules.{u, u, u, u, u}
        (morphismOfTopoi f) (structureSheafRing X)
        (toposStructureRingMap f) ≅
      RingedSpaceModuleAdjunction.modulePushforward f := by
  refine Iso.trans (Functor.isoWhiskerRight
    (restrictionModuleIso (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier) (Opens.map f.hom.base)
      (structureSheafRing X))
    (SheafOfModules.restrictScalars (toposStructureRingMap f))) (eqToIso ?_)
  rfl

/-- If the continuous map of `f` is inducing, the direct image of sheaves of sets along the morphism
of topoi of `f` is fully faithful. -/
def fullyFaithfulPushforward (hf : Topology.IsInducing f.hom.base) :
    (morphismOfTopoi f).pushforward.FullyFaithful :=
  ClosedImmersionSheaves.sheafPushforwardFullyFaithful (C := Type u) hf

end DCAG.ToposBridge
