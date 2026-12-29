/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposModulesPullbackTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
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
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The two pullbacks of sheaves of modules along a morphism of ringed sites agree

A morphism of ringed sites `f : X ⟶ Y` of Stacks 03AD part (2) gives rise to two morphisms of
ringed topoi, and Stacks 03D6 attaches a pushforward and a pullback of sheaves of modules to
each of them:

* `AlgebraicGeometry.RingedSite.Hom.ringedToposHom` records the geometric morphism as an
  adjoint pair of functors between the topoi, and
  `DCAG.Sheaves.RingedToposModules.pushforwardModules` transports the module structure along
  the direct image `f_*` of sheaves of sets;
* `AlgebraicGeometry.RingedSite.Hom.toRingedToposSiteHom` keeps the presentation by the functor
  `u` of the underlying sites, and `AlgebraicGeometry.RingedToposSiteHom.pushforwardTopos` is
  Mathlib's `SheafOfModules.pushforward` along `u`, which restricts scalars with no transport.

The derived development — the derived pullback of Stacks 06YY and everything above it — is
stated over the second; the Stacks 03D1/03D2/03D3 development of the module structures, and
with it the localization squares, over the first. This file identifies the two, first on the
pushforward and then, by uniqueness of left adjoints, on the pullback.

Both pushforwards have the same underlying sheaf of sets, namely the direct image `f_*` of the
underlying sheaf of sets of the module, and the identification is the identity there; what has
to be checked is that the transported addition and scalar action agree with the restricted
ones. Both checks reduce, on sections over an object `Z` of the target site, to the fact that
the composite of `f_*` with the sections functor at `Z` *is* the sections functor at `u(Z)`:
that is `AlgebraicGeometry.RingedSite.Hom.sectionsComparison`, and `app_moduleAddObj` and
`app_moduleSMulObj` below read the transported operations through it.

## Main definitions

* `CategoryTheory.Sheaf.app_moduleAddObj` and `CategoryTheory.Sheaf.app_moduleSMulObj`: an
  operation transported along a functor to types which maps to a sections functor is the
  original operation on sections.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (G : SheafOfModules.{w} R)
  {P : Sheaf J (Type w) ⥤ Type w} [Limits.PreservesFiniteProducts P] {W : Cᵒᵖ}
  (θ : P ⟶ Sheaf.sectionsFunctor J W)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Addition transported along a functor `P` to types, read through a transformation from `P`
to the sections functor at `W`, is the addition of the sections over `W`. -/
theorem app_moduleAddObj (x y : P.obj (Sheaf.moduleSheaf R G)) :
    θ.app _ (Sheaf.moduleAddObj R G P x y) = θ.app _ x + θ.app _ y :=
  (Sheaf.moduleAddObj_naturality R G θ x y).trans
    (Sheaf.sectionsFunctor_map_moduleAddHom R G W _ _)

/-- Scalar multiplication transported along a functor `P` to types, read through a
transformation from `P` to the sections functor at `W`, is the scalar multiplication of the
sections over `W`. -/
theorem app_moduleSMulObj (r : P.obj (Sheaf.ringSheaf R))
    (x : P.obj (Sheaf.moduleSheaf R G)) :
    θ.app _ (Sheaf.moduleSMulObj R G P r x) = θ.app _ r • θ.app _ x :=
  (Sheaf.moduleSMulObj_naturality R G θ r x).trans
    (Sheaf.sectionsFunctor_map_moduleSMulHom R G W _ _)

end CategoryTheory.Sheaf

end
