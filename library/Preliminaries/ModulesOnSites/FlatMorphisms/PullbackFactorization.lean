/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
FactorizationThroughAnAuxiliaryTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; shorter proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute

/-!
# The pull-back as an inverse image and an extension of scalars

Let `f : X ⟶ Y` be a morphism of ringed sites, and let `X'` be the site of `X` with the sheaf of
rings `f⁻¹ O_Y`. Then `f` is the composite of `h : X ⟶ X'` and `g : X' ⟶ Y`. So `f^*` is the inverse
image `g^*`, followed by the extension of scalars `h^*` along `f⁻¹ O_Y ⟶ O_X`.

## Main definitions

* `DCAG.PullbackFactorization.auxTopos`, `DCAG.PullbackFactorization.auxHomG`,
  `DCAG.PullbackFactorization.auxHomH`: the ringed site `X'` and the morphisms `g` and `h`.
* `DCAG.PullbackFactorization.pullbackFactorIso`: the isomorphism `h^* g^* ≅ f^*`.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.PullbackFactorization

attribute [local instance] SheafOfModules.isRightAdjoint_sheafPushforwardContinuous_commRingCat

variable {X Y : RingedTopos.{u, u, u}} (f : RingedToposSiteHom X Y)

/-- The sheaf of rings `f⁻¹ O_Y` on `X`. -/
abbrev invRing : Sheaf X.J CommRingCat.{u} :=
  (f.u.sheafPullback CommRingCat.{u} Y.J X.J).obj Y.O

/-- The ringed site `X'`: the site of `X` with the sheaf of rings `f⁻¹ O_Y`. -/
abbrev auxTopos : RingedTopos.{u, u, u} where
  C := X.C
  J := X.J
  O := invRing f

/-- The morphism `g : X' ⟶ Y`. -/
def auxHomG : RingedToposSiteHom (auxTopos f) Y where
  u := f.u
  isContinuous := f.isContinuous
  fSharp := (f.u.sheafAdjunctionContinuous CommRingCat.{u} Y.J X.J).unit.app Y.O

/-- The morphism `h : X ⟶ X'`. -/
def auxHomH : RingedToposSiteHom X (auxTopos f) where
  u := 𝟭 X.C
  fSharp :=
    ((f.u.sheafAdjunctionContinuous CommRingCat.{u} Y.J X.J).homEquiv Y.O X.O).symm f.fSharp

/-- The structure map of `f` is the composite of those of `g` and `h`. -/
theorem fSharp_comp : (auxHomG f).fSharp ≫
    (f.u.sheafPushforwardContinuous CommRingCat.{u} Y.J X.J).map (auxHomH f).fSharp = f.fSharp :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The structure map of `f` is the composite of those of `g` and `h`, for sheaves of rings that are
not necessarily commutative. -/
theorem fSharpRing_comp : (auxHomG f).fSharpRing ≫
    (f.u.sheafPushforwardContinuous RingCat.{u} Y.J X.J).map (auxHomH f).fSharpRing =
      f.fSharpRing := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
  exact congrArg (fun t : Y.O ⟶ _ ↦ (forget₂ CommRingCat.{u} RingCat.{u}).map (t.hom.app U))
    (fSharp_comp f)

/-- The isomorphism `g_* h_* ≅ f_*`. -/
def pushforwardFactorIso :
    (auxHomH f).pushforwardTopos ⋙ (auxHomG f).pushforwardTopos ≅ f.pushforwardTopos :=
  have : ((auxHomG f).u ⋙ (auxHomH f).u).IsContinuous Y.J X.J :=
    Functor.isContinuous_comp f.u (𝟭 X.C) Y.J X.J X.J
  _root_.SheafOfModules.pushforwardComp (auxHomG f).fSharpRing (auxHomH f).fSharpRing ≪≫
    _root_.SheafOfModules.pushforwardCongr (fSharpRing_comp f)

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `h^* g^* ≅ f^*`. -/
def pullbackFactorIso :
    (auxHomG f).pullbackTopos ⋙ (auxHomH f).pullbackTopos ≅ f.pullbackTopos :=
  Adjunction.leftAdjointUniq
    (((auxHomG f).pullbackPushforwardAdjunctionTopos.comp
      (auxHomH f).pullbackPushforwardAdjunctionTopos).ofNatIsoRight (pushforwardFactorIso f))
    f.pullbackPushforwardAdjunctionTopos

end DCAG.PullbackFactorization

end
