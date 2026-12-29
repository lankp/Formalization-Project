/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Depth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic

/-!
# An isomorphism criterion from depth and associated points

Let `f : F ⟶ G` be a map of quasi-coherent modules on a locally Noetherian scheme, with `F`
coherent. If at every point the induced map on stalks is an isomorphism, or else the stalk of
`F` has depth at least two and the point is not associated to `G`, then `f` is an isomorphism.

## Implementation notes

The stalk map is the morphism of additive groups induced by the map of sheaves of modules; its
source carries the canonical module structure over the local ring at the point. Both sides are
read on an affine open: the stalk is the localization of the module of sections, so the
hypothesis becomes the corresponding module-theoretic alternative at each prime, and
`bijective_of_bijective_localized_or_depth_two_and_notMem_associatedPrimes` applies. A map of
sheaves whose stalk maps are all bijective is an isomorphism.

## References

* [Stacks Project, Tag 0AVM](https://stacks.math.columbia.edu/tag/0AVM)
* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The map on stalks induced by a map of `𝒪_X`-modules, as a linear map over the local ring. -/
public noncomputable def schemeStalkLinearMap {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (X.presheaf.stalk x) (G.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) G.val x
    F.presheaf.stalk x →ₗ[X.presheaf.stalk x] G.presheaf.stalk x := by
  letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  letI : Module (X.presheaf.stalk x) (G.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) G.val x
  refine
    { toFun := ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf)
      map_add' := map_add _
      map_smul' := ?_ }
  intro a m
  obtain ⟨U, hxU, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let rW : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op r
  let sW : Γ(F, W) := F.presheaf.map (homOfLE inf_le_right).op s
  rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW r,
    ← F.presheaf.germ_res_apply (homOfLE inf_le_right) x hxW s]
  have hF : X.presheaf.germ W x hxW rW • F.presheaf.germ W x hxW sW =
      F.presheaf.germ W x hxW (rW • sW) :=
    (PresheafOfModules.germ_smul F.val x W hxW rW sW).symm
  rw [hF]
  have hnat (t : Γ(F, W)) :
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf)
          (F.presheaf.germ W x hxW t) =
        G.presheaf.germ W x hxW (f.app W t) := by
    simpa only [TopCat.Presheaf.stalkFunctor_obj, Scheme.Modules.mapPresheaf_app] using
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f.mapPresheaf t
  rw [hnat, f.app_smul]
  have hG : G.presheaf.germ W x hxW (rW • f.app W sW) =
      X.presheaf.germ W x hxW rW • G.presheaf.germ W x hxW (f.app W sW) :=
    PresheafOfModules.germ_smul G.val x W hxW rW (f.app W sW)
  rw [hG, hnat]
  have hr : X.presheaf.germ W x hxW rW = X.presheaf.germ U x hxU r := by
    dsimp [rW]
    exact X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW r
  rw [hr]
  rfl

/-- **The stalk map of an isomorphism of `𝒪_X`-modules, as a linear equivalence** over the local
ring at the point. The stalk functor is a functor, so it takes the isomorphism to an isomorphism
of abelian groups, which is a bijection; `AlgebraicGeometry.schemeStalkLinearMap` supplies the
linearity. -/
public noncomputable def schemeStalkLinearEquiv {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (x : X) :
    F.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] G.presheaf.stalk x :=
  haveI : IsIso e.hom.mapPresheaf := by
    change IsIso ((Scheme.Modules.toPresheaf X).map e.hom)
    infer_instance
  LinearEquiv.ofBijective (schemeStalkLinearMap e.hom x)
    (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom.mapPresheaf))

end AlgebraicGeometry
