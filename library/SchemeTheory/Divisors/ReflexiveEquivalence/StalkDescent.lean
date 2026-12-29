/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ReflexiveEquivalence/StalkDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.CoherentPullback.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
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
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# Reflexivity is a condition on the stalks, and it descends from an open subscheme

Let `X` be a scheme and `F` an `𝒪_X`-module of finite presentation whose dual is also of finite
presentation — on a locally Noetherian scheme that is automatic for a coherent `F`, by
`DCAG.AlgebraicGeometry.ReflexiveModules.isFinitePresentation_dualSheaf`.  The canonical map
`j : F ⟶ F^∨∨` is then an isomorphism exactly when every stalk `F_x` is a reflexive
`𝒪_{X,x}`-module.

`SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion` proves one direction
of this, namely [Stacks, Tag 0AY3] (1) ⇒ (2), by identifying the stalk of `j` with the algebraic
evaluation map `F_x ⟶ (F_x)^∨∨`; that identification is
`dualStalkEquiv_eq_dualStalkEquiv_toDoubleDual`.  This file proves the converse, (2) ⇒ (1).  The
identification is an equality of two maps into the same module, so it exhibits the stalk of `j`
as the algebraic evaluation map *conjugated by two isomorphisms* — `doubleDualStalkEquiv` is
that conjugator and `doubleDualStalkEquiv_stalkMapOfHom` is the equation — and bijectivity
therefore transfers in both directions.  Globalizing from stalks to the sheaf is
`isIso_of_forall_isIso_stalkMapOfHom`.

The second half of the file is the descent statement this converse was wanted for.  If `F|_U` is
reflexive then the stalks of `F` at the points of `U` are reflexive, so the restriction of `j`
to `U` is an isomorphism (`isIso_restrict_toDoubleDual`); if in addition `F` and `F^∨∨` both
have depth at least two at every point outside `U`, then both are recovered from their
restrictions by Hartogs extension
(`AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two`, which is
[Stacks, Tag 0E9I]), and `j` itself is an isomorphism.  That is
`isReflexive_of_isReflexive_restrict`, the step through which the extension of coherent
reflexive modules across a depth-two complement reduces to the situation over `U`.

Its two depth hypotheses are not an extra burden on the caller.  `two_le_depth_dualSheaf_stalk`
derives depth two for `F^∨` from depth two for `𝒪_X` alone, by reading the stalk of `F^∨` as the
linear dual of the stalk of `F` ([Stacks, Tag 01CP]) and applying the algebraic
`one_le_depth_and_two_le_depth_linearMap`; applied twice this is
`two_le_depth_doubleDual_stalk`, and `isReflexive_doubleDual_of_isReflexive_restrict` is the
resulting unconditional statement: *the reflexive hull of a coherent module whose restriction to
`U` is reflexive is reflexive, as soon as `𝒪_X` has depth two outside `U`*.  So the general
internal-hom depth statement of [Stacks, Tag 0EBC] is **not needed** for this route — only its
dual case, which `dualStalkEquiv` already supplies.

Passing from a stalk of `F|_U` to a stalk of `F` changes the base ring, from `𝒪_{U,u}` to
`𝒪_{X,u}`, so the comparison is *semilinear* over the stalk map of the open immersion; that is
`restrictStalkSemilinearEquiv`, and the transport of reflexivity across it is
`isReflexive_of_semilinearEquiv`.

## Main definitions

* `doubleDualStalkEquiv F x` — the stalk `(F^∨∨)_x` as the double dual of the stalk `F_x`.
* `stalkLinearMapOfHom f x`, `stalkLinearEquivOfIso e x` — the map, respectively the
  equivalence, induced on stalks by a morphism, respectively an isomorphism, of modules on a
  scheme, as a linear map over the local ring.
* `restrictStalkHom j F w` — the comparison `(F|_W)_w ⟶ F_{j w}` of stalks along an open
  immersion, and `restrictStalkSemilinearEquiv` the same map as a semilinear equivalence over
  `openImmersionStalkRingEquiv`.  The ring equivalence is named for the open immersion, not for
  the restriction, so that it is not confused with `LocallyFreeRank.restrictStalkRingEquiv`
  ([Stacks, Tag 01C9]), which compares the stalk of a restricted sheaf of rings on a ringed
  space with the stalk of the sheaf itself and is a different map.

## Implementation notes

**No `@[stacks 0AY3]` attribute is placed.** Tag 0AY3 is a three-way equivalence of conditions
on a coherent module over an integral locally Noetherian scheme; what is proved here is the
single implication (2) ⇒ (1), with (3) absent, so an attribute would make the dashboard read
the whole equivalence as formalized.  The same applies to 0AVU, whose three pieces are discussed
in `library/SchemeTheory/Divisors/Reflexive/DoubleDual.lean`, and to 01Y2, whose
tensor-product clause is not proved here.

`isReflexive_of_semilinearEquiv` takes its two `RingHomInvPair` arguments as instance
hypotheses rather than finding them: `RingHomInvPair.of_ringEquiv` is deliberately *not* an
instance in Mathlib (it would loop), so the semilinear binder cannot even be elaborated without
them and they have to be supplied at each use site.

`isIso_of_forall_isIso_stalkMapOfHom` reflects along `Scheme.Modules.toPresheaf`, not along
`SheafOfModules.toSheaf`.  `Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` and
carries its own category instance, so the `ReflectsIsomorphisms` instance Mathlib states for
`SheafOfModules.toSheaf` is not found at the `X.Modules` spelling, whereas the one Mathlib
states for `Scheme.Modules.toPresheaf` is.  The sheaf morphism the stalkwise criterion needs is
therefore assembled by hand from the underlying morphism of presheaves.

Two declarations here are public versions of computations this library already carries, in
each case only as `private` lemmas that nothing outside their own file can use.
`restrictStalkHom_smul` and `stalkMapOfHom_smul` are `restrictStalkMap_smul` and
`stalkMap_smul` of `library/SchemeTheory/MorphismsOfSchemes/Flat/QuasicoherentCriteria.lean`
and of `library/SchemeTheory/MoreOnMorphisms/FlatLocus.lean` — two private
copies each — and both groups should be consolidated onto the public one here.  The depth
invariance this file used to restate is `Module.depth_eq_depth_of_linearEquiv` of
`library/Preliminaries/CommutativeAlgebra/Depth/Defs/Defs.lean`, the module that defines
`Module.depth`, and is
used from there.

`stalkLinearMapOfHom` is the `Scheme.Modules` map; the deeply namespaced definition of the same
short name in `library/Preliminaries/SheavesOnSpaces/Sheafify/ModuleStalkTensor.lean` is the
corresponding construction for presheaves of modules on a space and is a different statement.

## References

* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 01Y2](https://stacks.math.columbia.edu/tag/01Y2)
* [Stacks Project, Tag 0E9I](https://stacks.math.columbia.edu/tag/0E9I)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveEquivalence

variable {X : Scheme.{u}}

/-! ### Stalks of a restricted module -/

/-- The comparison `(F|_W)_w ⟶ F_{j w}` of stalks along an open immersion `j : W ⟶ X`. -/
public noncomputable def restrictStalkHom {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) :
    (F.restrict j).presheaf.stalk w ⟶ F.presheaf.stalk (j w) :=
  (Scheme.Modules.restrictStalkNatIso j w).hom.app F

/-- The comparison of stalks along an open immersion is semilinear over the stalk map of that
immersion. -/
public theorem restrictStalkHom_smul {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) (a : X.presheaf.stalk (j w))
    (m : (F.restrict j).presheaf.stalk w) :
    restrictStalkHom j F w ((j.stalkMap w).hom a • m) = a • restrictStalkHom j F w m := by
  let G := F.restrict j
  obtain ⟨V, hV, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨T, hT, t, rfl⟩ := G.presheaf.exists_germ_eq m
  let T' : W.Opens := T ⊓ j ⁻¹ᵁ V
  have hT' : w ∈ T' := ⟨hT, hV⟩
  let r' : Γ(W, T') := W.presheaf.map (homOfLE inf_le_right).op (j.app V r)
  let t' : Γ(G, T') := G.presheaf.map (homOfLE inf_le_left).op t
  let J : X.Opens := j ''ᵁ T'
  have hJ : j w ∈ J := ⟨w, hT', rfl⟩
  have hJV : J ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  let rJ : Γ(X, J) := X.presheaf.map (homOfLE hJV).op r
  have hr : (j.stalkMap w).hom (X.presheaf.germ V (j w) hV r) =
      W.presheaf.germ T' w hT' r' := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact (W.presheaf.germ_res_apply (homOfLE inf_le_right) w hT' (j.app V r)).symm
  have hm : G.presheaf.germ T w hT t = G.presheaf.germ T' w hT' t' :=
    (G.presheaf.germ_res_apply (homOfLE inf_le_left) w hT' t).symm
  have hrJ : X.presheaf.germ V (j w) hV r = X.presheaf.germ J (j w) hJ rJ :=
    (X.presheaf.germ_res_apply (homOfLE hJV) (j w) hJ r).symm
  have hscalar : (j.appIso T').inv r' = rJ :=
    congrArg (fun z : Γ(X, V) ⟶ Γ(X, J) => z r)
      (Scheme.Hom.appLE_appIso_inv j (inf_le_right : T' ≤ j ⁻¹ᵁ V))
  let eT : Γ(G, T') ≅ Γ(F, J) := F.restrictAppIso j T'
  let tF : Γ(F, J) := eT.hom t'
  have hsection : eT.hom (r' • t') = rJ • tF := by
    rw [← hscalar]
    exact Scheme.Modules.smul_restrictAppIso_hom_apply j F T' r' t'
  rw [hr, hm, hrJ]
  calc
    _ = restrictStalkHom j F w (G.presheaf.germ T' w hT' (r' • t')) :=
      congrArg (restrictStalkHom j F w)
        (PresheafOfModules.germ_smul G.val w T' hT' r' t').symm
    _ = F.presheaf.germ J (j w) hJ (eT.hom (r' • t')) :=
      congrArg (fun z : Γ(G, T') ⟶ F.presheaf.stalk (j w) => z (r' • t'))
        (Scheme.Modules.germ_restrictStalkNatIso_hom_app j w F hT')
    _ = F.presheaf.germ J (j w) hJ (rJ • tF) := by rw [hsection]
    _ = X.presheaf.germ J (j w) hJ rJ • F.presheaf.germ J (j w) hJ tF :=
      PresheafOfModules.germ_smul F.val (j w) J hJ rJ tF
    _ = _ :=
      congrArg (fun z => X.presheaf.germ J (j w) hJ rJ • z)
        (congrArg (fun z : Γ(G, T') ⟶ F.presheaf.stalk (j w) => z t')
          (Scheme.Modules.germ_restrictStalkNatIso_hom_app j w F hT')).symm

end DCAG.AlgebraicGeometry.ReflexiveEquivalence

end
