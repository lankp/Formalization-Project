/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/DualStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.Reflexive.DualMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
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
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-!
# The dual of a module of finite presentation is reflexive

Let `X` be an integral locally Noetherian scheme and let `F` be an `𝒪_X`-module.  If `F`, its
dual `F^∨` and its reflexive hull `F^∨∨` are all of finite presentation, then `F^∨` is
reflexive.  This is the instance at `𝒢 = 𝒪_X` of [Stacks, Tag
0AY4](https://stacks.math.columbia.edu/tag/0AY4), which is the input that the reflexive-hull
adjunction of [Stacks, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH) needs.

Consequently the adjunction of Tag 0EBH follows from the *single* remaining assumption that the
dual of a coherent module is coherent, which is Tag 01Y2 at `𝒢 = 𝒪_X`: that is
`reflexiveHullAdjunctionOfCoherentDual`, where `reflexiveHullAdjunctionOfDual` of
`StacksFrontier/AlgebraicGeometry/ReflexiveHull/Adjunction.lean` still needed two.

## Method

Reflexivity is `IsIso (toDoubleDual (dualSheaf F))`, and `isIso_of_bijective_stalkHom` reduces
it to bijectivity of the map of stalks at every point.  The canonical map of a dual module is
always a split monomorphism (`toDoubleDual_dualMap_comp`), so the stalk map `s` is injective and
its retraction `r` is surjective; what has to be shown is that `r` is injective.  That follows
from a *counting* argument rather than from any compatibility of the stalk maps with the
algebraic evaluation map: Tag 01CP (`dualStalkEquiv`) identifies the stalks of `F^∨`, `F^∨∨` and
`F^∨∨∨` with the iterated `𝒪_{X,x}`-duals of `M = F_x`, Tag 0AV3
(`isReflexive_linearMap`) says that `Hom(M, 𝒪_{X,x})` is a reflexive module over the Noetherian
domain `𝒪_{X,x}`, and therefore the stalk of `F^∨∨∨` is *abstractly* isomorphic to the stalk of
`F^∨`.  Composing `r` with such an isomorphism gives a surjective endomorphism of a Noetherian
module, which is injective.

This is why the finite-presentation hypotheses on `F^∨` and `F^∨∨` are present: Tag 01CP
computes the stalk of `SheafHom(G, 𝒪_X)` only for `G` of finite presentation, and the argument
applies it at `G = F`, `G = F^∨` and `G = F^∨∨`.  They are hypotheses rather than consequences
because the library has no route to coherence, or finite presentation, of a dual.  That is *not*
for want of Tag 01XZ, which is proved: coherence of `𝒪_X` on a locally Noetherian scheme is
`DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent`, and the equivalence of
coherence with finite presentation is `coherent_tfae`, both in
`library/SchemeTheory/CohomologyOfSchemes/CoherenceCriteria/Basic.lean`.  The other input is the
*first*
assertion of Tag 01CQ, that the dual of a module of finite presentation is locally the kernel of
a morphism between finite direct sums of copies of `𝒪_X`;
`StacksFrontier/AlgebraicGeometry/ReflexiveHull/CoherentDual.lean` carries that assertion as the
hypothesis `HasLocalKernelPresentationDual`, and
`DCAG.AlgebraicGeometry.ReflexiveModules.hasLocalKernelPresentationDual` proves it
unconditionally for every scheme, so the hypotheses of this file are met by every coherent
module on an integral locally Noetherian scheme.

## Main definitions

* `oneGerm X x` and `unitStalkEquiv X x`: the germ of the unit section of `𝒪_X` as an element of
  the stalk of `𝒪_X` *as a module over itself*, and the resulting identification of that stalk
  with the local ring.
* `stalkHom f x`: the map of stalks induced by a morphism of `𝒪_X`-modules, as an
  `𝒪_{X,x}`-linear map.

`dualSheafHom F`, the dual `F^∨` packaged as a `SheafHom` of Tag 01CO, and `dualStalkEquiv F x`,
Tag 01CP for the dual, are taken from
`library/SchemeTheory/Divisors/Reflexive/ExtensionChain/StalkCriterion.lean`; the proofs below
use them at `F`, `F^∨` and `F^∨∨`.

## Main results

* `isIso_of_bijective_stalkHom`: a morphism of `𝒪_X`-modules whose maps of stalks are all
  bijective is an isomorphism.

## Implementation notes

`stalkHom f x` is `DCAG.SheafOfModules.SheafHomStalk.stalkLinearMap` at the slice site over
`⊤`; the point of the abbreviation is that a *global* morphism can be fed to it, and that the
resulting linear maps compose (`stalkHom_comp`).  Its underlying function is the one Mathlib's
stalk functor on abelian sheaves produces (`stalkFunctor_map_apply`), which is what connects it
to the stalkwise criterion `ExtensionByZeroModules.isIso_of_stalk_isIso`.

`unitStalkEquiv` is proved from scratch rather than transported from
`DCAG.SheafOfModules.unitStalkLinearEquiv`: the latter is stated for the module structure on
the stalk built in Tag 01CB, which is equal to but not syntactically Mathlib's, and the
transport costs more than the thirty lines of germ chase it would save.

The tag of Tag 0AY4 is withheld.  Tag 0AY4 asserts that `SheafHom(ℱ, 𝒢)` is reflexive for
coherent `ℱ` and coherent reflexive `𝒢`, with no finite-presentation hypothesis on the dual; the
statement proved here is its `𝒢 = 𝒪_X` instance with those hypotheses added.

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 0AV3](https://stacks.math.columbia.edu/tag/0AV3)
* [Stacks Project, Tag 0AY4](https://stacks.math.columbia.edu/tag/0AY4)
* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : Scheme.{u}}

/-! ### The stalk of the structure sheaf as a module over itself -/

/-- The germ at `x` of a local function, at the `ringStalk` spelling of the local ring. -/
public noncomputable abbrev ringGermAt (X : Scheme.{u}) (W : X.Opens) (x : X) (hxW : x ∈ W)
    (a : Γ(X, W)) : ringStalk X.sheaf x :=
  TopCat.Presheaf.germ X.sheaf.obj W x hxW a

/-! ### Stalks of a morphism of modules -/

/-- The map of stalks at `x` induced by a morphism of `𝒪_X`-modules, as an `𝒪_{X,x}`-linear
map.  This is `stalkLinearMap` at the slice site over `⊤`. -/
public noncomputable def stalkHom {F G : X.Modules} (f : F ⟶ G) (x : X) :
    modStalk F x →ₗ[ringStalk X.sheaf x] modStalk G x :=
  stalkLinearMap (f.over ⊤) (Opens.mem_top x)

/-- The defining germ formula for `stalkHom`. -/
public theorem stalkHom_germAt {F G : X.Modules} (f : F ⟶ G) (x : X) (W : X.Opens)
    (hxW : x ∈ W) (t : Γ(F, W)) :
    stalkHom f x (germAt F W x hxW t) =
      germAt G W x hxW (Scheme.Modules.Hom.app f W t) :=
  stalkMap_germ (f.over ⊤) (Opens.mem_top x) (le_top (a := W)) hxW t

/-- `stalkHom f x` is the map that Mathlib's stalk functor on abelian sheaves produces, with its
`𝒪_{X,x}`-linearity recorded. -/
public theorem stalkFunctor_map_apply {F G : X.Modules} (f : F ⟶ G) (x : X)
    (m : modStalk F x) :
    (TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        ((ExtensionByZeroModules.toAb (structureSheaf X.sheaf)).map f) m = stalkHom f x m := by
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  refine Eq.trans ?_ (stalkHom_germAt f x W hxW t).symm
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply (C := Ab.{u}) W x hxW
    ((ExtensionByZeroModules.toAb (structureSheaf X.sheaf)).map f) t

/-- **A morphism of `𝒪_X`-modules which is bijective on every stalk is an isomorphism.** -/
public theorem isIso_of_bijective_stalkHom {F G : X.Modules} (f : F ⟶ G)
    (h : ∀ x : X, Function.Bijective (stalkHom f x)) : IsIso f := by
  refine ExtensionByZeroModules.isIso_of_stalk_isIso (structureSheaf X.sheaf) f fun x => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab => (h x).1 ?_, fun m => ?_⟩
  · exact ((stalkFunctor_map_apply f x a).symm.trans hab).trans
      (stalkFunctor_map_apply f x b)
  · obtain ⟨a, ha⟩ := (h x).2 m
    exact ⟨a, (stalkFunctor_map_apply f x a).trans ha⟩

end DCAG.AlgebraicGeometry.ReflexiveModules

end
