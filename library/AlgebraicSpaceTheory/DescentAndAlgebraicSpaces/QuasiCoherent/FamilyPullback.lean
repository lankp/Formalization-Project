/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/FamilyPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of quasi-coherent descent data along a morphism of families

Let `𝒰 = {U i ⟶ U}` and `𝒱 = {V j ⟶ V}` be families of morphisms of algebraic spaces with
fixed target and let `Φ = (g, s₀, h₀) : 𝒰 ⟶ 𝒱` be a morphism of such families in the sense of
Stacks 00VT, that is a morphism `g : U ⟶ V` of the targets, a map `s₀` of index sets and
morphisms `h₀ i : U i ⟶ V (s₀ i)` over `g`.  A descent datum `(F j, φ j j')` for quasi-coherent
modules relative to `𝒱` pulls back to the descent datum `((h₀ i)^*F (s₀ i), (h₀ i × h₀ i')^*φ)`
relative to `𝒰`, functorially in the datum, and two morphisms of families with the same `g`
give naturally isomorphic pullbacks.  This is Stacks 04W4.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.familyPairMap` is the morphism
  `U i ×_U U i' ⟶ V (s₀ i) ×_V V (s₀' i')` of pairwise fibre products induced by two morphisms
  of families, and
  `AlgebraicGeometry.Space.QuasiCoherentDescent.comparisonPairMap` the morphism
  `U i ⟶ V (s₀ i) ×_V V (s₀' i)` induced by two morphisms of families over the same `g`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_naturality` and
  `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionOn_naturality`: the comparison of
  iterated inverse images, and a pairwise isomorphism read on a test space, are natural in the
  module and in the descent datum.

## Implementation notes

The morphism of families is `CategoryTheory.PreZeroHypercover.HomOver` of Stacks 00VT (1), and
a family of morphisms with fixed target is Mathlib's `CategoryTheory.PreZeroHypercover`, whose
fields are exactly the family `(Y i ⟶ X)` that
`AlgebraicGeometry.Space.QuasiCoherentDescent.DescentDatum` is indexed by.

Everything below is unconditional.  Two inputs are used, and both are theorems of this
development: `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`, the associativity coherence
of the comparison of inverse images of Stacks 03LU, which enters through
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionOn_pullbackTransition`, and
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite`, which
is Stacks 03GA for an arbitrary morphism of algebraic spaces and which enters through the
quasi-coherence field of the pulled-back datum.

The source's notation `(g_i × g_{i'})^*φ` is read here as: pull `φ` back along the induced
morphism `familyPairMap` of pairwise fibre products, and transport through the comparisons of
iterated inverse images on either side.  Equivalently, by
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionOn_pullbackTransition`, it is the
pairwise isomorphism of the original datum read on `U i ×_U U i'` along the two composites with
the `h₀`.

Part (3) is proved by two applications of the cocycle condition of the original datum on the
test space `U i ×_U U i'`, which carries four morphisms to members of `𝒱` — the two `h₀` of
each of the two morphisms of families, composed with the two projections.  The morphism
`familyPairMap` is therefore defined for a *pair* of morphisms of families, so that the mixed
fibre product `V (s₀ i) ×_V V (s₀' i')` needed there is an instance of it.

Part (3) is recorded as the family of component isomorphisms `pullbackCompare` together with
the two compatibilities that make it an isomorphism of descent data natural in the datum, and
not as an `Iso` in `AlgebraicGeometry.Space.QuasiCoherentDescent.DescentDatum.category`.  The
reason is `pullbackCompare` itself, and not the spelling of the field.

The compatibility field of a
`AlgebraicGeometry.Space.QuasiCoherentDescent.DescentDatum.Hom` out of `pullbackDatum` does ask
the kernel to reconcile `(pullbackDatum ...).F i` with `(modulePullback (h₀ i)).obj (D.F (s₀ i))`,
and those are definitionally equal by `pullbackDatum_F`.  That reconciliation is cheap:
`pullbackHom` below is a bare structure instance carrying exactly the same obligation, with its
below is a bare structure instance carrying exactly the same obligation, with its `naturality` field
discharged by `pullbackTransition_naturality` stated in the unfolded spelling, and the kernel closes
it in milliseconds.  So neither the mixed spelling nor the inverse-image functor is the obstruction.

What differs is the morphism in the `app` field.  `pullbackHom` supplies
`(modulePullback (h₀ i)).map (a.app (s₀ i))`, and every residual obligation is congruence on
syntactically identical subterms.  `pullbackCompare` instead comes from `comparisonPairMap`, which
is an `AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct ... |>.lift`, and whose reduct is
`CategoryTheory.Limits.getLimitCone`.  The elaborator declines to unfold that — it is not exposed —
so elaboration stays fast, but the kernel has no such protection and descends into the fibre-product
construction on the big fppf site.  Parameterising the statement does not help, because the
obligation is the closing `exact`, not the shape of the binders; and `rw` cannot replace it, since
there is no syntactic match.  Parts (1) and (2) contain `familyPairMap`, which is also a `lift`, and
check fine precisely because no obligation there needs the kernel to look inside it.

The three statements below carry exactly the data of the isomorphism of part (3) and never ask the
kernel to enter a `lift`.

The module universe is the universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullback` exists only there.

## References

* [Stacks Project, Tag 04W4](https://stacks.math.columbia.edu/tag/04W4)
* [Stacks Project, Tag 00VT](https://stacks.math.columbia.edu/tag/00VT)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v v'

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Naturality

/-- The comparison of an inverse image with an iterated inverse image along a factorization is
natural in the module. -/
theorem pullbackComparison_naturality {A P T : AlgebraicSpaces B S hS} (w : T ⟶ P) (p : P ⟶ A)
    (x : T ⟶ A) (hx : w ≫ p = x) {M N : Modules.{u, u} B S hS A.1 A.2} (a : M ⟶ N) :
    (modulePullback B S hS x).map a ≫ (pullbackComparison B S hS w p x hx N).hom =
      (pullbackComparison B S hS w p x hx M).hom ≫
        (modulePullback B S hS w).map ((modulePullback B S hS p).map a) := by
  subst hx
  simp only [pullbackComparison_rfl, Iso.symm_hom, Iso.app_inv]
  exact (modulePullbackCompIso B S hS w p).inv.naturality a

/-- The inverse of the comparison of an inverse image with an iterated inverse image along a
factorization is natural in the module. -/
theorem pullbackComparison_inv_naturality {A P T : AlgebraicSpaces B S hS} (w : T ⟶ P)
    (p : P ⟶ A) (x : T ⟶ A) (hx : w ≫ p = x) {M N : Modules.{u, u} B S hS A.1 A.2} (a : M ⟶ N) :
    (modulePullback B S hS w).map ((modulePullback B S hS p).map a) ≫
        (pullbackComparison B S hS w p x hx N).inv =
      (pullbackComparison B S hS w p x hx M).inv ≫ (modulePullback B S hS x).map a := by
  rw [Iso.comp_inv_eq, Category.assoc, pullbackComparison_naturality B S hS w p x hx a,
    Iso.inv_hom_id_assoc]

end Naturality

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
