/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstantCoefficients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.MoreOnAlgebra.Perfect.Defs

/-!
# Sheaves of modules over the constant coefficient ring on a small étale site

Fix a coefficient ring `Λ` and a scheme `X` in a big étale site `B`. A sheaf of `Λ`-modules on
the small étale site of `X` carries an action of the *locally constant* `Λ`-valued functions,
not merely of the constant ones: the constant presheaf of rings sheafifies, and the module
action extends across that sheafification. This file builds the resulting sheaf of modules over
the constant coefficient ring sheaf, and the stalk of such a sheaf at a geometric point, as a
functor and degreewise on complexes.

The construction lifts the coefficients and the module sections into one universe containing
the site, leaving the scheme universe, the coefficient universe and the module universe
independent of each other. The map from the constant presheaf of rings to the sheafified one
is locally bijective, which is what lets `PresheafOfModules.sheafification` be applied to it.

The file closes with the structure of those stalks for a bounded complex of *constructible*
sheaves of modules which are flat over the constant coefficient ring sheaf. A constructible
sheaf is finite locally constant after inverse image to each stratum of a constructible
stratification of an affine open; a geometric point lands in one stratum, the stalk is unchanged
by passing to that stratum, and over the stratum the stalk is the finite value of the locally
constant sheaf. Flatness of the stalk over `Λ` comes from flatness of the stalk over the stalk
of the constant coefficient ring sheaf, which is `Λ` itself. A finite flat module over a
Noetherian ring is projective, so the stalk complex is a bounded complex of finite projective
modules, hence perfect.

## Main results

* `AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_commRingCat` — on any site, the
  sheafification equivalences of presheaves of commutative rings are exactly the locally
  bijective morphisms, in any universe of sections containing the site.

## Implementation notes

**The coefficient ring.**  The file is in three parts, by what each needs of `Λ`. The constant
coefficient ring sheaf and the sheaves of modules over it are formed for a *commutative* `Λ`:
they are the structure sheaf of the ringed site of Tag 03TR and its modules, and the structure
sheaf of an `AlgebraicGeometry.RingedSite` takes values in `CommRingCat`. The stalk of a sheaf
of `Λ`-modules, its finiteness for a stratumwise finite-type locally constant sheaf, and the
perfection criterion `AlgebraicGeometry.stalk_isPerfect_of_finite_projective` need only that `Λ`
be a ring, possibly noncommutative, and are stated that way: that is the generality the trace
material of Tag 03TX needs, where `Λ` is a finite ring such as the group ring `(ℤ/ℓⁿℤ)[G]` of a
finite group. Flatness returns to a commutative Noetherian `Λ` — Mathlib's `Module.Flat` is
available over a commutative ring, and `AlgebraicGeometry.SheafOfModules.IsFlat` is exactness of a
tensor product of sheaves of modules — so `AlgebraicGeometry.stalk_projective` and
`AlgebraicGeometry.stalk_isPerfect` are the commutative statements. The route to perfection that
avoids flatness, through local constancy with finite projective values, is
`AlgebraicGeometry.stalk_isPerfect_of_isConstructibleFlatModuleSheaf` and holds for a general
ring.

Correspondingly `AlgebraicGeometry.stalk_finite` takes stratumwise local constancy with
finitely generated values as its hypothesis rather than
`AlgebraicGeometry.IsConstructibleModuleSheaf`, which is the same condition but defined — as in
Tag 03RW part (3) — for a Noetherian commutative ring only; the two are definitionally equal
whenever both are available.

Sheafification of presheaves of commutative rings and of abelian groups in a universe of
sections larger than the site is provided by the lemmas
`AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat`,
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat`,
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat` and
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_commRingCat`. They are *lemmas*
rather than global instances: Mathlib's own instance for the small étale site covers only
coefficients in `Type u`-sized categories, and the étale cohomology files carry sheafification
as hypotheses. Here the four facts are installed as `local instance`s.

The module presheaf is built by hand from the composite
`F.obj ⋙ ModuleCat.uliftFunctor ⋙ ModuleCat.restrictScalars` rather than by a functor
construction, because the restriction of scalars is along the ring equivalence
`ULift.ringEquiv` and the resulting `PresheafOfModules` needs its `map_id` and `map_comp`
fields checked elementwise.

The stalk of a module sheaf is formed in the module universe `w`, which is unrelated to the
universe `u` of the schemes, so the colimit defining it is not a priori a `u`-small one. The
proof of `stalk_finite` observes that a nonzero object of `ModuleCat.{w} Λ` with `u`-indexed
coproducts forces `UnivLE.{u, w}`, and discharges the stalk of a zero module separately; this
is why no universe inequality appears in the statement.

## References

* [Stacks Project, Tag 03TR](https://stacks.math.columbia.edu/tag/03TR)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 04FN](https://stacks.math.columbia.edu/tag/04FN)
* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w r

namespace AlgebraicGeometry.SheafOfModules

/-- Sheafification equivalences of presheaves of commutative rings are exactly the locally
bijective morphisms, in every universe of sections containing the site. The companion of
`AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat`. -/
lemma wEqualsLocallyBijective_commRingCat.{z, u', v'}
    {C : Type u'} [Category.{v'} C] (J : GrothendieckTopology C)
    [UnivLE.{u', z}] [UnivLE.{v', z}] :
    J.WEqualsLocallyBijective CommRingCat.{z} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v', z, u', z + 1, z} J

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

/-! ### Fibres of constant sheaves and of inverse images

The three isomorphisms below are the general site-theoretic input to `stalk_finite`: the fibre
of a constant sheaf is its value, the fibre of an inverse image to a slice site is the fibre
of the original sheaf, and the fibre functor of a point transports along an isomorphism of
fibre functors through a continuous morphism of sites. -/

section

universe z uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}

/-- A continuous functor `G` of sites, together with an isomorphism between the fibre functor of
a point `q` of the target pulled back along `G` and the fibre functor of a point `p` of the
source, identifies ANY left adjoint of the direct image along `G`, followed by the fibre at `q`,
with the fibre at `p`. Both are left adjoints of the skyscraper functor at the relevant point, and
the isomorphism of fibre functors makes the two skyscraper functors agree.  The inverse image is
the case `L = G.sheafPullback A J K`. -/
public def sheafFiberIsoOfAdjOfFiberIso {D : Type uD} [Category.{vD} D]
    {K : GrothendieckTopology D} (p : J.Point.{z}) (q : K.Point.{z}) (G : C ⥤ D)
    [G.IsContinuous J K] (e : G ⋙ q.fiber ≅ p.fiber)
    {A : Type uA} [Category.{vA} A] [HasProducts.{z} A] [HasColimitsOfSize.{z, z} A]
    {L : Sheaf J A ⥤ Sheaf K A} (adj : L ⊣ G.sheafPushforwardContinuous A J K) :
    L ⋙ q.sheafFiber ≅ p.sheafFiber := by
  let ee := Functor.flipping.functor.mapIso
    (Functor.isoWhiskerRight (NatIso.op e.symm) (piConst (C := A)).flip)
  let e' : q.skyscraperSheafFunctor ⋙ G.sheafPushforwardContinuous A J K ≅
      p.skyscraperSheafFunctor := NatIso.ofComponents
    (fun M => (fullyFaithfulSheafToPresheaf J A).preimageIso (ee.app M))
    (by intro M N f; ext U; exact congrArg (fun k => k.app U) (ee.hom.naturality f))
  exact ((conjugateIsoEquiv (adj.comp q.skyscraperSheafAdjunction)
    p.skyscraperSheafAdjunction).symm e').symm

end

/-! ### The constant coefficient ring sheaf

The structure sheaf of a ringed site takes values in `CommRingCat`, so the constant coefficient
ring sheaf and the sheaves of modules over it are available for a commutative `Λ` only. Nothing
about the *stalks* of a sheaf of `Λ`-modules depends on that, and the stalk section below is
stated for a general, possibly noncommutative, coefficient ring. -/

/-! ### Stalks of sheaves of modules over a general coefficient ring

The coefficient ring is an arbitrary, possibly noncommutative, ring from here to the end of the
section: the stalk of a sheaf of `Λ`-modules at a geometric point, and the finiteness and
perfection statements about it, never multiply two scalars. This is the generality the trace
material needs, where `Λ` is a finite ring such as the group ring `(ℤ/ℓⁿℤ)[G]` of a finite
group. -/

/-! ### Flatness, projectivity and perfection of the stalks

Flatness of a stalk is measured against the constant coefficient ring sheaf of Tag 03TR, so
these results return to a commutative coefficient ring. -/

end AlgebraicGeometry

end

/-! ### Further declarations -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w r

end
