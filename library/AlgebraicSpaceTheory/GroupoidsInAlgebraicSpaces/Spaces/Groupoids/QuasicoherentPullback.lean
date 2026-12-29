/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.Reindexing
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.NamedFlattening
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Preliminaries.Tags.StacksAttribute

/-!
# Inverse image of a quasi-coherent module along a morphism of groupoids in algebraic spaces

Let `f : (U, R, s, t, c) ⟶ (U', R', s', t', c')` be a morphism of groupoids in algebraic spaces
over an algebraic space `A`.  A quasi-coherent module on the target groupoid is a quasi-coherent
`𝒪_{U'}`-module `ℱ` together with a transition morphism `α : t'^*ℱ ⟶ s'^*ℱ` satisfying a cocycle
condition on the space of composable pairs of arrows and a unit condition along the unit arrow.
Its inverse image along `f` is the pair `(f^*ℱ, f^*α)`, where `f^*α` reindexes `α` along the map
`R ⟶ R'` on arrows and reads the result through the two squares of `f` and the comparisons of
iterated inverse images of Stacks 03LU.

The content of the assertion that `(ℱ, α) ↦ (f^*ℱ, f^*α)` is a functor is that `f^*α` again
satisfies the two conditions.  Both are proved here, the unit condition from the unit condition
for `α` reindexed along the map `f` induces on the unit arrow, and the cocycle condition from
the cocycle condition for `α` reindexed along the map `f` induces on the spaces of composable
pairs of arrows.  Compatibility of `f^*α` with morphisms of modules is proved as well, so the
inverse image is available both on objects and on morphisms; see "What is not proved" for what
keeps the three from being assembled into a functor here.

## Main definitions

* `AlgebraicGeometry.Space.groupoidReindexTransport` is the reindexing of a transition morphism
  along the map on arrows, read between the two squares of the morphism of groupoids, and
  `AlgebraicGeometry.Space.groupoidModulePullbackTransition` is its unflattening, the transition
  morphism `f^*α` of the inverse image.

## What is not proved

The inverse image is not assembled into a functor
`QCoh(U', R', s', t', c') ⥤ QCoh(U, R, s, t, c)`, so no unqualified tag is carried.  All three
ingredients are available — `AlgebraicGeometry.Space.groupoidQuasicoherentPullbackObj` on
objects, `(AlgebraicGeometry.Space.modulePullback _ _ _ f).map` on morphisms, and
`AlgebraicGeometry.Space.groupoidModulePullbackTransition_naturality` for the compatibility —
and what stands in the way is not mathematical.

The compatibility field of a morphism of quasi-coherent modules on a groupoid is stated with
the underlying module of its source read as `M.F.obj`, so for the inverse image it is stated
with the module of the inverse image read through that projection, whereas the naturality
statement above is stated with `AlgebraicGeometry.Space.modulePullback` applied to the module
directly.  Identifying the two asks for the equality of two inverse images of definitionally
equal but syntactically different modules underneath `CategoryTheory.Functor.map`, and the only
route to it reaches into `AlgebraicGeometry.Space.modulePullback`, whose unfolding is the one
thing the implementation notes below say must be avoided.

With the object map taken as the definition `groupoidQuasicoherentPullbackObj` the elaborator
does not get through that identification; writing the object map inline in the functor instead
lets the elaborator reduce the projection on the spot and succeed, and then the kernel does not
get through it.  Spelling the module of the inverse image either as a pair or as
`AlgebraicGeometry.Space.quasicoherentPullback` changes neither outcome.  What is needed is a
form of the naturality statement whose two inverse images are the ones the compatibility field
names, so that no identification is asked for at all.

The inverse image of a quasi-coherent module on the *equivariant* side is assembled, as
`AlgebraicGeometry.Space.equivariantQuasicoherentPullback` in
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivariantQuasicoherentPullback.lean`, carrying
the tag for the sibling Stacks 043U.

## Implementation notes

Every identity about the inverse image of `𝒪`-modules is obtained by instantiating a lemma of
the reindexing calculus of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullbackAssoc.lean`
and
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivariantQuasicoherentPullback.lean`, rather
than by unfolding `AlgebraicGeometry.Space.modulePullback`, whose unfolding the kernel cannot
check within its budget.  The associativity coherence those lemmas take as input is now the
theorem `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`, so nothing below is conditional.

For the same reason the transition morphism of the inverse image is *not* identified with a
written-out composite of `𝒪`-module morphisms: it is defined by
`AlgebraicGeometry.Space.modulePullbackUnflatten` applied to a separately named reindexing, and
the only identifications used are the proved lemma
`AlgebraicGeometry.Space.modulePullbackFlatten_unflatten` and the generic
`CategoryTheory.comp₃_eq`.  Rewriting with the equation of the definition instead exhausts the
kernel budget, measurably.

For the same reason again, every composite of morphisms of algebraic spaces that appears
underneath an inverse image is taken abstractly, as a morphism together with an equation
identifying it with the composite: a statement mentioning `w ≫ m` inside
`(AlgebraicGeometry.Space.modulePullback _ _ _ _).obj` forces the elaborator to reconcile
`w ≫ m ≫ a` with `(w ≫ m) ≫ a` there, which it cannot do.  This is why
`AlgebraicGeometry.Space.modulePullbackReindex_cocycle_comp` takes the three composed morphisms
as parameters rather than forming them.

Each law is proved after flattening along the map on objects, flattening being injective since
it is conjugation by two comparison isomorphisms.  The cocycle law is
`AlgebraicGeometry.Space.modulePullbackReindex_cocycle_of_flatten`, which performs that
flattening factor by factor, at the map on arrows and the map on composable pairs.

## References

* [Stacks Project, Tag 0442](https://stacks.math.columbia.edu/tag/0442)
* [Stacks Project, Tag 0441](https://stacks.math.columbia.edu/tag/0441)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open DCAG.AlgebraicGeometry.EquivariantQuasicoherentPullback

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS} {G G' : GroupoidInAlgebraicSpaces B S hS A}

namespace Space

open GroupoidInAlgebraicSpaces

variable (B S hS)

/-- **Flattening a reindexing of an unflattening.**  Reindexing an unflattening along a further
morphism and flattening again is reindexing the given morphism.  Both steps are lemmas of the
reindexing calculus, so nothing is unfolded. -/
theorem modulePullbackFlatten_reindex_unflatten {U U' V' W : AlgebraicSpaces B S hS}
    (g : U' ⟶ U) {a b : V' ⟶ U'} {M : Modules.{u, u} B S hS U.1 U.2}
    (X : (modulePullback B S hS (a ≫ g)).obj M ⟶ (modulePullback B S hS (b ≫ g)).obj M)
    (w : W ⟶ V') :
    modulePullbackFlatten g (modulePullbackReindex w (modulePullbackUnflatten g X)) =
      modulePullbackReindex w X :=
  ((modulePullbackCompIsoAssoc B S hS).modulePullbackFlatten_reindex w g _).trans
    (congrArg (fun x => modulePullbackReindex w x) (modulePullbackFlatten_unflatten g X))

/-- Three canonical identifications of inverse images compose to a fourth. -/
theorem pullbackTransport_comp₃ {T X : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS X.1 X.2) {f g h k : T ⟶ X} (h₁ : f = g) (h₂ : g = h)
    (h₃ : h = k) (h₄ : f = k) :
    pullbackTransport M h₁ ≫ pullbackTransport M h₂ ≫ pullbackTransport M h₃ =
      pullbackTransport M h₄ :=
  (congrArg (fun x => pullbackTransport M h₁ ≫ x)
        (pullbackTransport_comp M h₂ h₃ (h₂.trans h₃))).trans
    (pullbackTransport_comp M h₁ (h₂.trans h₃) h₄)

/-- Reindexing a threefold composite factor by factor. -/
theorem modulePullbackReindex_comp₃ {V W Y : AlgebraicSpaces B S hS} (f : V ⟶ W)
    {a b c d : W ⟶ Y} {M : Modules.{u, u} B S hS Y.1 Y.2}
    (t₁ : (modulePullback B S hS a).obj M ⟶ (modulePullback B S hS b).obj M)
    (R : (modulePullback B S hS b).obj M ⟶ (modulePullback B S hS c).obj M)
    (t₂ : (modulePullback B S hS c).obj M ⟶ (modulePullback B S hS d).obj M) :
    modulePullbackReindex f (t₁ ≫ R ≫ t₂) =
      modulePullbackReindex f t₁ ≫ modulePullbackReindex f R ≫ modulePullbackReindex f t₂ :=
  by simp only [modulePullbackReindex_comp_morphism]

end Space

end AlgebraicGeometry

end
