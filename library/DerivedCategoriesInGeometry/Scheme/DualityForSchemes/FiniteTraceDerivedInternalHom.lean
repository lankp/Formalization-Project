/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/FiniteTraceDerivedInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOverPushforwardRing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionTwistedInverseImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunctionRestrictScalars

/-!
# The trace of the right adjoint of pushforward is evaluation at one

Let `f : Y ⟶ X` be an affine morphism of schemes — a finite morphism is one — and let `a` be a
right adjoint of `Rf_* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`.  The trace map `Tr_{f, K} : Rf_* a(K) ⟶ K`,
that is the counit of `Rf_* ⊣ a`, agrees with the composite

`Rf_* a(K) = R ℰom_{𝒪_X}(f₊ 𝒪_Y, K) ⟶ K`

whose identification is the comparison map of [Stacks, Tag 0AX2] and whose arrow is induced by
the map `𝒪_X ⟶ f₊ 𝒪_Y`.  This is the square of [Stacks, Tag 0AX3].

## The square, and which of its edges are built here

The source draws

```
Rf_* a(K)                     --Tr_{f, K}-->   K
    ‖                                          ‖
R ℰom_{𝒪_X}(f₊ 𝒪_Y, K)            -->          K
```

with both vertical edges equalities.  The right edge is an identity.  The left edge is the
identification of [Stacks, Tag 0AX2]: here it is the canonical comparison map
`AlgebraicGeometry.pushforwardRightAdjointToDerivedInternalHom`,
`Rf_* a(K) ⟶ R ℰom_{𝒪_X}(f₊ 𝒪_Y, K)`, the transpose of the trace along the adjunction of
[Stacks, Tag 0BV0] read through the factorisation of `Rf_*` of [Stacks, Tag 0AVW].  The lower
horizontal edge is the map induced by `𝒪_X ⟶ f₊ 𝒪_Y`, defined directly as the right derived
functor of evaluation at `1`, `ℰom_{𝒪_X}(f₊ 𝒪_Y, F) ⟶ F`, `φ ↦ φ(1)`
(`AlgebraicGeometry.derivedInternalHomPushforwardEvaluationOne`).  The adjunction of
[Stacks, Tag 0BV0] is constructed as the derived adjunction of
`restriction of scalars ⊣ ℰom_{𝒪_X}(f₊ 𝒪_Y, -)` of [Stacks, Tag 0BUZ], whose counit is
evaluation at `1`, and its counit, read through [Stacks, Tag 0BV1], is proved equal to that
lower edge (`AlgebraicGeometry.derivedInternalHomPushforwardEvaluation_eq_evaluationOne`).

This file builds the edges and proves that the square commutes, which holds for every affine
morphism and every `K` in `D_QCoh(𝒪_X)`.  That the left edge is an *isomorphism* when `f` is
finite, `X` is locally Noetherian and `K` lies in `D_QCoh^+(𝒪_X)` — so that it may be drawn as
an equality — is proved in
`Scheme/DualityForSchemes/FiniteTraceDerivedInternalHomIso.lean`, where
[Stacks, Tag 0AX3] is registered on the two assertions together.

## Main definitions

* `AlgebraicGeometry.derivedRestrictionHomSheafAdjunction` — the adjunction of
  [Stacks, Tag 0BV0], constructed by deriving the adjunction of [Stacks, Tag 0BUZ].
* `AlgebraicGeometry.derivedHomSheafRestrictionIso` — the isomorphism of [Stacks, Tag 0BV1],
  the witness of that theorem's `∃!`.
* `AlgebraicGeometry.pushforwardTraceTranspose` — the adjunct of the trace.

## Implementation notes

*What the content of the square is.*  The comparison map of [Stacks, Tag 0AX2] is, here as in
the source, the transpose of the trace: the source proves that tag by uniqueness of adjoints,
and the isomorphism uniqueness of adjoints produces between two right adjoints of one functor is
by construction built from the counits.  So, with the lower arrow read as the counit, the
square is the mate identity — the triangle `L(adjunct of u) ≫ ε = u` of the adjunction of
[Stacks, Tag 0BV0].  The geometric inputs that make it a statement about the source's square are
that this counit is the map induced by `𝒪_X ⟶ f₊ 𝒪_Y`, i.e. the right derived functor of
evaluation at `1` (`AlgebraicGeometry.derivedInternalHomPushforwardEvaluation_eq_evaluationOne`,
which uses that the adjunction is the derived adjunction of [Stacks, Tag 0BUZ] and not an
arbitrary one: between two fixed functors the counit is determined only up to an automorphism of
the right adjoint), and that `Rf_*` is `Φ` followed by restriction of scalars along
`𝒪_X ⟶ f₊ 𝒪_Y` ([Stacks, Tag 0AVW]).

*Why affineness suffices for the square.*  What the commutativity needs of `f` is only that
`Rf_*` carry `D_QCoh` into `D_QCoh`, so that there is a functor for `a` to be adjoint to at all;
that is part (1) of [Stacks, Tag 08D5], available here for an *affine* morphism as
`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`, and the restricted
functor it produces is the canonical `DCAG.Duality.affineHomQuasiCoherentDerivedPushforward`.

*The adjunction of [Stacks, Tag 0BV0]* is `AlgebraicGeometry.derivedRestrictScalarsHomAdjunction`,
the derived adjunction (`CategoryTheory.Adjunction.derived`) of
`restriction of scalars ⊣ ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`; it is not a witness chosen from
`AlgebraicGeometry.derivedRestriction_adj_derivedHomSheaf`, since the counit of an arbitrary
witness need not be the map induced by `𝒪_X ⟶ f₊ 𝒪_Y`.  *The isomorphism of
[Stacks, Tag 0BV1]* is unique, so nothing is chosen there beyond reading off the witness of the
`∃!` of `AlgebraicGeometry.derivedHomSheaf_comp_derivedRestriction_iso`.

*The right adjoint `a`.*  The square is drawn with `Rf_* a(K)` in it and `Tr_{f, K}` the counit
of `Rf_* ⊣ a`, so every statement below is quantified over a right adjoint `a` of `Rf_*` and an
adjunction exhibiting it.  The model of the derived categories is
`CategoryTheory.HasDerivedCategory.standard`: the lower arrow is built from
`AlgebraicGeometry.derivedRestrictionOfScalars` and `AlgebraicGeometry.derivedHomSheaf`, which
pin that model in their own definitions.

## References

* [Stacks Project, Tag 0AX3](https://stacks.math.columbia.edu/tag/0AX3)
* [Stacks Project, Tag 0AX2](https://stacks.math.columbia.edu/tag/0AX2)
* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 0BV0](https://stacks.math.columbia.edu/tag/0BV0)
* [Stacks Project, Tag 0BV1](https://stacks.math.columbia.edu/tag/0BV1)
* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0B6M](https://stacks.math.columbia.edu/tag/0B6M)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.AlgebraicGeometry.DerivedAffinePushforward (derivedPushforwardOverRing
  derivedPushforwardOverRingCompRestrictScalarsIso)
open DCAG.Duality (affineHomQuasiCoherentDerivedPushforward derivedPushforward
  quasiCoherentDerivedCategory)

-- Standard model only: `AlgebraicGeometry.derivedRestrictionOfScalars`,
--   `AlgebraicGeometry.derivedHomSheaf`, `AlgebraicGeometry.derivedInternalHomPushforward`.
attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- **The adjunction of [Stacks, Tag 0BV0]**: restriction of scalars along `𝒪_X ⟶ f₊ 𝒪_Y` is
left adjoint to `R ℰom(f₊ 𝒪_Y, -)`.  This is the specific adjunction
`AlgebraicGeometry.derivedRestrictScalarsHomAdjunction` obtained by deriving the adjunction
`restriction of scalars ⊣ ℰom_{𝒪_X}(f₊ 𝒪_Y, -)` of [Stacks, Tag 0BUZ], not an arbitrary witness
of `AlgebraicGeometry.derivedRestriction_adj_derivedHomSheaf`: its counit is induced by the
underived counit, which is evaluation at the section `1`
(`AlgebraicGeometry.derivedRestrictScalarsHomAdjunction_counit_fac`).  This matters: the counit
of an adjunction between two fixed functors is only determined up to an automorphism of the right
adjoint, and it is the counit that the square of [Stacks, Tag 0AX3] is about. -/
def derivedRestrictionHomSheafAdjunction :
    derivedRestrictionOfScalars f ⊣ derivedHomSheaf f :=
  derivedRestrictScalarsHomAdjunction f

/-- **The isomorphism of [Stacks, Tag 0BV1]**: following `R ℰom(f₊ 𝒪_Y, -)` by restriction of
scalars gives `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`.  This reads off the witness of the `∃!` of
`AlgebraicGeometry.derivedHomSheaf_comp_derivedRestriction_iso`, which holds for every morphism
of schemes with nothing assumed, and which pins the isomorphism uniquely. -/
def derivedHomSheafRestrictionIso :
    derivedHomSheaf f ⋙ derivedRestrictionOfScalars f ≅ derivedInternalHomPushforward f :=
  (derivedHomSheaf_comp_derivedRestriction_iso f).choose

section

variable [IsAffineHom f]
  {a : quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y}
  (adj : affineHomQuasiCoherentDerivedPushforward f ⊣ a)

/-- **The adjunct of the trace map**: the transpose of

`Rf_* a(K) ⟶ K`,

read through the factorisation of `Rf_*` of [Stacks, Tag 0AVW], along the adjunction of
[Stacks, Tag 0BV0].  This is the map `Φ(a(K)) ⟶ R ℰom(f₊ 𝒪_Y, K)` of `f₊ 𝒪_Y`-modules out of
which the comparison map of [Stacks, Tag 0AX2] is built. -/
def pushforwardTraceTranspose (K : quasiCoherentDerivedCategory X) :
    (derivedPushforwardOverRing f).obj (a.obj K).obj ⟶ (derivedHomSheaf f).obj K.obj :=
  (derivedRestrictionHomSheafAdjunction f).homEquiv
    ((derivedPushforwardOverRing f).obj (a.obj K).obj) K.obj
    ((derivedPushforwardOverRingCompRestrictScalarsIso f).inv.app ((a.obj K).obj) ≫
      (adj.counit.app K).hom)

end

end AlgebraicGeometry

end
