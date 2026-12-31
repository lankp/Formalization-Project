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
# The trace of a finite morphism and evaluation at one

Let `f : Y ⟶ X` be an affine morphism of schemes and `a` a right adjoint of
`Rf_* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`. The trace map `Tr_{f, K} : Rf_* a(K) ⟶ K`, the counit of
`Rf_* ⊣ a`, has a transpose

`Rf_* a(K) ⟶ R ℰom_{𝒪_X}(f₊ 𝒪_Y, K)`

along the adjunction between restriction of scalars along `𝒪_X ⟶ f₊ 𝒪_Y` and
`R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)` ([Stacks, Tag 0BV0]). The trace is this transpose followed by evaluation at
`1`, the map `R ℰom_{𝒪_X}(f₊ 𝒪_Y, K) ⟶ K` induced by `𝒪_X ⟶ f₊ 𝒪_Y` ([Stacks, Tag 0AX3]).

This file constructs the adjunction and the transpose. For `f` finite and pseudo-coherent and `K` in
`D_QCoh^+(𝒪_X)` the transpose is an isomorphism ([Stacks, Tag 0AX2]), by
`AlgebraicGeometry.isIso_pushforwardTraceTranspose`.

## Main definitions

* `AlgebraicGeometry.derivedRestrictionHomSheafAdjunction` — the adjunction between restriction of
  scalars and `R ℰom(f₊ 𝒪_Y, -)`.
* `AlgebraicGeometry.derivedHomSheafRestrictionIso` — `R ℰom(f₊ 𝒪_Y, -)` followed by restriction of
  scalars is `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`.
* `AlgebraicGeometry.pushforwardTraceTranspose` — the transpose of the trace.

## Implementation notes

The adjunction is `AlgebraicGeometry.derivedRestrictScalarsHomAdjunction`, the derived adjunction of
`restriction of scalars ⊣ ℰom_{𝒪_X}(f₊ 𝒪_Y, -)` ([Stacks, Tag 0BUZ]). Its counit is induced by
evaluation at `1`; for another adjunction between the same functors it can differ by an
automorphism.

The functor `Rf_*` preserves quasi-coherent cohomology for an affine `f`
(`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`). The statements hold for
every right adjoint `a` of it. The derived categories are those of
`CategoryTheory.HasDerivedCategory.standard`.

## References

* [Stacks Project, Tag 0AX3](https://stacks.math.columbia.edu/tag/0AX3)
* [Stacks Project, Tag 0AX2](https://stacks.math.columbia.edu/tag/0AX2)
* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 0BV0](https://stacks.math.columbia.edu/tag/0BV0)
* [Stacks Project, Tag 0BV1](https://stacks.math.columbia.edu/tag/0BV1)
* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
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

/-- **Restriction of scalars along `𝒪_X ⟶ f₊ 𝒪_Y` is left adjoint to `R ℰom(f₊ 𝒪_Y, -)`**
([Stacks, Tag 0BV0]). The adjunction is `AlgebraicGeometry.derivedRestrictScalarsHomAdjunction`, the
derived adjunction of `restriction of scalars ⊣ ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`, so that its counit is induced
by evaluation at the section `1`. -/
def derivedRestrictionHomSheafAdjunction :
    derivedRestrictionOfScalars f ⊣ derivedHomSheaf f :=
  derivedRestrictScalarsHomAdjunction f

/-- **`R ℰom(f₊ 𝒪_Y, -)` followed by restriction of scalars is `R ℰom_{𝒪_X}(f₊ 𝒪_Y, -)`**
([Stacks, Tag 0BV1]), for every morphism of schemes. The isomorphism is the unique one of
`AlgebraicGeometry.derivedHomSheaf_comp_derivedRestriction_iso`. -/
def derivedHomSheafRestrictionIso :
    derivedHomSheaf f ⋙ derivedRestrictionOfScalars f ≅ derivedInternalHomPushforward f :=
  (derivedHomSheaf_comp_derivedRestriction_iso f).choose

section

variable [IsAffineHom f]
  {a : quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y}
  (adj : affineHomQuasiCoherentDerivedPushforward f ⊣ a)

/-- **The adjunct of the trace map**: the transpose of

`Rf_* a(K) ⟶ K`,

along the adjunction `AlgebraicGeometry.derivedRestrictionHomSheafAdjunction`. It is a map
`Φ(a(K)) ⟶ R ℰom(f₊ 𝒪_Y, K)` of complexes of `f₊ 𝒪_Y`-modules, where `Φ` is the derived direct image
with values in `f₊ 𝒪_Y`-modules; `Φ` followed by restriction of scalars is `Rf_*`
([Stacks, Tag 0AVW]). -/
def pushforwardTraceTranspose (K : quasiCoherentDerivedCategory X) :
    (derivedPushforwardOverRing f).obj (a.obj K).obj ⟶ (derivedHomSheaf f).obj K.obj :=
  (derivedRestrictionHomSheafAdjunction f).homEquiv
    ((derivedPushforwardOverRing f).obj (a.obj K).obj) K.obj
    ((derivedPushforwardOverRingCompRestrictScalarsIso f).inv.app ((a.obj K).obj) ≫
      (adj.counit.app K).hom)

end

end AlgebraicGeometry

end
