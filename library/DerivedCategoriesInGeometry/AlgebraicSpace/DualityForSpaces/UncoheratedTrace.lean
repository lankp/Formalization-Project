/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityCoheratorNecessary
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTrace

/-!
# The trace map of the affine line is not an isomorphism

The library has the derived internal Hom of an algebraic space in two forms, both read on a small
model of its small étale site: `smallEtaleDerivedSheafHom`, in terms of which the trace map
`smallEtalePushforwardTrace`, `Rf_*R𝓗om(L, f^×K) ⟶ R𝓗om(Rf_*L, K)`, is defined ([Stacks, Tag 0E57]),
and `UncoheratedTrace.derivedSheafHom`, for which a counterexample to its invertibility is computed
([Stacks, Tag 0GG3]).  This file identifies them, and states the counterexample for the trace map
itself.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedSheafHomObjIso`: the two forms agree.

## Main results

* `AlgebraicGeometry.Space.not_isIso_smallEtalePushforwardTrace_affineLineMap`: for the affine line
  over an affine scheme with a function `t` that satisfies no equation `t^j = t^{j+1} b`, the trace
  map at the structure sheaves is not an isomorphism.

## References

* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 0GEU](https://stacks.math.columbia.edu/tag/0GEU)
* [Stacks Project, Tag 0GG3](https://stacks.math.columbia.edu/tag/0GG3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The two forms of `R𝓗om(P, G)` on an algebraic space agree.  They are formed on the same small
model, with the same functor to it, and differ in the quasi-inverse of that functor. -/
def smallEtaleDerivedSheafHomObjIso (X : AlgebraicSpaces B S hS)
    (P G : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj G ≅
      ((UncoheratedTrace.derivedSheafHom B S hS X).obj (op P)).obj G :=
  let Y := smallEtaleRingedSite B S hS X.1 X.2
  let e := smallEtaleModelDerivedEquivalence B S hS X
  let H := ((RingedSite.derivedSheafHomBifunctor Y.smallModel).obj
    (op (Y.toSmallModelDerived.obj P))).obj (Y.toSmallModelDerived.obj G)
  (Y.fromToSmallModelDerivedIso.app (e.inverse.obj H)).symm ≪≫
    Y.fromSmallModelDerived.mapIso (e.counitIso.app H)

/-- **The trace map `Rf_*R𝓗om(L, f^×K) ⟶ R𝓗om(Rf_*L, K)` in `D(𝒪_Y)` is not an isomorphism in
general** ([Stacks, Tags 0GG3, 0GEU]): let `S` be affine with a function `t` that satisfies no
equation `t^j = t^{j+1} b`, and let `f : 𝔸¹_S ⟶ S` be the structure morphism.  Then `𝔸¹_S` is
quasi-compact and quasi-separated, `S` is quasi-separated, the structure sheaves have quasi-coherent
cohomology, and `Rf_*R𝓗om(𝒪, f^×𝒪) ⟶ R𝓗om(Rf_*𝒪, 𝒪)` is not an isomorphism.  The source has
quasi-coherent cohomology and the target has not (`UncoheratedTrace.isEmpty_iso`). -/
@[stacks 0GEU]
theorem not_isIso_smallEtalePushforwardTrace_affineLineMap [IsAffine S] (t : Γ(S, ⊤))
    (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b) :
    ∃ (hXqc : IsQuasiCompactSpace B S hS (affineLineAlgebraicSpace B S hS).1)
      (hXqs : IsAbsolutelyQuasiSeparated B S hS
        (affineLineAlgebraicSpace B S hS).1)
      (hYqs : IsAbsolutelyQuasiSeparated B S hS (affineBaseSpace B S hS).1)
      (hL : QcohDerived B S hS (affineLineAlgebraicSpace B S hS) (structureDerived _))
      (hK : QcohDerived B S hS (affineBaseSpace B S hS) (structureDerived _)),
      ¬ IsIso (smallEtalePushforwardTrace (affineLineMap B S hS) hXqc hXqs hYqs
        ⟨_, hL⟩ ⟨_, hK⟩) := by
  have hXqc := isQuasiCompactSpace_yoneda_of_isAffine B S hS _
    (BigFppfOver.isAffine_affineSpace B S hS 1 _ (isAffine_affineBase B S hS))
  have hXqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
    (isAffineSpace_affineLineAlgebraicSpace B S hS)
  have hYqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
    (isAffineSpace_affineBaseSpace B S hS)
  refine ⟨hXqc, hXqs, hYqs, qcohDerived_singleFunctor_structureModule,
    qcohDerived_singleFunctor_structureModule, fun h ↦ ?_⟩
  let f := affineLineMap B S hS
  let M := (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj
    ⟨_, qcohDerived_singleFunctor_structureModule⟩
  have := isRightDerivedFunctor_derivedModulePushforward B S hS f
  exact (UncoheratedTrace.isEmpty_iso B S hS _ (derivedModulePushforwardUnit B S hS f) t ht M.obj
    M.property).false (((derivedModulePushforward B S hS f).mapIso
      (smallEtaleDerivedSheafHomObjIso _ _ _)).symm ≪≫ @asIso _ _ _ _ _ h ≪≫
        smallEtaleDerivedSheafHomObjIso _ _ _)

end AlgebraicGeometry.Space
