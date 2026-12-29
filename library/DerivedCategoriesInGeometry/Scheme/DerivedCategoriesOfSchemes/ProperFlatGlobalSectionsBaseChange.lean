/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatGlobalSectionsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections

/-!
# Base change for the derived global sections of a flat quasi-coherent module

Let `φ : A ⟶ A'` be a homomorphism of commutative rings, let `f : X ⟶ Spec A` be a separated
morphism of schemes, let

```
X' --g--> X
|         |
f'        f
v         v
Spec A' -> Spec A
```

be cartesian, and let `F` be a quasi-coherent `𝒪_X`-module flat over `Spec A`. This file proves
[Stacks, Tag 07VK] (2): the base-change comparison

`RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X', g^* F)`

is an isomorphism in `D(A')`.

## Main results

* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.top_eq_iSup_preimage`,
  `…isAffineOpen_preimage` and `…iInf_preimage_isAffineOpen`: the inverse image of a finite
  affine cover of `X` with affine finite intersections is such a cover of `X'`. Affineness is
  base change of an affine morphism, not a separate hypothesis.
* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.isSeparated_of_isPullback` and
  `…isAffineHom_of_isPullback`: `f'` is separated and `g` is affine, by base change.
* `DCAG.AlgebraicGeometry.ProperFlatGlobalSections.exists_finiteAffineCover_of_isProper`: a
  proper morphism to an affine base admits a cover of the kind the theorem asks for, so the
  theorem does apply in the source's own situation.

## Implementation notes

**What the proof is.** The source proves clause (2) by exhibiting a bounded termwise flat Čech
representative and tensoring it. All three ingredients are already in the library and this file
only composes them:

* the `A`-linear alternating Čech model `baseAlternatingCechComplex` of a finite affine cover
  computes `RΓ(X, F)` in `D(A)` — `alternatingCechIsoDerivedGlobalSectionsOverBase`, which is
  [Stacks, Tag 01FM] followed by [Stacks, Tag 01ET];
* ordinary extension of scalars carries that model to the model of the inverse-image cover on
  `X'` — `DCAG.Cech.cechBaseChangeData`, which is [Stacks, Tag 01XL]: over an affine open the
  sections of `g^* F` are the base change of the sections of `F`;
* on a bounded above termwise flat complex the ordinary extension of scalars *is* the derived
  one — `DCAG.PseudoCoherence.isIso_extendScalarsDerivedCounit_app_of_flat`, which is the
  [Stacks, Tag 06XY] step, and flatness of the terms is [Stacks, Tag 01U4] in the form
  `flat_baseAlternatingCechComplex_X`.

So the base-change map below is invertible because each of its four factors is, the middle one
by flatness.

**Why the cover appears in the statement.** `derivedGlobalSectionsBaseChangeMap` takes the finite
affine cover as data, and it is *that* map — not merely some isomorphism — which is proved
invertible. Writing the comparison without reference to a cover would need the derived
pullback-of-sections morphism

`RΓ(X, F) ⟶ restrictScalars_φ (RΓ(X', g^* F))`

in `D(A)`, together with the counit of a derived `extendScalars ⊣ restrictScalars` adjunction.
Neither exists in the library: the pullback-of-sections morphism is the Leray edge map for `g`,
which in this library is available only for the unbounded total right derived functors of
`library/Preliminaries/CohomologyOfSheaves/DerivedPushforward/LerayForDerivedSections.lean`
([Stacks, Tag 0D5W]) and not for the `D⁺`-model `derivedGlobalSections` that clause (1) uses, and
identifying the resulting map with the comparison below would in addition need the compatibility
of the Čech-to-derived-sections transformation of [Stacks, Tag 01EQ] with a morphism of schemes.
The hypotheses of the theorem are exactly the source's own, minus the ones clause (2) does not
use; a cover of the required kind exists for every proper `f`, which is
`exists_finiteAffineCover_of_isProper`.

**The derived-category model.** As in
`library/SchemeTheory/CohomologyOfSchemes/Perfect/ProperFlatGlobalSections.lean`, everything runs
under
`CategoryTheory.HasDerivedCategory.standard`, activated here as a local instance *with the same
raised priority*: without it the global locally small instance wins for `ModuleCat Γ(X, ⊤)` but
not for `ModuleCat (SectionRing X.ringCatSheaf ⊤)`, and the two `DerivedCategory.Plus` that
result do not unify.

**Instance synthesis around `DCAG.DerivedIndexing.mapExtendIso`.** Its two ambient categories
are given explicitly, as they are in `baseAlternatingCechComplexIsoExtend`; otherwise the
`Additive` instance of `ModuleCat.extendScalars` is not synthesized.

## References

* [Stacks Project, Tag 07VK](https://stacks.math.columbia.edu/tag/07VK)
* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
* [Stacks Project, Tag 06XY](https://stacks.math.columbia.edu/tag/06XY)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

section Cover

/-- **The inverse image of a cover is a cover.** Taking preimages along `g` commutes with
suprema of opens and carries `⊤` to `⊤`. -/
theorem top_eq_iSup_preimage {X X' : Scheme.{u}} (g : X' ⟶ X) {I : Type u} (U : I → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i) :
    (⊤ : X'.Opens) = ⨆ i, g ⁻¹ᵁ U i := by
  rw [show (⨆ i, g ⁻¹ᵁ U i) = g ⁻¹ᵁ (⨆ i, U i) from (Opens.map_iSup _ _).symm, ← hU]
  simp

/-- **The base change of a separated morphism is separated.** -/
theorem isSeparated_of_isPullback {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} [IsSeparated f] {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    IsSeparated f' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq ‹IsSeparated f›

/-- **The base change of a morphism of affine schemes is an affine morphism.** This is what makes
the inverse image of an affine open affine, with no further hypothesis. -/
theorem isAffineHom_of_isPullback {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    IsAffineHom g :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip
    (P := @IsAffineHom) inferInstance

/-- **The inverse image of an affine open is affine.** -/
theorem isAffineOpen_preimage {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {I : Type u} (U : I → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i)) (i : I) :
    IsAffineOpen (g ⁻¹ᵁ U i) :=
  have := isAffineHom_of_isPullback φ hsq
  (hUaff i).preimage g

/-- **The finite intersections of the inverse-image cover are affine.** The members are affine by
`isAffineOpen_preimage` and `f'` is separated by `isSeparated_of_isPullback`, so
[Stacks, Tag 01XL] in the form `DCAG.Cech.inter_isAffineOpen` applies on `X'`. -/
theorem iInf_preimage_isAffineOpen {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} [IsSeparated f] {f' : X' ⟶ Spec (.of A')}
    {g : X' ⟶ X} (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    {I : Type u} (U : I → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i))
    (r : ℕ) (s : Fin (r + 1) → I) :
    IsAffineOpen (⨅ k, g ⁻¹ᵁ U (s k)) :=
  have := isSeparated_of_isPullback φ hsq
  DCAG.Cech.inter_isAffineOpen f' (fun i => g ⁻¹ᵁ U i)
    (isAffineOpen_preimage φ hsq U hUaff) s

end Cover

section ProperCover

/-- **A proper morphism to an affine base admits a cover of the kind
`isIso_derivedGlobalSectionsBaseChangeMap` asks for.** Properness makes `X` quasi-compact, so the
affine open cover of `X` has a finite subcover, and it makes `f` separated, so the finite
intersections of the members are affine ([Stacks, Tag 01XL]). This is the construction in the
proof of `isPerfect_derivedGlobalSections`, recorded on its own: together with
`isIso_derivedGlobalSectionsBaseChangeMap` it says that the base-change map of [Stacks, Tag 07VK]
(2) is invertible in exactly the source's situation. -/
theorem exists_finiteAffineCover_of_isProper {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] :
    ∃ (I : Type u) (_ : Fintype I) (_ : LinearOrder I) (U : I → X.Opens),
      (⊤ : X.Opens) = ⨆ i, U i ∧ (∀ i, IsAffineOpen (U i)) ∧
        ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k)) := by
  classical
  have hcompact : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  let C := X.affineOpenCover
  let V := C.openCover.finiteSubcover
  let T : X.AffineOpenCover.{u, u} :=
    { I₀ := V.I₀
      X i := C.X (C.openCover.idx i.1)
      f i := C.f (C.openCover.idx i.1)
      idx := V.idx
      covers := V.covers
      map_prop i := C.map_prop (C.openCover.idx i.1) }
  have hUaff : ∀ i, IsAffineOpen ((T.f i).opensRange) := fun i => isAffineOpen_opensRange (T.f i)
  exact ⟨T.I₀, inferInstance, linearOrderOfSTO WellOrderingRel, fun i => (T.f i).opensRange,
    T.openCover.iSup_opensRange.symm, hUaff,
    fun _ s => DCAG.Cech.inter_isAffineOpen f (fun i => (T.f i).opensRange) hUaff s⟩

end ProperCover

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections

end
