/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Fpqc descent for quasi-coherent modules

This file compares the geometric and the algebraic base-change functors for quasi-coherent
modules on affine schemes.  For a ring map `φ : R ⟶ S` the functor `M ↦ M^~` intertwines
extension of scalars along `φ` with pullback along `Spec.map φ`.  Transporting Mathlib's
comonadicity of extension of scalars along a faithfully flat ring map through this comparison
gives faithfully flat descent for quasi-coherent modules on affine schemes.

It then assembles the two assertions of fpqc descent for quasi-coherent sheaves — full
faithfulness of the canonical descent functor, and effectivity of every quasi-coherent descent
datum — into a single equivalence of categories between the quasi-coherent modules on the base
and the quasi-coherent descent data for the family, and deduces from the affine comonadicity the
faithfulness of the canonical descent functor for a covering by one faithfully flat morphism of
affine schemes.

## Main definitions

* `DCAG.Descent.pullbackQcoh` and `DCAG.Descent.pushforwardQcoh` are pullback and
  pushforward of quasi-coherent modules along a morphism of affine schemes, and
  `DCAG.Descent.pullbackQcohAdjunction` is the adjunction between them.

## Main results

* `DCAG.Descent.pushforwardSpecΓIso` identifies the global sections of a pushforward along
  `Spec.map φ` with the global sections restricted along `φ`.
* `DCAG.Descent.extendScalarsCompTildeIso` identifies `(S ⊗[R] M)^~` with the pullback of
  `M^~` along `Spec.map φ`, naturally in the `R`-module `M`.
* `DCAG.Descent.isQuasicoherent_pullback_specMap` states that pullback along `Spec.map φ`
  preserves quasi-coherence, and `DCAG.Descent.isQuasicoherent_pushforward_specMap` says the
  same for pushforward.  The statement for an arbitrary morphism of affine schemes is
  `DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isAffine`.
* `DCAG.Descent.pullbackQcohConjugateIso` identifies `pullbackQcoh φ` with extension of
  scalars along `φ`, conjugated by `AlgebraicGeometry.tildeEquiv`.
* `DCAG.Descent.comonadicPullbackQcoh` is faithfully flat descent for quasi-coherent modules
  in the affine case: for a faithfully flat `φ`, pullback along `Spec.map φ` is comonadic, so
  quasi-coherent modules on `Spec R` are the coalgebras of the resulting comonad.
* `DCAG.Descent.isEquivalence_canonicalDescentFunctor_iff` says that the conjunction of full
  faithfulness of `AlgebraicGeometry.canonicalDescentFunctor` and effectivity of every
  quasi-coherent descent datum is exactly the assertion that the canonical descent functor is an
  equivalence, and `DCAG.Descent.canonicalDescentEquivalence` is that equivalence.

## Implementation notes

The natural isomorphism `extendScalarsCompTildeIso` is obtained by conjugating an isomorphism
of right adjoints.  Both `extendScalars φ ⋙ tilde` and `tilde ⋙ pullback (Spec.map φ)` are
left adjoints, of `moduleSpecΓFunctor ⋙ restrictScalars φ` and of
`pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor` respectively; the latter two are identified by
`pushforwardSpecΓIso`, which is in turn a whiskering of Mathlib's
`AlgebraicGeometry.pushforwardCompModulesSpecToSheafIso`.  Conjugating with
`CategoryTheory.conjugateIsoEquiv` avoids computing either side on sections.

Quasi-coherence of a pullback then follows for a morphism of affine schemes, because a
quasi-coherent module on `Spec R` is in the essential image of `tilde` by
`AlgebraicGeometry.essImage_tilde`.  For a morphism between arbitrary affine schemes one
factors it through `Spec` of its map on global sections and uses that pullback along an open
immersion is restriction, which Mathlib already knows preserves quasi-coherence.

Comonadicity is obtained from Beck's comonadicity theorem in the form
`CategoryTheory.Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms`:
quasi-coherent modules on `Spec R` have all limits because they are equivalent to `ModuleCat R`,
and `pullbackQcoh φ` preserves finite limits and reflects isomorphisms because, after
conjugation, extension of scalars along a flat, respectively faithfully flat, ring map does.

Effectivity of a quasi-coherent descent datum is membership in the essential image of
`AlgebraicGeometry.canonicalDescentFunctor`, so effectivity of every datum is literally the
essential surjectivity of that functor; the equivalence is therefore assembled from full
faithfulness and effectivity with no further input.

Faithfulness in the affine case is checked after evaluating a descent datum at one index.
That evaluation is `descentDataComponentFunctor`, whose target is the bundled category
`modulePullbackPseudofunctor.obj (.mk (op (X i)))` rather than the type
`SheafOfModules (X i).ringCatSheaf`: identifying the two `Category` instances forces the
elaborator to unfold the whole pullback adjunction, whereas the composite of functors reduces
definitionally to `Scheme.Modules.pullback` and the comparison is `rfl`.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe t v' u' v₁ u₁ v u

namespace DCAG.Descent

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Taking global sections of a pushforward along `Spec.map φ` is restriction of scalars along
`φ` of taking global sections. -/
noncomputable def pushforwardSpecΓIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

/-- The module associated to an extension of scalars is the pullback of the associated module:
`(S ⊗[R] M)^~ ≅ (Spec.map φ)^* (M^~)`, naturally in `M`. -/
noncomputable def extendScalarsCompTildeIso :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S ≅
      tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) :=
  (conjugateIsoEquiv
      (tilde.adjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction)).symm
    (pushforwardSpecΓIso φ)

/-- Quasi-coherence is invariant under isomorphism of modules. -/
lemma isQuasicoherent_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf) e h

/-- Pullback along a morphism of affine schemes preserves quasi-coherence. -/
lemma isQuasicoherent_pullback_specMap (M : (Spec R).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback (Spec.map φ)).obj M).IsQuasicoherent := by
  obtain ⟨N, ⟨e⟩⟩ : (tilde.functor R).essImage M := by
    rw [essImage_tilde]; exact ‹M.IsQuasicoherent›
  exact isQuasicoherent_of_iso
    ((extendScalarsCompTildeIso φ).app N ≪≫ (Scheme.Modules.pullback (Spec.map φ)).mapIso e)
    (show ((tilde.functor S).obj ((ModuleCat.extendScalars φ.hom).obj N)).IsQuasicoherent from
      inferInstance)

/-- Pushforward along a morphism of affine schemes preserves quasi-coherence. -/
lemma isQuasicoherent_pushforward_specMap (M : (Spec S).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward (Spec.map φ)).obj M).IsQuasicoherent := by
  have : IsIso (Scheme.Modules.fromTildeΓ M) := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp ‹_›
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  exact isIso_fromTildeΓ_pushforward φ M

/-- Pullback of quasi-coherent modules along a morphism of affine schemes. -/
noncomputable def pullbackQcoh :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pullback (Spec.map φ))
    fun M ↦ isQuasicoherent_pullback_specMap φ M.obj

/-- Pushforward of quasi-coherent modules along a morphism of affine schemes. -/
noncomputable def pushforwardQcoh :
    (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pushforward (Spec.map φ))
    fun M ↦ isQuasicoherent_pushforward_specMap φ M.obj

/-- Pullback is left adjoint to pushforward on quasi-coherent modules over affine schemes. -/
noncomputable def pullbackQcohAdjunction : pullbackQcoh φ ⊣ pushforwardQcoh φ :=
  Adjunction.restrictFullyFaithful
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    (.ofFullyFaithful (ObjectProperty.ι _)) (.ofFullyFaithful (ObjectProperty.ι _))
    (Iso.refl _) (Iso.refl _)

/-- `tildeEquiv` intertwines extension of scalars with pullback of quasi-coherent modules. -/
noncomputable def extendScalarsCompTildeEquivIso :
    ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor ≅
      (tildeEquiv (R := R)).functor ⋙ pullbackQcoh φ :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _) (extendScalarsCompTildeIso φ)

/-- Pullback of quasi-coherent modules along `Spec.map φ` is, up to the equivalence
`AlgebraicGeometry.tildeEquiv`, extension of scalars along `φ`. -/
noncomputable def pullbackQcohConjugateIso :
    pullbackQcoh φ ≅
      (tildeEquiv (R := R)).inverse ⋙ ModuleCat.extendScalars φ.hom ⋙
        (tildeEquiv (R := S)).functor :=
  (tildeEquiv.invFunIdAssoc (pullbackQcoh φ)).symm ≪≫
    Functor.isoWhiskerLeft tildeEquiv.inverse (extendScalarsCompTildeEquivIso φ).symm

/-- Pullback of quasi-coherent modules along a flat morphism of affine schemes preserves finite
limits. -/
lemma preservesFiniteLimits_pullbackQcoh (hφ : φ.hom.Flat) :
    Limits.PreservesFiniteLimits (pullbackQcoh φ) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  exact Limits.preservesFiniteLimits_of_natIso (pullbackQcohConjugateIso φ).symm

/-- Pullback of quasi-coherent modules along a faithfully flat morphism of affine schemes
reflects isomorphisms. -/
lemma reflectsIsomorphisms_pullbackQcoh (hφ : φ.hom.FaithfullyFlat) :
    (pullbackQcoh φ).ReflectsIsomorphisms := by
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hφ
  exact reflectsIsomorphisms_of_iso (pullbackQcohConjugateIso φ).symm

/-- **Faithfully flat descent for quasi-coherent modules, affine case.**  Pullback of
quasi-coherent modules along a faithfully flat morphism of affine schemes is comonadic: the
category of quasi-coherent modules on `Spec R` is equivalent to the category of coalgebras for
the comonad of the pullback-pushforward adjunction along `Spec.map φ`. -/
@[instance_reducible]
noncomputable def comonadicPullbackQcoh (hφ : φ.hom.FaithfullyFlat) :
    ComonadicLeftAdjoint (pullbackQcoh φ) := by
  have : Limits.HasLimits
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
    Adjunction.has_limits_of_equivalence (tildeEquiv (R := R)).inverse
  have := preservesFiniteLimits_pullbackQcoh φ hφ.flat
  have := reflectsIsomorphisms_pullbackQcoh φ hφ
  have : Comonad.HasEqualizerOfIsCosplitPair (pullbackQcoh φ) := ⟨fun _ _ ↦ inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (pullbackQcoh φ) := ⟨fun _ _ ↦ inferInstance⟩
  exact Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (pullbackQcohAdjunction φ)

end DCAG.Descent

end
