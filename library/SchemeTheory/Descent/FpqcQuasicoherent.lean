/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Faithfully flat descent for quasi-coherent modules on affine schemes

Let $\varphi : R \to S$ be a map of commutative rings. The functor $M \mapsto \widetilde{M}$ turns
extension of scalars along $\varphi$ into pullback along $\operatorname{Spec} \varphi$. If $\varphi$
is faithfully flat, the pullback of quasi-coherent modules is comonadic.

## Main definitions

* `DCAG.Descent.pullbackQcoh` and `DCAG.Descent.pushforwardQcoh`: pullback and pushforward of
  quasi-coherent modules along a morphism of affine schemes.
* `DCAG.Descent.pullbackQcohAdjunction`: the adjunction between them.
* `DCAG.Descent.extendScalarsCompTildeIso`: the isomorphism of $\widetilde{S \otimes_R M}$ with the
  pullback of $\widetilde{M}$.
* `DCAG.Descent.comonadicPullbackQcoh`: comonadicity for a faithfully flat map.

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

/-- The global sections of the pushforward along `Spec.map φ` are the global sections with scalars
restricted along `φ`. -/
noncomputable def pushforwardSpecΓIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

/-- The isomorphism of $\widetilde{S \otimes_R M}$ with the pullback of $\widetilde{M}$ along
`Spec.map φ`, natural in `M`. -/
noncomputable def extendScalarsCompTildeIso :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S ≅
      tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) :=
  (conjugateIsoEquiv
      (tilde.adjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp tilde.adjunction)).symm
    (pushforwardSpecΓIso φ)

/-- A module isomorphic to a quasi-coherent module is quasi-coherent. -/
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

/-- The equivalence $M \mapsto \widetilde{M}$ turns extension of scalars into pullback of
quasi-coherent modules. -/
noncomputable def extendScalarsCompTildeEquivIso :
    ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor ≅
      (tildeEquiv (R := R)).functor ⋙ pullbackQcoh φ :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _) (extendScalarsCompTildeIso φ)

/-- Up to the equivalence $M \mapsto \widetilde{M}$, pullback of quasi-coherent modules is extension
of scalars. -/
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

/-- Pullback of quasi-coherent modules along a faithfully flat morphism of affine schemes reflects
isomorphisms. -/
lemma reflectsIsomorphisms_pullbackQcoh (hφ : φ.hom.FaithfullyFlat) :
    (pullbackQcoh φ).ReflectsIsomorphisms := by
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hφ
  exact reflectsIsomorphisms_of_iso (pullbackQcohConjugateIso φ).symm

/-- Pullback of quasi-coherent modules along a faithfully flat morphism of affine schemes is
comonadic. -/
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
