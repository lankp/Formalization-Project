/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardClosedImmersion.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPushforwardRelative.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineCrossing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.FromAffineSpace
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
import Preliminaries.DerivedCategories.DerivableOfInverts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived pushforward along a closed immersion of schemes

The pushforward `i_*` of modules along a closed immersion `i` is exact, so its right derived functor
is defined everywhere and is the functor which `i_*` induces on derived categories.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.mapDerivedCategoryPushforwardComp`: derived pushforward along a
  composite of closed immersions.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff`: for a closed
  immersion, `IsPseudoCoherentFromAfterPushforward i E m` says that `i_*E` is `m`-pseudo-coherent.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_comp_iff`: the case of a
  composite of two closed immersions.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_pushforward_mapDerivedCategory`: if
  `k_*𝒪_Y` is pseudo-coherent, then `k_*` preserves `m`-pseudo-coherence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}}

/-- For a closed immersion `i`, the functor from complexes to the derived category given by `i_*`
inverts quasi-isomorphisms. -/
theorem quasiIso_isInvertedBy_pushforward (i : X ⟶ Y) [IsClosedImmersion i] :
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)).IsInvertedBy
      ((pushforward i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) :=
  fun _ _ f hf ↦
    have : QuasiIso f := hf
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := Y.Modules) _).mpr inferInstance

/-- For a closed immersion `i`, the condition `IsPseudoCoherentFromAfterPushforward i E m` says that
`i_*E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFromAfterPushforward_iff (i : X ⟶ Y) [IsClosedImmersion i]
    (E : DerivedCategory X.Modules) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward i E m ↔
      RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace)
        ((pushforward i).mapDerivedCategory.obj E) m := by
  have hW := quasiIso_isInvertedBy_pushforward i
  constructor
  · rintro ⟨K, ⟨e⟩, c, hc, hpc⟩
    have iso : c.pt ≅ (pushforward i).mapDerivedCategory.obj E :=
      hc.isoObjOfInverts hW ≪≫ ((pushforward i).mapDerivedCategoryFactors.app K).symm ≪≫
        (pushforward i).mapDerivedCategory.mapIso e
    exact hpc.of_iso iso
  · intro h
    have iso : (pushforward i).mapDerivedCategory.obj E ≅
        ((pushforward i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj
          (DerivedCategory.Q.objPreimage E) :=
      (pushforward i).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
        (pushforward i).mapDerivedCategoryFactors.app _
    exact ⟨DerivedCategory.Q.objPreimage E, ⟨DerivedCategory.Q.objObjPreimageIso E⟩,
      Functor.valueCoconeOfInverts _ _ hW _,
      Functor.isRightDerivedValueAt_valueCoconeOfInverts _ _ hW _, h.of_iso iso⟩

/-- The derived pushforward along the composite of two closed immersions is the composite of the
derived pushforwards. -/
def mapDerivedCategoryPushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) [IsClosedImmersion f]
    [IsClosedImmersion g] :
    (pushforward f).mapDerivedCategory ⋙ (pushforward g).mapDerivedCategory ≅
      (pushforward (f ≫ g)).mapDerivedCategory :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (pushforwardComp f g)

/-- For closed immersions `i : X ⟶ Y` and `k : Y ⟶ Z`, the condition for `i ≫ k` says that
`k_*(i_*E)` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFromAfterPushforward_comp_iff (i : X ⟶ Y) (k : Y ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion k] (E : DerivedCategory X.Modules) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward (i ≫ k) E m ↔
      RingedSpace.IsPseudoCoherentFrom (X := Z.toRingedSpace)
        ((pushforward k).mapDerivedCategory.obj
          ((pushforward i).mapDerivedCategory.obj E)) m :=
  (isPseudoCoherentFromAfterPushforward_iff _ E m).trans
    ⟨fun h ↦ h.of_iso ((mapDerivedCategoryPushforwardComp i k).app E).symm,
      fun h ↦ h.of_iso ((mapDerivedCategoryPushforwardComp i k).app E)⟩

/-- Let `k : Y ⟶ Z` be a closed immersion of schemes such that `k_*𝒪_Y` is a pseudo-coherent
`𝒪_Z`-module. Then `k_*` preserves `m`-pseudo-coherence. -/
@[sga "6 III 1.1.1" "Necessity clause", sga "6 III 2.5" "special case"]
theorem isPseudoCoherentFrom_pushforward_mapDerivedCategory (k : Y ⟶ Z) [IsClosedImmersion k]
    (hO : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))))
    (m : ℤ) (A : DerivedCategory Y.Modules)
    (hA : RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) A m) :
    RingedSpace.IsPseudoCoherentFrom (X := Z.toRingedSpace)
      ((pushforward k).mapDerivedCategory.obj A) m :=
  RingedSpace.isPseudoCoherentFrom_derivedPushforwardOXMod k.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom k) hO m A hA

/-- Let `i : X ⟶ Y` and `k : Y ⟶ Z` be closed immersions of schemes such that `k_*𝒪_Y` is
pseudo-coherent. If `Ri_*E` is `m`-pseudo-coherent, then so is `R(i ≫ k)_*E`. -/
theorem IsPseudoCoherentFromAfterPushforward.comp (i : X ⟶ Y) (k : Y ⟶ Z) [IsClosedImmersion i]
    [IsClosedImmersion k]
    (hO : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))))
    {E : DerivedCategory X.Modules} {m : ℤ} (h : IsPseudoCoherentFromAfterPushforward i E m) :
    IsPseudoCoherentFromAfterPushforward (i ≫ k) E m :=
  (isPseudoCoherentFromAfterPushforward_comp_iff i k E m).2
    (isPseudoCoherentFrom_pushforward_mapDerivedCategory k hO m _
      ((isPseudoCoherentFromAfterPushforward_iff i E m).1 h))

end AlgebraicGeometry.Scheme.Modules

end
