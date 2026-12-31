/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictTarget.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StandardCoverGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.CohomologyOfSheaves.FromAffineSpace
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.RingedSpace.RestrictMorphism
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback

/-!
# Restriction of a closed immersion of schemes to an open subscheme of the target

Let `i : Z ⟶ Y` be a closed immersion of schemes, `W` an open subscheme of `Y`, and
`i|_W : i⁻¹W ⟶ W` the restriction of `i`. The derived pushforward of `E|_{i⁻¹W}` along `i|_W` is
`(Ri_*E)|_W`, so one is `m`-pseudo-coherent if and only if the other is.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor`: restriction to an open
  subscheme on derived categories, for ringed spaces and for schemes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_morphismRestrict_iff`:
  the comparison of pseudo-coherence over `W`.
* `AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict`:
  pseudo-coherence after pushforward passes to the restriction over `W`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open scoped AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-- The restriction of a morphism of schemes to an open subscheme of the target, as a morphism of
ringed spaces. -/
theorem restrictHom_eq_morphismRestrict {Z X : Scheme.{u}} (f : Z ⟶ X) (W : X.Opens) :
    restrictHom f.toLRSHom.toShHom W = (f ∣_ W).toLRSHom.toShHom := by
  refine (cancel_mono (X.toLocallyRingedSpace.toRingedSpace.ofRestrict W.isOpenEmbedding)).1 ?_
  rw [restrictHom_comp_ofRestrict]
  exact (congrArg (fun g : (f ⁻¹ᵁ W).toScheme ⟶ X ↦ g.toLRSHom.toShHom)
    (morphismRestrict_ι f W)).symm

/-- On derived categories of modules on a scheme, restriction to an open subspace is restriction
along the open immersion. -/
def derivedRestrictModulesIsoRestrictFunctor (Z : Scheme.{u}) (U : Z.Opens) :
    derivedRestrictModules Z.toRingedSpace U ≅
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory :=
  letI F : Z.Modules ⥤ U.toScheme.Modules := restrictModules.{u, u, u} Z.toRingedSpace U
  haveI : F.Additive := restrictModules_additive Z.toRingedSpace U
  haveI : PreservesFiniteLimits F := restrictModules_preservesFiniteLimits Z.toRingedSpace U
  haveI : PreservesFiniteColimits F := restrictModules_preservesFiniteColimits Z.toRingedSpace U
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F _
    (restrictModulesIsoRestrictFunctor Z U)

/-- Derived pushforwards along equal closed embeddings are isomorphic. -/
private theorem nonempty_derivedPushforwardOXMod_obj_iso {Z X : RingedSpace.{u, u}}
    {k k' : Z ⟶ X} (e : k = k') (hk : Topology.IsClosedEmbedding k.hom.base)
    (hk' : Topology.IsClosedEmbedding k'.hom.base) (A : DerivedCategory (OXMod.{u, u} Z)) :
    Nonempty ((derivedPushforwardOXMod k hk).obj A ≅ (derivedPushforwardOXMod k' hk').obj A) := by
  subst e
  exact ⟨Iso.refl _⟩

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (W : Y.Opens)
  (E : DerivedCategory Z.Modules) (m : ℤ)

/-- The derived pushforward of `E|_{i⁻¹W}` along `i|_W` is `m`-pseudo-coherent if and only if
`(Ri_*E)|_W` is. -/
theorem isPseudoCoherentFromAfterPushforward_morphismRestrict_iff :
    IsPseudoCoherentFromAfterPushforward (i ∣_ W)
        ((restrictFunctor (i ⁻¹ᵁ W).ι).mapDerivedCategory.obj E) m ↔
      RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace.restrict W.isOpenEmbedding)
        ((RingedSpace.derivedRestrictModules Y.toRingedSpace W).obj
          ((RingedSpace.derivedPushforwardOXMod i.toLRSHom.toShHom
            (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)).obj E)) m := by
  have hi := DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i
  have hiW := DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom (i ∣_ W)
  let e₁ := RingedSpace.derivedRestrictPushforwardObjIso i.toLRSHom.toShHom W hi E
  obtain ⟨e₂⟩ := RingedSpace.nonempty_derivedPushforwardOXMod_obj_iso
    (RingedSpace.restrictHom_eq_morphismRestrict i W)
    (RingedSpace.isClosedEmbedding_restrictHom i.toLRSHom.toShHom W hi) hiW
    ((RingedSpace.derivedRestrictModules Z.toRingedSpace (i ⁻¹ᵁ W)).obj E)
  let e₃ := (RingedSpace.derivedPushforwardOXMod (i ∣_ W).toLRSHom.toShHom hiW).mapIso
    ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor Z (i ⁻¹ᵁ W)).app E)
  rw [isPseudoCoherentFromAfterPushforward_iff]
  exact ⟨fun h ↦ ((h.of_iso e₃.symm).of_iso e₂.symm).of_iso e₁.symm,
    fun h ↦ ((h.of_iso e₁).of_iso e₂).of_iso e₃⟩

/-- If the derived pushforward of `E` along `i` is `m`-pseudo-coherent, then so is the derived
pushforward of `E|_{i⁻¹W}` along `i|_W`. -/
theorem IsPseudoCoherentFromAfterPushforward.morphismRestrict
    (h : IsPseudoCoherentFromAfterPushforward i E m) :
    IsPseudoCoherentFromAfterPushforward (i ∣_ W)
      ((restrictFunctor (i ⁻¹ᵁ W).ι).mapDerivedCategory.obj E) m :=
  (isPseudoCoherentFromAfterPushforward_morphismRestrict_iff i W E m).2
    (RingedSpace.isPseudoCoherentFrom_derivedRestrictModules (X := Y.toRingedSpace) _ m
      ((isPseudoCoherentFromAfterPushforward_iff i E m).1 h) W)

end AlgebraicGeometry.Scheme.Modules

end
