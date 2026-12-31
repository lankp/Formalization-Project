/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineCrossing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Categories.Functor.NatIsoMonoEpi
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
import Preliminaries.DerivedCategories.DerivableOfInverts
import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CohomologyOfSheaves.FromAffineSpace
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Pseudo-coherence along isomorphisms and on affine schemes

The `m`-pseudo-coherence of objects of derived categories of modules on schemes is invariant under
isomorphisms of schemes. For quasi-coherent modules on affine schemes, in degree zero, it is the
`m`-pseudo-coherence of modules over a ring.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pushforwardUnitIso`: `k_*𝒪_Y ≅ 𝒪_Z` for an isomorphism
  `k : Y ⟶ Z`.
* `AlgebraicGeometry.Scheme.Modules.mapDerivedCategoryPushforwardInv`: `(k⁻¹)_*k_*` is the identity
  on the derived category of `Y`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_pushforward_isIso_iff`: `k_*A` is
  `m`-pseudo-coherent if and only if `A` is.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_tilde_iff`: `N^~` is
  `m`-pseudo-coherent if and only if `N` is.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_specMap_tilde_iff`: for a
  closed immersion `Spec S ⟶ Spec R`, the derived pushforward of `N^~` is `m`-pseudo-coherent if and
  only if `N` is so as an `R`-module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

/-- Restriction along an isomorphism `k` of schemes, followed by restriction along its inverse, is
the identity. -/
def restrictFunctorCompInvIso {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k] :
    restrictFunctor k ⋙ restrictFunctor (inv k) ≅ 𝟭 Z.Modules :=
  (restrictFunctorComp (inv k) k).symm ≪≫ restrictFunctorCongr (IsIso.inv_hom_id k) ≪≫
    restrictFunctorId

/-- For an isomorphism `k : Y ⟶ Z` of schemes, `k_*𝒪_Y ≅ 𝒪_Z`. -/
def pushforwardUnitIso {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k] :
    (pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit Z.ringCatSheaf :=
  (restrictFunctorCompInvIso k).symm.app _ ≪≫
    (restrictFunctor (inv k)).mapIso
      ((restrictFunctorAdjCounitIso k).app _ ≪≫ (restrictUnitIso k).symm) ≪≫
    (restrictFunctorCompInvIso k).app _

end Scheme.Modules

namespace RingedSpace

/-- The structure sheaf of a scheme is pseudo-coherent. -/
theorem isPseudoCoherent_singleFunctor_unit (Z : Scheme.{u}) :
    IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (SheafOfModules.unit Z.ringCatSheaf)) :=
  ⟨(CochainComplex.singleFunctor Z.Modules 0).obj (structureModule Z.toRingedSpace),
    isPseudoCoherentComplex_of_isStrictlyPerfect
      (isStrictlyPerfect_single (isDirectSummandOfFiniteFree_structureModule _) 0),
    ⟨((DerivedCategory.singleFunctorIsoCompQ Z.Modules 0).app _).symm⟩⟩

/-- For an isomorphism `k : Y ⟶ Z` of schemes, `k_*𝒪_Y` is pseudo-coherent. -/
theorem isPseudoCoherent_singleFunctor_pushforward_unit {Y Z : Scheme.{u}} (k : Y ⟶ Z)
    [IsIso k] :
    IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((Scheme.Modules.pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))) :=
  (isPseudoCoherent_singleFunctor_unit Z).of_iso
    ((DerivedCategory.singleFunctor Z.Modules 0).mapIso
      (Scheme.Modules.pushforwardUnitIso k)).symm

end RingedSpace

namespace Scheme.Modules

/-- For an isomorphism `k` of schemes, `(k⁻¹)_*k_*` is the identity on derived categories. -/
def mapDerivedCategoryPushforwardInv {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k] :
    (pushforward k).mapDerivedCategory ⋙ (pushforward (inv k)).mapDerivedCategory ≅
      𝟭 (DerivedCategory Y.Modules) :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _
      (pushforwardComp k (inv k) ≪≫ pushforwardCongr (IsIso.hom_inv_id k) ≪≫ pushforwardId Y) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso

/-- For an isomorphism `k : Y ⟶ Z` of schemes, `k_*A` is `m`-pseudo-coherent if and only if `A`
is. -/
theorem isPseudoCoherentFrom_pushforward_isIso_iff {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k]
    (A : DerivedCategory Y.Modules) (m : ℤ) :
    RingedSpace.IsPseudoCoherentFrom (X := Z.toRingedSpace)
        ((pushforward k).mapDerivedCategory.obj A) m ↔
      RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) A m :=
  ⟨fun h ↦ (isPseudoCoherentFrom_pushforward_mapDerivedCategory (inv k)
      (RingedSpace.isPseudoCoherent_singleFunctor_pushforward_unit (inv k)) m _ h).of_iso
        ((mapDerivedCategoryPushforwardInv k).app A),
    isPseudoCoherentFrom_pushforward_mapDerivedCategory k
      (RingedSpace.isPseudoCoherent_singleFunctor_pushforward_unit k) m A⟩

/-- For an isomorphism `b` of the target of a closed immersion `i`, the conditions for `i ≫ b` and
for `i` are equivalent. -/
theorem isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff {X Y Y' : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (b : Y ⟶ Y') [IsIso b] (E : DerivedCategory X.Modules)
    (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward (i ≫ b) E m ↔
      IsPseudoCoherentFromAfterPushforward i E m := by
  rw [isPseudoCoherentFromAfterPushforward_comp_iff, isPseudoCoherentFromAfterPushforward_iff]
  exact isPseudoCoherentFrom_pushforward_isIso_iff b _ m

/-- For an isomorphism `a` onto the source of a closed immersion `i`, the condition for `a ≫ i` and
`E` is the condition for `i` and `a_*E`. -/
theorem isPseudoCoherentFromAfterPushforward_precomp_isIso_iff {X' X Y : Scheme.{u}}
    (a : X' ⟶ X) [IsIso a] (i : X ⟶ Y) [IsClosedImmersion i] (E : DerivedCategory X'.Modules)
    (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward (a ≫ i) E m ↔
      IsPseudoCoherentFromAfterPushforward i ((pushforward a).mapDerivedCategory.obj E) m := by
  rw [isPseudoCoherentFromAfterPushforward_comp_iff, isPseudoCoherentFromAfterPushforward_iff]

end Scheme.Modules

namespace RingedSpace

/-- An `R`-module `N` is `m`-pseudo-coherent if and only if the `𝒪_{Spec R}`-module `N^~` is, both
in degree zero. This is the case of one module of [Stacks, Tag 08E7]. -/
theorem isPseudoCoherentFrom_singleFunctor_tilde_iff {R : CommRingCat.{u}}
    (N : ModuleCat.{u} R) (m : ℤ) :
    IsPseudoCoherentFrom (X := (Spec R).toRingedSpace)
        ((DerivedCategory.singleFunctor (Spec R).Modules 0).obj ((tilde.functor R).obj N)) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) m := by
  have e₁ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N :=
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app N).symm
  have e₂ : DerivedCategory.Q.obj (DCAG.AffineTilde.tildeComplex
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N)) ≅
      (DerivedCategory.singleFunctor (Spec R).Modules 0).obj ((tilde.functor R).obj N) :=
    DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (tilde.functor R)
          (ComplexShape.up ℤ) 0).app N) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (Spec R).Modules 0).app _).symm
  exact ⟨fun h ↦
      (DCAG.AffineTilde.isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex _ m
        (h.of_iso e₂.symm)).of_iso e₁,
    fun h ↦
      (DCAG.AffineTilde.isPseudoCoherentFrom_tildeComplex _ m (h.of_iso e₁.symm)).of_iso e₂⟩

end RingedSpace

namespace Scheme.Modules

/-- Let `φ : R ⟶ S` be a homomorphism of rings such that `Spec φ` is a closed immersion, and let `N`
be an `S`-module. The derived pushforward of `N^~` along `Spec φ` is `m`-pseudo-coherent if and only
if `N` is `m`-pseudo-coherent as an `R`-module. -/
theorem isPseudoCoherentFromAfterPushforward_specMap_tilde_iff {R S : CommRingCat.{u}}
    (φ : R ⟶ S) [IsClosedImmersion (Spec.map φ)] (N : ModuleCat.{u} S) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward (Spec.map φ)
        ((DerivedCategory.singleFunctor (Spec S).Modules 0).obj ((tilde.functor S).obj N)) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          ((ModuleCat.restrictScalars φ.hom).obj N)) m := by
  have e : (pushforward (Spec.map φ)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (Spec S).Modules 0).obj ((tilde.functor S).obj N)) ≅
      (DerivedCategory.singleFunctor (Spec R).Modules 0).obj
        ((tilde.functor R).obj ((ModuleCat.restrictScalars φ.hom).obj N)) :=
    ((pushforward (Spec.map φ)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor (Spec R).Modules 0).mapIso
        ((pushforwardTildeIso R S φ).app N)
  rw [isPseudoCoherentFromAfterPushforward_iff,
    ← RingedSpace.isPseudoCoherentFrom_singleFunctor_tilde_iff]
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end Scheme.Modules

end AlgebraicGeometry

end
