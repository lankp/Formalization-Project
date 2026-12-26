/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukai.Duality.TorLocus.ProjectiveCoproducts
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
import FourierMukai.WeakApproximability.AlgebraicSpace.LocallySmall

/-!
# The localizing argument for natural transformations out of `D_qc(Z)`

Let `Z` be a quasi-compact and quasi-separated algebraic space.  A natural transformation between
triangulated functors out of `D_qc(Z)` which respect coproducts is invertible as soon as it is
invertible at every compact object: `D_qc(Z)` is compactly generated (Stacks 09IY), so a localizing
subcategory containing the compact objects is everything (Stacks 09SN, AxiomMath's
`isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`).

## Main results

* `FourierMukai.Duality.isIso_of_isIso_app_of_isCompactObject`

## References

* [Stacks, Tags 09IY and 09SN]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.WeakApproximability

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **The localizing argument** (Stacks 09SN): for `Z` quasi-compact and quasi-separated, a
natural transformation `τ : F ⟶ G` between triangulated functors `D_qc(Z) ⥤ D_qc(W)` which
respect coproducts is invertible as soon as it is invertible at every compact object. -/
theorem isIso_of_isIso_app_of_isCompactObject {Z W : AlgebraicSpaces B S hS}
    (hZqc : IsQuasiCompactSpace B S hS Z.1) (hZqs : IsAbsolutelyQuasiSeparated B S hS hZ Z.1)
    {F G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] (τ : F ⟶ G)
    (hτ : ∀ E, IsCompactObject.{u} E → IsIso (τ.app E)) : IsIso τ := by
  have := AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS Z.1
    Z.2
  have := locallySmall_qcohDerived Z
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS hZ Z hZqc hZqs
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => M) = ObjectProperty.singleton M := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  have hgen' : ∀ K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      ((ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => M)).shiftClosure ℤ).rightOrthogonal K →
        IsZero K := by
    rw [heq]
    exact hMgen
  have : ∀ K, IsIso (τ.app K) := fun K =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      τ (fun _ : PUnit.{u + 1} => M) (fun _ => hMc) hgen'
      (fun _ n => hτ _ (isCompactObject_shift hMc n)) K
  exact NatIso.isIso_of_isIso_app _

end FourierMukai.Duality

#print axioms FourierMukai.Duality.isIso_of_isIso_app_of_isCompactObject
