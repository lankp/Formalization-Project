/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DepthTwoReflexiveExtension/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Reflexive
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk

/-!
# The stalks of the restriction of a module to an open subscheme

The stalk of the restriction `F|_U` of a module to an open subscheme `U` at a point `x` is the stalk
of `F` at `x`, semilinearly over the isomorphism of the two local rings.

## Main definitions

* `restrictStalkSemilinearEquiv`: this isomorphism, over `Scheme.Opens.stalkIso`. As an isomorphism
  of abelian groups it is Mathlib's `Scheme.Modules.restrictStalkNatIso`.

## Implementation notes

A point of the open subscheme is written `x : U.toScheme`, since instance search finds the module
structure on the stalk in this form only.

## References

* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.SheafOfModules.SheafHomStalk

universe u

namespace DCAG.AlgebraicGeometry.DepthTwoReflexiveExtension

attribute [local instance 2000]
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### The stalk of a restriction -/

variable {X : Scheme.{u}}

/-- The germ of a scalar multiple is the scalar multiple of the germs, for the module structure on
the stalk that instance search finds for a module on a scheme. -/
theorem germ_smul_scheme {Y : Scheme.{u}} (M : Y.Modules) (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (r : Γ(Y, V)) (m : Γ(M, V)) :
    TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf V y hy (r • m)
      = Y.presheaf.germ V y hy r •
        TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf V y hy m :=
  PresheafOfModules.germ_smul (R := Y.presheaf) M.val y V hy r m

/-- The scalar action on sections of `F.restrict U.ι` is that of `F` on the image open subset. -/
theorem restrict_smul (U : X.Opens) (F : X.Modules) (V : U.toScheme.Opens)
    (r : Γ(U.toScheme, V)) (m : Γ(F.restrict U.ι, V)) :
    @SMul.smul _ _ ((F.restrict U.ι).val.obj (Opposite.op V)).isModule.toSMul r m =
      @SMul.smul _ _ (F.val.obj (Opposite.op (U.ι ''ᵁ V))).isModule.toSMul r m := by
  change @SMul.smul _ _ (F.val.obj (Opposite.op (U.ι ''ᵁ V))).isModule.toSMul
    ((U.ι.appIso V).inv r) m = _
  exact congrArg (fun φ : Γ(U.toScheme, V) ⟶ Γ(X, U.ι ''ᵁ V) ↦
    @SMul.smul _ _ (F.val.obj (Opposite.op (U.ι ''ᵁ V))).isModule.toSMul
      ((ConcreteCategory.hom φ) r) m) (congrArg Iso.inv (Scheme.Opens.ι_appIso U V))

/-- **The stalk of the restriction of a module to an open subscheme is the stalk of the
module**, semilinearly over the identification of the two local rings. -/
noncomputable def restrictStalkSemilinearEquiv (U : X.Opens) (F : X.Modules) (x : U.toScheme) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (F.restrict U.ι).val.presheaf x ≃ₛₗ[
      ((U.stalkIso x).commRingCatIsoToRingEquiv :
        U.toScheme.presheaf.stalk x →+* X.presheaf.stalk x.1)]
      TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x.1 := by
  let e : TopCat.Presheaf.stalk (C := Ab.{u}) (F.restrict U.ι).val.presheaf x ≃+
      TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x.1 :=
    ((Scheme.Modules.restrictStalkNatIso U.ι x).app F).addCommGroupIsoToAddEquiv
  refine { __ := e, map_smul' := fun r m ↦ ?_ }
  obtain ⟨V, hxV, r₀, hr⟩ := U.toScheme.presheaf.exists_germ_eq r
  obtain ⟨W, hxW, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq (F.restrict U.ι).val.presheaf m
  have hx : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  let r₁ : Γ(U.toScheme, V ⊓ W) := U.toScheme.presheaf.map (homOfLE inf_le_left).op r₀
  let m₁ : Γ(F.restrict U.ι, V ⊓ W) :=
    (F.restrict U.ι).val.presheaf.map (homOfLE inf_le_right).op m₀
  have hr₁ : U.toScheme.presheaf.germ (V ⊓ W) x hx r₁ = r := (U.toScheme.presheaf.germ_res_apply
      (homOfLE inf_le_left) x hx r₀).trans hr
  have hm₁ : TopCat.Presheaf.germ (F.restrict U.ι).val.presheaf (V ⊓ W) x hx m₁ = m :=
    (TopCat.Presheaf.germ_res_apply (F.restrict U.ι).val.presheaf
      (homOfLE inf_le_right) x hx m₀).trans hm
  rw [← hr₁, ← hm₁, ← germ_smul_scheme (F.restrict U.ι) (V ⊓ W) x hx r₁ m₁]
  have he (n : Γ(F.restrict U.ι, V ⊓ W)) :
      e (TopCat.Presheaf.germ (F.restrict U.ι).val.presheaf (V ⊓ W) x hx n) =
        TopCat.Presheaf.germ F.val.presheaf (U.ι ''ᵁ (V ⊓ W)) x.1 ⟨x, hx, rfl⟩ n :=
    congrArg (fun f ↦ (ConcreteCategory.hom f) n)
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app U.ι x F hx)
  change e _ = (U.stalkIso x).hom _ • e _
  rw [he, he]
  have hr₂ := congrArg (fun f ↦ (ConcreteCategory.hom f) r₁) (U.germ_stalkIso_hom x hx)
  change (U.stalkIso x).hom (U.toScheme.presheaf.germ (V ⊓ W) x hx r₁) =
    X.presheaf.germ (U.ι ''ᵁ (V ⊓ W)) x.1 ⟨x, hx, rfl⟩ r₁ at hr₂
  rw [hr₂]
  exact (congrArg (fun n ↦ TopCat.Presheaf.germ F.val.presheaf
    (U.ι ''ᵁ (V ⊓ W)) x.1 ⟨x, hx, rfl⟩ n) (restrict_smul U F (V ⊓ W) r₁ m₁)).trans
      (PresheafOfModules.germ_smul (R := X.presheaf) F.val x.1 (U.ι ''ᵁ (V ⊓ W)) ⟨x, hx, rfl⟩ r₁ m₁)

end DCAG.AlgebraicGeometry.DepthTwoReflexiveExtension

end
