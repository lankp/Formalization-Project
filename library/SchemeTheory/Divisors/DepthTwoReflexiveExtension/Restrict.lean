/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DepthTwoReflexiveExtension/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.MorphismsOfSchemes.AlgebraPullbackQcoh.UnitStalk
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Divisors.Reflexive.DualMap
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.MoreOnAlgebra.Reflexive
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOfModules.StalkFiniteType.RingCatStalk
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationQuotient.Defs
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Mathlib.AlgebraicGeometry.FunctionField
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Reflexivity restricts to an open subscheme, and is local on an open cover

Reflexivity of a coherent module on a locally Noetherian scheme is a stalkwise condition:
`ReflexiveStalkCriterion.isReflexive_of_forall_isReflexive_stalk` gives one direction and
`DepthTwoReflexiveExtension.isReflexive_stalk_of_isReflexive` the other, and coherence supplies
the two finite-presentation hypotheses both of them need -- for `F` directly, and for `F^∨`
through coherence of a dual, which is
`InternalHomLocalKernel.isCoherent_dualSheaf`.

So the two statements of this file are both consequences of one geometric fact: the stalk of the
restriction of a module to an open subscheme *is* the stalk of the module, semilinearly over the
identification of the two local rings.  Mathlib's `Scheme.Modules.restrictStalkNatIso` compares
the two stalks only as abelian groups; `restrictStalkSemilinearEquiv` upgrades it, and the
semilinear transport of `Module.IsReflexive` then runs in both directions.

## Main definitions

* `restrictStalkSemilinearEquiv`: the stalk of `F|_U` at `x` is the stalk of `F` at `x`,
  semilinearly over `Scheme.Opens.stalkIso`.

## Implementation notes

**Two spellings of a point of an open subscheme, and only one of them works.**  The module
structure on the stalk of a module on `U.toScheme` over the local ring there is found by instance
search for a point written `x : U.toScheme`, and is *not* found for the same point written
`x : U` -- this holds for `Module (U.toScheme.presheaf.stalk x) ...` and equally for the
`modStalk`/`ringStalk` spelling of `DCAG.SheafOfModules.SheafHomStalk`.  Every statement here
therefore binds its point at `U.toScheme`.  For the same reason the two transport lemmas take
their `Module.IsReflexive` input as an explicit argument rather than an instance: the stalk
criteria state it at the `modStalk`/`ringStalk` spelling and the transport needs it at the
`TopCat.Presheaf.stalk` spelling, and the two are interchangeable by definitional unfolding but
not by instance search.

**`germ_smul_scheme`.** Mathlib's `PresheafOfModules.germ_smul` is stated for a presheaf of
modules over a presheaf of commutative rings; on a scheme, the module structure instance search
actually finds on a stalk is `DCAG.StalkFreeBridge.instModuleStalk`, and the two agree
definitionally but not syntactically, so `rw` cannot use the Mathlib lemma directly.
`germ_smul_scheme` restates it at the instance a scheme-level goal carries.

**No `backward.isDefEq.respectTransparency` escape is needed.**  The library's proof of Tag 0EBJ
proves the same stalk comparison under that option; writing the local sections of the restriction
at the `Γ(F|_U, V)` spelling rather than at `(F|_U).val.presheaf.obj (op V)` removes the need for
it, because that is the spelling at which the scalar action on sections elaborates.

No tag is attached.  `isReflexive_restrict` is the open-immersion instance of Tag 0EBF's
reflexivity label, which the source states for an arbitrary flat morphism, so it is not a
covering set for that label; and the pair of stalk criteria covers only two of the three
conditions of Tag 0AY3.

## References

* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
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

/-- The germ of a scalar multiple, stated at the module structure on the stalk that instance
search on a scheme actually finds (`DCAG.StalkFreeBridge.instModuleStalk`, which is Mathlib's
presheaf-of-modules instance named at the `AlgebraicGeometry.Scheme.Modules` spelling).  Stating
it at that instance is what makes it usable by `rw`. -/
theorem germ_smul_scheme {Y : Scheme.{u}} (M : Y.Modules) (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (r : Γ(Y, V)) (m : Γ(M, V)) :
    TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf V y hy (r • m)
      = Y.presheaf.germ V y hy r •
        TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf V y hy m :=
  PresheafOfModules.germ_smul (R := Y.presheaf) M.val y V hy r m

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
  refine { __ := e, map_smul' := ?_ }
  intro r m
  obtain ⟨V, hxV, r₀, hr⟩ := U.toScheme.presheaf.exists_germ_eq r
  obtain ⟨W, hxW, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq
    (F.restrict U.ι).val.presheaf m
  have hx : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  let r₁ : Γ(U.toScheme, V ⊓ W) :=
    U.toScheme.presheaf.map (homOfLE (show V ⊓ W ≤ V from inf_le_left)).op r₀
  let m₁ : Γ(F.restrict U.ι, V ⊓ W) :=
    (F.restrict U.ι).val.presheaf.map (homOfLE (show V ⊓ W ≤ W from inf_le_right)).op m₀
  have hr₁ : U.toScheme.presheaf.germ (V ⊓ W) x hx r₁ = r :=
    (U.toScheme.presheaf.germ_res_apply
      (homOfLE (show V ⊓ W ≤ V from inf_le_left)) x hx r₀).trans hr
  have hm₁ : TopCat.Presheaf.germ (F.restrict U.ι).val.presheaf (V ⊓ W) x hx m₁ = m :=
    (TopCat.Presheaf.germ_res_apply (F.restrict U.ι).val.presheaf
      (homOfLE (show V ⊓ W ≤ W from inf_le_right)) x hx m₀).trans hm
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
  have hsmul :
      @SMul.smul _ _ ((F.restrict U.ι).val.obj (Opposite.op (V ⊓ W))).isModule.toSMul
          r₁ m₁ =
        @SMul.smul _ _ (F.val.obj (Opposite.op (U.ι ''ᵁ (V ⊓ W)))).isModule.toSMul
          r₁ m₁ := by
    change @SMul.smul _ _
      (F.val.obj (Opposite.op (U.ι ''ᵁ (V ⊓ W)))).isModule.toSMul
      ((U.ι.appIso (V ⊓ W)).inv r₁) m₁ = _
    rw [Scheme.Opens.ι_appIso]
    rfl
  exact (congrArg (fun n ↦ TopCat.Presheaf.germ F.val.presheaf
    (U.ι ''ᵁ (V ⊓ W)) x.1 ⟨x, hx, rfl⟩ n) hsmul).trans
      (PresheafOfModules.germ_smul (R := X.presheaf) F.val x.1
        (U.ι ''ᵁ (V ⊓ W)) ⟨x, hx, rfl⟩ r₁ m₁)

end DCAG.AlgebraicGeometry.DepthTwoReflexiveExtension

end
