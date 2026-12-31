/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/SubmoduleKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.Injectivity
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# The kernel of a morphism of modules on a scheme as a subsheaf

Let `f : M ⟶ N` be a morphism of modules on a scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.kerMod`: the subsheaf of `M` of the sections that `f`
  sends to zero.
* `DCAG.AlgebraicGeometry.IdealPowerColimit.kerInclusion`: its inclusion into `M`.
* `DCAG.AlgebraicGeometry.IdealPowerColimit.kerIsLimit`,
  `DCAG.AlgebraicGeometry.IdealPowerColimit.kerIso`: it is a kernel of `f`.

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerColimit.isQuasicoherent_kerMod`: it is quasi-coherent if `M` and
  `N` are.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` has its own instance of a category, equal to that of
`SheafOfModules` after unfolding.  Three arguments below therefore give the category explicitly.

## References

* [Stacks Project, Tag 01AP](https://stacks.math.columbia.edu/tag/01AP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-- The subsheaf of `M` of the sections that `f : M ⟶ N` sends to zero. -/
noncomputable abbrev kerMod {M N : X.Modules} (f : M ⟶ N) : X.Modules :=
  subMod (SheafOfModules.Submodule.ker f)

/-- The inclusion of `kerMod f` into `M`. -/
noncomputable abbrev kerInclusion {M N : X.Modules} (f : M ⟶ N) : kerMod f ⟶ M :=
  (SheafOfModules.Submodule.ker f).ι

/-- The inclusion of `kerMod f` followed by `f` is zero. -/
@[reassoc (attr := simp)]
theorem kerInclusion_comp {M N : X.Modules} (f : M ⟶ N) : kerInclusion f ≫ f = 0 :=
  SheafOfModules.Submodule.ker_ι_comp f

/-- The inclusion of `kerMod f` is a monomorphism. -/
instance mono_kerInclusion {M N : X.Modules} (f : M ⟶ N) : Mono (kerInclusion f) :=
  have hm : @Mono (SheafOfModules.{u} X.ringCatSheaf) _ _ _
      (SheafOfModules.Submodule.ker f).ι :=
    Functor.mono_of_mono_map (SheafOfModules.forget X.ringCatSheaf)
      (inferInstanceAs (Mono (SheafOfModules.Submodule.ker f).toSubmodule.ι))
  ⟨fun g h e ↦ hm.right_cancellation g h e⟩

/-- The inclusion of `kerMod f` is a kernel of `f`. -/
noncomputable def kerIsLimit {M N : X.Modules} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerInclusion f) (kerInclusion_comp f)) :=
  KernelFork.IsLimit.ofι' _ _ fun {P} k hk ↦
    ⟨(SheafOfModules.Submodule.ker f).factorThru k fun W x ↦
        (SheafOfModules.Submodule.mem_ker f W _).2 (by
          rw [show PresheafOfModules.Hom.app f.val W (PresheafOfModules.Hom.app k.val W x)
            = PresheafOfModules.Hom.app (k ≫ f).val W x from rfl, hk]; rfl),
      (SheafOfModules.Submodule.ker f).factorThru_ι k _⟩

/-- The isomorphism of `kerMod f` with the kernel of `f`. -/
noncomputable def kerIso {M N : X.Modules} (f : M ⟶ N) : kerMod f ≅ kernel f :=
  IsLimit.conePointUniqueUpToIso (kerIsLimit f) (limit.isLimit (parallelPair f 0))

/-- The subsheaf `kerMod f` is quasi-coherent if `M` and `N` are. -/
instance isQuasicoherent_kerMod {M N : X.Modules} (f : M ⟶ N) [M.IsQuasicoherent]
    [N.IsQuasicoherent] : (kerMod f).IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (@Iso.mk (SheafOfModules.{u} X.ringCatSheaf) _ _ _ (kerIso f).inv (kerIso f).hom
      (kerIso f).inv_hom_id (kerIso f).hom_inv_id)
    (inferInstanceAs (kernel f).IsQuasicoherent)

end DCAG.AlgebraicGeometry.IdealPowerColimit

end

end
