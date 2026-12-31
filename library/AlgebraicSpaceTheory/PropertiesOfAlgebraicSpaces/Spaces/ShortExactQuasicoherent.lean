/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ShortExactQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts

/-!
# Quasi-coherence of the middle term of a short exact sequence

## Main results

* `SheafOfModules.exact_val_app_of_isKernelIso`: the sections of a kernel are the kernel on
  sections.
* `SheafOfModules.exact_val_app_of_shortExact`: the sections of a short exact sequence are exact in
  the middle.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_shortExact_X₂`: the middle term of a short
  exact sequence is cartesian on affine charts if the two others are and the second map is
  surjective on their sections.
* `AlgebraicGeometry.Space.isQuasicoherent_middle_of_shortExact`: the middle term of a short exact
  sequence is quasi-coherent if the two others are and the second map is surjective on the sections
  over affine charts.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-! ### Sections of a short exact sequence of sheaves of modules -/

/-- An isomorphism of sheaves of modules is bijective on sections. -/
theorem bijective_iso_hom_val_app {M N : SheafOfModules.{m} R} (e : M ≅ N) (X : Cᵒᵖ) :
    Function.Bijective (e.hom.val.app X) :=
  have : IsIso (e.hom.val.app X) :=
    inferInstanceAs (IsIso ((SheafOfModules.evaluation.{m} R X).map e.hom))
  ConcreteCategory.bijective_of_isIso (e.hom.val.app X)

/-- The value of `ι` on a section, if `e` identifies `ι` with the inclusion of a kernel. -/
theorem val_app_eq_of_isKernelIso {K M N : SheafOfModules.{m} R} {ι : K ⟶ M} {b : M ⟶ N}
    (e : K ≅ kernel b) (he : e.hom ≫ kernel.ι b = ι) (X : Cᵒᵖ) (x : K.val.obj X) :
    ι.val.app X x = (kernel.ι b).val.app X (e.hom.val.app X x) :=
  (congrFun (congrArg (fun g ↦ (ConcreteCategory.hom g : _ → _))
    (congrArg (fun φ ↦ (SheafOfModules.Hom.val φ).app X) he)) x).symm

/-- A kernel is injective on sections. -/
theorem injective_val_app_of_isKernelIso {K M N : SheafOfModules.{m} R} {ι : K ⟶ M} {b : M ⟶ N}
    (e : K ≅ kernel b) (he : e.hom ≫ kernel.ι b = ι) (X : Cᵒᵖ) :
    Function.Injective (ι.val.app X) := fun x y hxy ↦
  (bijective_iso_hom_val_app e X).1 (DCAG.SheafOfModules.injective_app_kernel_ι b X
    ((val_app_eq_of_isKernelIso e he X x).symm.trans
      (hxy.trans (val_app_eq_of_isKernelIso e he X y))))

/-- The sections of a kernel are the kernel on sections. -/
theorem exact_val_app_of_isKernelIso {K M N : SheafOfModules.{m} R} {ι : K ⟶ M} {b : M ⟶ N}
    (e : K ≅ kernel b) (he : e.hom ≫ kernel.ι b = ι) (X : Cᵒᵖ) :
    Function.Exact (ι.val.app X) (b.val.app X) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (exact_kernel_ι_val_app b X y).mp hy
    obtain ⟨w, hw⟩ := (bijective_iso_hom_val_app e X).2 z
    exact ⟨w, by rw [val_app_eq_of_isKernelIso e he X w, hw, hz]⟩
  · rintro ⟨w, rfl⟩
    rw [val_app_eq_of_isKernelIso e he X w]
    exact (exact_kernel_ι_val_app b X _).mpr ⟨_, rfl⟩

variable [Balanced (SheafOfModules.{m} R)]

/-- The first term of a short exact sequence is the kernel of its second map. -/
theorem exists_isKernelIso_of_shortExact {T : ShortComplex (SheafOfModules.{m} R)}
    (hT : T.ShortExact) : ∃ e : T.X₁ ≅ kernel T.g, e.hom ≫ kernel.ι T.g = T.f := by
  exact ⟨_, IsLimit.conePointUniqueUpToIso_hom_comp hT.fIsKernel (kernelIsKernel T.g)
    WalkingParallelPair.zero⟩

/-- The first map of a short exact sequence is injective on sections. -/
theorem injective_f_val_app_of_shortExact {T : ShortComplex (SheafOfModules.{m} R)}
    (hT : T.ShortExact) (X : Cᵒᵖ) : Function.Injective (T.f.val.app X) :=
  let ⟨e, he⟩ := exists_isKernelIso_of_shortExact hT
  injective_val_app_of_isKernelIso e he X

/-- The sections of a short exact sequence are exact in the middle. -/
theorem exact_val_app_of_shortExact {T : ShortComplex (SheafOfModules.{m} R)}
    (hT : T.ShortExact) (X : Cᵒᵖ) : Function.Exact (T.f.val.app X) (T.g.val.app X) :=
  let ⟨e, he⟩ := exists_isKernelIso_of_shortExact hT
  exact_val_app_of_isKernelIso e he X

end SheafOfModules

namespace AlgebraicGeometry.Space

/-! ### The commutative-algebra step for the middle term -/

/-- The base change map of the middle term of a sequence of modules is bijective if those of the two
others are. -/
theorem bijective_baseChange_of_shortExact_middle
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {G G' G'' : Type*} [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
    [AddCommGroup G''] [Module R G'']
    {G₁ G₁' G₁'' : Type*} [AddCommGroup G₁] [Module A G₁] [AddCommGroup G₁'] [Module A G₁']
    [AddCommGroup G₁''] [Module A G₁'']
    {φU : G →ₗ[R] G'} {πU : G' →ₗ[R] G''} {φV : G₁ →ₗ[A] G₁'} {πV : G₁' →ₗ[A] G₁''}
    {cG : TensorProduct R A G →ₗ[A] G₁} {cG' : TensorProduct R A G' →ₗ[A] G₁'}
    {cG'' : TensorProduct R A G'' →ₗ[A] G₁''}
    (hπU : Function.Surjective πU) (hexU : Function.Exact φU πU)
    (hφV : Function.Injective φV) (hexV : Function.Exact φV πV)
    (hsqG : ∀ z, φV (cG z) = cG' (LinearMap.lTensor A φU z))
    (hsqG' : ∀ z, πV (cG' z) = cG'' (LinearMap.lTensor A πU z))
    (hcG : Function.Bijective cG) (hcG'' : Function.Bijective cG'') :
    Function.Bijective cG' := by
  have hexA : Function.Exact (LinearMap.lTensor A φU) (LinearMap.lTensor A πU) :=
    _root_.lTensor_exact A hexU hπU
  refine ⟨(injective_iff_map_eq_zero cG').2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · have h2 : LinearMap.lTensor A πU z = 0 :=
      (map_eq_zero_iff _ hcG''.1).1 (by rw [← hsqG' z, hz, map_zero])
    obtain ⟨w, hw⟩ := (hexA z).mp h2
    have hw0 : w = 0 :=
      (map_eq_zero_iff _ hcG.1).1
        ((map_eq_zero_iff _ hφV).1 (by rw [hsqG w, hw, hz]))
    rw [← hw, hw0, map_zero]
  · obtain ⟨t, ht⟩ := hcG''.2 (πV y)
    obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective A hπU t
    obtain ⟨x, hx⟩ := (hexV (y - cG' z)).mp (by rw [map_sub, hsqG' z, hz, ht, sub_self])
    obtain ⟨w, hw⟩ := hcG.2 x
    exact ⟨z + LinearMap.lTensor A φU w, by rw [map_add, ← hsqG w, hw, hx, add_sub_cancel]⟩

/-! ### The base change criterion along a short exact sequence -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The base change map of the sections of the middle term of a short exact sequence is bijective if
those of the two others are and the second map is surjective on sections. -/
theorem bijective_sectionsBaseChange_shortExact_X₂
    (T : ShortComplex (Modules.{u, u} B S hS F hF)) (hT : T.ShortExact)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hgU : Function.Surjective (T.g.val.app (op U)))
    (h₁ : Function.Bijective (sectionsBaseChange T.X₁ f))
    (h₃ : Function.Bijective (sectionsBaseChange T.X₃ f)) :
    Function.Bijective (sectionsBaseChange T.X₂ f) := by
  let _ := chartAlgebra (hF := hF) f
  exact bijective_baseChange_of_shortExact_middle
    (φU := (T.f.val.app (op U)).hom) (πU := (T.g.val.app (op U)).hom)
    (φV := (T.f.val.app (op V)).hom) (πV := (T.g.val.app (op V)).hom)
    hgU (SheafOfModules.exact_val_app_of_shortExact hT (op U))
    (SheafOfModules.injective_f_val_app_of_shortExact hT (op V))
    (SheafOfModules.exact_val_app_of_shortExact hT (op V))
    (app_sectionsBaseChange T.f f) (app_sectionsBaseChange T.g f) h₁ h₃

/-- The middle term of a short exact sequence is cartesian on affine charts if the two others are
and the second map is surjective on their sections. -/
theorem isCartesianOnAffineCharts_shortExact_X₂
    (T : ShortComplex (Modules.{u, u} B S hS F hF)) (hT : T.ShortExact)
    (hg : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective (T.g.val.app (op U)))
    (h₁ : IsCartesianOnAffineCharts T.X₁) (h₃ : IsCartesianOnAffineCharts T.X₃) :
    IsCartesianOnAffineCharts T.X₂ :=
  fun U V hU hV f ↦ bijective_sectionsBaseChange_shortExact_X₂ T hT f (hg U hU)
    (h₁ U V hU hV f) (h₃ U V hU hV f)

/-! ### Short exact sequences -/

/-- The middle term of a short exact sequence is quasi-coherent if the two others are and the second
map is surjective on the sections over affine charts. -/
theorem isQuasicoherent_middle_of_shortExact
    (T : ShortComplex (Modules.{u, u} B S hS F hF)) (hT : T.ShortExact)
    (h03DW : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective (T.g.val.app (op U)))
    [T.X₁.IsQuasicoherentOnSite] [T.X₃.IsQuasicoherentOnSite] :
    T.X₂.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_shortExact_X₂ T hT h03DW
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF T.X₁ ‹_›)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF T.X₃ ‹_›))

end AlgebraicGeometry.Space

end
