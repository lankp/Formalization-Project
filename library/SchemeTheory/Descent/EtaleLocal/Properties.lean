/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Properties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.Defs
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.EtaleLocal.ZariskiToEtale
public import SchemeTheory.Descent.SmoothDescent
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.Flat.Descent
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Properties of morphisms that are étale local on source and on target

## Main results

Each of the following properties is étale local on the source, étale local on the target, and
preserved by postcomposition with open immersions: locally of finite presentation, smooth, flat,
locally quasi-finite and locally of finite type, étale, unramified, G-unramified.

## References

* [Stacks Project, Tag 03YV](https://stacks.math.columbia.edu/tag/03YV)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Local finite presentation -/

/-- If `α ≫ k` is locally of finite presentation and `α` is surjective and étale, then `k` is
locally of finite presentation. See also [SGA, 4 IV 8.5.5]. -/
private theorem locallyOfFinitePresentation_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) (hs : Surjective α) (het : Etale α)
    (hαk : LocallyOfFinitePresentation (α ≫ k)) : LocallyOfFinitePresentation k :=
  have : Surjective α := hs
  have : Etale α := het
  have : LocallyOfFinitePresentation (α ≫ k) := hαk
  locallyOfFinitePresentation_of_comp_of_fppf α k

/-- Being locally of finite presentation is étale local on the target. See also
[SGA, 4 IV 8.5.5]. -/
instance isLocalAtTarget_etalePrecoverage_locallyOfFinitePresentation :
    MorphismProperty.IsLocalAtTarget
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦ have : Etale g := hg; have : LocallyOfFinitePresentation f := hf;
      inferInstance)
    locallyOfFinitePresentation_of_comp_surjective_etale

/-- Being locally of finite presentation is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_locallyOfFinitePresentation :
    MorphismProperty.RespectsRight
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf := by
    have : IsOpenImmersion g := hg
    have : LocallyOfFinitePresentation f := hf
    infer_instance

/-! ### Smoothness -/

/-- If `α ≫ k` is smooth and `α` is surjective and étale, then `k` is smooth. -/
private theorem smooth_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) (hs : Surjective α) (het : Etale α)
    (hαk : Smooth (α ≫ k)) : Smooth k :=
  have : Surjective α := hs
  have : Etale α := het
  have : Smooth (α ≫ k) := hαk
  DCAG.Smooth.smooth_of_comp_of_fppf α k

/-- Smoothness is étale local on the source. -/
instance isLocalAtSource_etalePrecoverage_smooth :
    MorphismProperty.IsLocalAtSource (@Smooth.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦ have : Etale g := hg; have : Smooth f := hf; inferInstance)
    smooth_of_comp_surjective_etale

/-- Smoothness is étale local on the target. See also [EGA, IV 17.3.2]. -/
instance isLocalAtTarget_etalePrecoverage_smooth :
    MorphismProperty.IsLocalAtTarget (@Smooth.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦ have : Etale g := hg; have : Smooth f := hf; inferInstance)
    smooth_of_comp_surjective_etale

/-- Smoothness is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_smooth :
    MorphismProperty.RespectsRight (@Smooth.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf := by
    have : IsOpenImmersion g := hg
    have : Smooth f := hf
    infer_instance

/-! ### Flatness -/

/-- If `α ≫ k` is flat and `α` is surjective and étale, then `k` is flat. -/
private theorem flat_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) (hs : Surjective α) (het : Etale α)
    (hαk : Flat (α ≫ k)) : Flat k :=
  have : Surjective α := hs
  have : Etale α := het
  have : Flat (α ≫ k) := hαk
  flat_of_comp_of_surjective_flat α k

/-- Flatness is étale local on the source. -/
instance isLocalAtSource_etalePrecoverage_flat :
    MorphismProperty.IsLocalAtSource (@Flat.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u})
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦ have : Etale g := hg; have : Flat f := hf; inferInstance)
    flat_of_comp_surjective_etale

/-- Flatness is étale local on the target. -/
instance isLocalAtTarget_etalePrecoverage_flat :
    MorphismProperty.IsLocalAtTarget (@Flat.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦ have : Etale g := hg; have : Flat f := hf; inferInstance)
    flat_of_comp_surjective_etale

/-- Flatness is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_flat :
    MorphismProperty.RespectsRight (@Flat.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf := by
    have : IsOpenImmersion g := hg
    have : Flat f := hf
    infer_instance

/-- **Flatness is étale local on the source and target.** -/
theorem isEtaleLocalOnSourceAndTarget_flat :
    IsEtaleLocalOnSourceAndTarget (@Flat.{u} : MorphismProperty Scheme.{u}) :=
  isEtaleLocalOnSourceAndTarget_of_isLocalAtSource_isLocalAtTarget _

/-! ### Local quasi-finiteness together with local finite type -/

/-- An étale morphism is locally of finite type and locally quasi-finite. -/
private theorem locallyOfFiniteType_inf_locallyQuasiFinite_of_etale
    {X Y : Scheme.{u}} (g : X ⟶ Y) (hg : Etale g) :
    ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
      (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) g :=
  have : Etale g := hg
  locallyQuasiFinite_of_etale g

/-- Being locally of finite type and locally quasi-finite is étale local on the source. -/
@[stacks 03X4]
instance isLocalAtSource_etalePrecoverage_locallyOfFiniteType_inf_locallyQuasiFinite :
    MorphismProperty.IsLocalAtSource
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  have _ : IsZariskiLocalAtSource (@LocallyQuasiFinite.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyQuasiFinite.{u})
  have _ : IsZariskiLocalAtSource
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsLocalAtSource.inf _ _
  have _ : MorphismProperty.IsStableUnderComposition
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsStableUnderComposition.inf
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦
      MorphismProperty.comp_mem _ g f
        (locallyOfFiniteType_inf_locallyQuasiFinite_of_etale g hg) hf)
    locallyQuasiFinite_of_comp_surjective_etale

/-- Being locally of finite type and locally quasi-finite is étale local on the target. -/
instance isLocalAtTarget_etalePrecoverage_locallyOfFiniteType_inf_locallyQuasiFinite :
    MorphismProperty.IsLocalAtTarget
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType.{u})
  have _ : IsZariskiLocalAtTarget (@LocallyQuasiFinite.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyQuasiFinite.{u})
  have _ : IsZariskiLocalAtTarget
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsLocalAtTarget.inf _ _
  have _ : MorphismProperty.IsStableUnderComposition
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsStableUnderComposition.inf
  have _ : MorphismProperty.IsStableUnderBaseChange
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsStableUnderBaseChange.inf
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦
      MorphismProperty.comp_mem _ f g hf
        (locallyOfFiniteType_inf_locallyQuasiFinite_of_etale g hg))
    locallyQuasiFinite_of_comp_surjective_etale

/-- Being locally of finite type and locally quasi-finite is preserved by postcomposition with open
immersions. -/
instance respectsRight_isOpenImmersion_locallyOfFiniteType_inf_locallyQuasiFinite :
    MorphismProperty.RespectsRight
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf :=
    have : IsOpenImmersion g := hg
    have _ : MorphismProperty.IsStableUnderComposition
        ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
          (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) :=
      MorphismProperty.IsStableUnderComposition.inf
    MorphismProperty.comp_mem _ f g hf
      (locallyOfFiniteType_inf_locallyQuasiFinite_of_etale g inferInstance)

/-! ### Étaleness -/

/-- Being étale is étale local on the source. -/
@[stacks 036W]
instance isLocalAtSource_etalePrecoverage_etale :
    MorphismProperty.IsLocalAtSource (@Etale.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦ have : Etale g := hg; have : Etale f := hf; inferInstance)
    (fun α k hs het hαk ↦
      have : Surjective α := hs
      have : Etale α := het
      have : Etale (α ≫ k) := hαk
      DCAG.Etale.etale_of_comp_surjective_etale α k)

/-- Being étale is étale local on the target. -/
instance isLocalAtTarget_etalePrecoverage_etale :
    MorphismProperty.IsLocalAtTarget (@Etale.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦ have : Etale g := hg; have : Etale f := hf; inferInstance)
    (fun α k hs het hαk ↦
      have : Surjective α := hs
      have : Etale α := het
      have : Etale (α ≫ k) := hαk
      DCAG.Etale.etale_of_comp_surjective_etale α k)

/-- Being étale is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_etale :
    MorphismProperty.RespectsRight (@Etale.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf := by
    have : IsOpenImmersion g := hg
    have : Etale f := hf
    infer_instance

/-! ### Unramifiedness -/

/-- If `α ≫ k` is formally unramified and `α` is surjective and étale, then `k` is formally
unramified. -/
private theorem formallyUnramified_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) [Surjective α] [Etale α]
    [FormallyUnramified (α ≫ k)] : FormallyUnramified k :=
  HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
    (DCAG.Etale.formallyUnramified_stalkMap α k)

/-- If `α ≫ k` is unramified and `α` is surjective and étale, then `k` is unramified. See also
[EGA, IV 17.7.7]. -/
private theorem unramified_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) (hs : Surjective α) (het : Etale α)
    (hαk : Unramified (α ≫ k)) : Unramified k := by
  have : Surjective α := hs
  have : Etale α := het
  have h := (unramified_iff_locallyOfFiniteType_and_formallyUnramified (α ≫ k)).mp hαk
  have : LocallyOfFiniteType (α ≫ k) := h.1
  have : FormallyUnramified (α ≫ k) := h.2
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified k).mpr
    ⟨locallyOfFiniteType_of_comp_of_fppf α k, formallyUnramified_of_comp_surjective_etale α k⟩

/-- Being unramified is étale local on the target. -/
instance isLocalAtTarget_etalePrecoverage_unramified :
    MorphismProperty.IsLocalAtTarget (@Unramified.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@Unramified.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Unramified.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦
      MorphismProperty.comp_mem _ f g hf (have : Etale g := hg; inferInstance))
    unramified_of_comp_surjective_etale

/-- Being unramified is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_unramified :
    MorphismProperty.RespectsRight (@Unramified.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf :=
    have : IsOpenImmersion g := hg
    MorphismProperty.comp_mem _ f g hf (inferInstance : Unramified g)

/-! ### G-unramifiedness -/

/-- If `α ≫ k` is G-unramified and `α` is surjective and étale, then `k` is G-unramified. See also
[EGA, IV 17.7.7], [SGA, 4 IV 8.5.5]. -/
@[ega "IV 17.3.2" "Remark 17.3.2(iii)"]
private theorem gUnramified_of_comp_surjective_etale
    {X Y Z : Scheme.{u}} (α : X ⟶ Y) (k : Y ⟶ Z) (hs : Surjective α) (het : Etale α)
    (hαk : GUnramified (α ≫ k)) : GUnramified k := by
  have : Surjective α := hs
  have : Etale α := het
  have h := (gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified (α ≫ k)).mp hαk
  have : LocallyOfFinitePresentation (α ≫ k) := h.1
  have : FormallyUnramified (α ≫ k) := h.2
  exact (gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified k).mpr
    ⟨locallyOfFinitePresentation_of_comp_of_fppf α k,
      formallyUnramified_of_comp_surjective_etale α k⟩

/-- Being G-unramified is étale local on the source. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 03YV "g_unramified", ega "IV 17.3.2" "Remark 17.3.2(iii)"]
instance isLocalAtSource_etalePrecoverage_gUnramified :
    MorphismProperty.IsLocalAtSource (@GUnramified.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@GUnramified.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @GUnramified.{u})
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦
      MorphismProperty.comp_mem _ g f (have : Etale g := hg; inferInstance) hf)
    gUnramified_of_comp_surjective_etale

/-- Being G-unramified is étale local on the target. -/
@[ega "IV 17.3.2" "Remark 17.3.2(iii)"]
instance isLocalAtTarget_etalePrecoverage_gUnramified :
    MorphismProperty.IsLocalAtTarget (@GUnramified.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@GUnramified.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @GUnramified.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦
      MorphismProperty.comp_mem _ f g hf (have : Etale g := hg; inferInstance))
    gUnramified_of_comp_surjective_etale

/-- Being G-unramified is preserved by postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion_gUnramified :
    MorphismProperty.RespectsRight (@GUnramified.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf :=
    have : IsOpenImmersion g := hg
    MorphismProperty.comp_mem _ f g hf (inferInstance : GUnramified g)

end AlgebraicGeometry
