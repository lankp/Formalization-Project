/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/SupportedSectionsFlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.SupportedQuotient.Basic
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood

/-!
# Sections with support in a closed subset and flat pullback

Let `j : Y ⟶ X` be a flat morphism, `U` an open of `X` whose inclusion is affine and `F` a
quasi-coherent module on `X`.  The submodule of sections of `F` with support outside `U` is the
kernel of `F ⟶ ι_* ι^* F`, so its pullback is the submodule of sections of `j^* F` with support
outside `j⁻¹ U`.

## Main definitions

* `DCAG.SupportedQuotient.submoduleIso`: an isomorphism of modules that matches two submodules
  induces an isomorphism of these.
* `DCAG.SupportedQuotient.supportedSectionsCokernelIso`: isomorphic modules have isomorphic
  quotients by the sections with support in a subset.
* `DCAG.SupportedQuotient.flatPullbackSupportedSectionsCokernelIso`: the pullback of the quotient is
  the quotient of the pullback.

## Main results

* `DCAG.SupportedQuotient.exists_supportedSectionsPullbackKernelIso`: the sections with support
  outside `U` are the kernel of `F ⟶ ι_* ι^* F`.
* `DCAG.SupportedQuotient.exists_pullbackSupportedSectionsIso_of_flat`: the pullback along `j` of
  the sections with support outside `U` are the sections with support outside `j⁻¹ U`.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.SupportedQuotient

variable {X : Scheme.{u}}

/-- A homomorphism of modules that maps a submodule `N` into a submodule `P` restricts to a
homomorphism from `N` to `P`. -/
def submoduleHom {F G : X.Modules} (f : F ⟶ G) (N : F.Submodule) (P : G.Submodule)
    (hf : ∀ (U : X.Opens) (s : Γ(F, U)),
      s ∈ N.toSubmodule.obj (op U) → f.app U s ∈ P.toSubmodule.obj (op U)) :
    N.toSheafOfModules ⟶ P.toSheafOfModules where
  val :=
    { app := fun U ↦ ModuleCat.ofHom <| LinearMap.codRestrict _
        ((f.val.app U).hom.domRestrict (N.toSubmodule.obj U)) fun s ↦ hf (unop U) s.1 s.2
      naturality := by
        intro U V i
        ext s
        refine Subtype.ext ?_
        change f.app (unop V) ((F.val.map i) s.1) = (G.val.map i) (f.app (unop U) s.1)
        exact congrArg (fun t ↦ t s.1) (f.val.naturality i) }

/-- An isomorphism of modules under which the submodules `N` and `P` correspond restricts to an
isomorphism of `N` with `P`. -/
def submoduleIso {F G : X.Modules} (e : F ≅ G) (N : F.Submodule) (P : G.Submodule)
    (h : ∀ (U : X.Opens) (s : Γ(F, U)),
      s ∈ N.toSubmodule.obj (op U) ↔ e.hom.app U s ∈ P.toSubmodule.obj (op U)) :
    N.toSheafOfModules ≅ P.toSheafOfModules := by
  refine ⟨submoduleHom e.hom N P fun U s ↦ (h U s).mp, submoduleHom e.inv P N fun U s hs ↦ by
    have heq : e.hom.app U (e.inv.app U s) = s := congrArg (fun k : G ⟶ G ↦ k.app U s) e.inv_hom_id
    exact (h U _).mpr (by rwa [heq]), ?_, ?_⟩
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext s
    refine Subtype.ext ?_
    change e.inv.app U (e.hom.app U s.1) = s.1
    exact congrArg (fun k : F ⟶ F ↦ k.app U s.1) e.hom_inv_id
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext s
    refine Subtype.ext ?_
    change e.hom.app U (e.inv.app U s.1) = s.1
    exact congrArg (fun k : G ⟶ G ↦ k.app U s.1) e.inv_hom_id

/-- Isomorphic modules have isomorphic submodules of sections with support in `Z`. -/
def supportedSectionsIso (Z : Set X) {F G : X.Modules} (e : F ≅ G) :
    supportedSectionsObj Z F ≅ supportedSectionsObj Z G := by
  refine submoduleIso e _ _ fun U s ↦ ⟨map_mem_supportedSectionsSubmodule Z e.hom U s, fun hs ↦ ?_⟩
  have hcancel : e.inv.app U (e.hom.app U s) = s :=
    congrArg (fun k : F ⟶ F ↦ k.app U s) e.hom_inv_id
  simpa only [hcancel] using map_mem_supportedSectionsSubmodule Z e.inv U (e.hom.app U s) hs

/-- Isomorphic modules have isomorphic quotients by the sections with support in `Z`. -/
def supportedSectionsCokernelIso (Z : Set X) {F G : X.Modules} (e : F ≅ G) :
    cokernel (supportedSectionsι Z F) ≅ cokernel (supportedSectionsι Z G) :=
  cokernel.mapIso _ _ (supportedSectionsIso Z e) e
    (Scheme.Modules.hom_ext _ _ fun _ ↦ rfl)

/-- Let `f` and `g` be morphisms out of `A` such that a morphism to `A` composes to zero with `f` if
and only if it does with `g`.  Then `f` and `g` have the same kernel. -/
lemma exists_kernelIso_of_comp_eq_zero_iff {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasKernels C] {A B D : C} (f : A ⟶ B) (g : A ⟶ D)
    (h : ∀ (W : C) (k : W ⟶ A), k ≫ f = 0 ↔ k ≫ g = 0) :
    ∃ e : kernel f ≅ kernel g, e.hom ≫ kernel.ι g = kernel.ι f := by
  let a := kernel.lift g (kernel.ι f) ((h _ _).mp (kernel.condition f))
  let b := kernel.lift f (kernel.ι g) ((h _ _).mpr (kernel.condition g))
  refine ⟨⟨a, b, ?_, ?_⟩, ?_⟩
  · exact (cancel_mono (kernel.ι f)).mp (by simp [a, b])
  · exact (cancel_mono (kernel.ι g)).mp (by simp [a, b])
  · simp [a]

/-- Let `L ⊣ R` be an adjunction and `f : A ⟶ B` such that `L f` and the unit at `B` are
monomorphisms.  A morphism to `A` composes to zero with `f` if and only if it does with the unit at
`A`. -/
lemma comp_eq_zero_iff_comp_unit_eq_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms] {A B : C} (f : A ⟶ B)
    [Mono (L.map f)] [Mono (adj.unit.app B)] (W : C) (k : W ⟶ A) :
    k ≫ f = 0 ↔ k ≫ adj.unit.app A = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hzero ↦ ?_⟩
  · have hmap : L.map k = 0 := by
      refine (cancel_mono (L.map f)).mp ?_
      rw [← L.map_comp, hzero, Functor.map_zero, zero_comp]
    simpa only [Functor.id_map, Functor.comp_map, hmap, Functor.map_zero, comp_zero] using
      adj.unit.naturality k
  · have hnat : f ≫ adj.unit.app B = adj.unit.app A ≫ R.map (L.map f) := adj.unit.naturality f
    refine (cancel_mono (adj.unit.app B)).mp ?_
    rw [Category.assoc, hnat, ← Category.assoc, hzero, zero_comp, zero_comp]

/-- The sections of `F` with support outside an open `U` are the kernel of `F ⟶ ι_* ι^* F`, where
`ι` is the inclusion of `U`. -/
lemma exists_supportedSectionsPullbackKernelIso (U : X.Opens) (F : X.Modules) :
    ∃ e : supportedSectionsObj (U : Set X)ᶜ F ≅
        kernel ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F),
      e.hom ≫ kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F) =
        supportedSectionsι (U : Set X)ᶜ F := by
  let η := (Scheme.Modules.restrictAdjunction U.ι).unit.app F
  let θ := (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F
  let e₀ : supportedSectionsObj (U : Set X)ᶜ F ≅ kernel η :=
    (isLimitKernelForkSupportedSectionsιCompl U F).conePointUniqueUpToIso (limit.isLimit _)
  have he₀ : e₀.hom ≫ kernel.ι η = supportedSectionsι (U : Set X)ᶜ F :=
    limit.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero
  let e := (Scheme.Modules.pushforward U.ι).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F)
  have h : η ≫ e.hom = θ := Adjunction.unit_leftAdjointUniq_hom_app _ _ F
  let ek := kernel.mapIso η θ (Iso.refl _) e (by simpa using h)
  refine ⟨e₀ ≪≫ ek, ?_⟩
  change e₀.hom ≫ ek.hom ≫ kernel.ι θ = _
  simpa only [ek, kernel.mapIso_hom, kernel.lift_ι, Iso.refl_hom, Category.comp_id] using he₀

/-- Let `j : Y ⟶ X` be a morphism, `U` an open of `X` whose inclusion `ι` is affine and `F`
quasi-coherent.  The pullback along `j` of `F ⟶ ι_* ι^* F` and the unit of `j^* F` for `j⁻¹ U` have
the same kernel. -/
private lemma exists_kernel_pullback_unit_iso {Y : Scheme.{u}} (j : Y ⟶ X)
    (U : X.Opens) [IsAffineHom U.ι] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ e : kernel ((Scheme.Modules.pullback j).map
          ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F)) ≅
        kernel ((Scheme.Modules.pullbackPushforwardAdjunction (j ⁻¹ᵁ U).ι).unit.app
          ((Scheme.Modules.pullback j).obj F)),
      e.hom ≫ kernel.ι _ = kernel.ι _ := by
  let L := Scheme.Modules.pullback (j ⁻¹ᵁ U).ι
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (j ⁻¹ᵁ U).ι
  let η := (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F
  let α := (Scheme.Modules.pullback j).map η
  let eBC := AlgebraicGeometry.affinePushforwardBaseChangeIso
    (isPullback_morphismRestrict j U) ((Scheme.Modules.pullback U.ι).obj F)
  have : IsIso (adj.unit.app ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback U.ι ⋙
      Scheme.Modules.pushforward U.ι).obj F))) := adj.isIso_unit_app_of_iso eBC
  have : IsIso ((Scheme.Modules.pullback U.ι).map η) := inferInstance
  have h := (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp (j ∣_ U) U.ι ≪≫
    Scheme.Modules.pullbackCongr (morphismRestrict_ι j U) ≪≫
      (Scheme.Modules.pullbackComp (j ⁻¹ᵁ U).ι j).symm) η).mp
    (Functor.map_isIso (Scheme.Modules.pullback (j ∣_ U)) ((Scheme.Modules.pullback U.ι).map η))
  have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have : (Scheme.Modules.pushforward (j ⁻¹ᵁ U).ι).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  have : Mono (L.map α) := @IsIso.mono_of_iso _ _ _ _ _ h
  have : Mono (adj.unit.app ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback U.ι ⋙
      Scheme.Modules.pushforward U.ι).obj F))) := IsIso.mono_of_iso _
  exact exists_kernelIso_of_comp_eq_zero_iff α (adj.unit.app ((Scheme.Modules.pullback j).obj F))
    (comp_eq_zero_iff_comp_unit_eq_zero adj α)

/-- Let `j : Y ⟶ X` be flat, `U` an open of `X` whose inclusion is affine and `F` quasi-coherent.
The pullback along `j` of the submodule of sections of `F` with support outside `U` is the submodule
of sections of `j^* F` with support outside `j⁻¹ U`. -/
lemma exists_pullbackSupportedSectionsIso_of_flat {Y : Scheme.{u}} (j : Y ⟶ X) [Flat j]
    (U : X.Opens) [IsAffineHom U.ι] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback j).obj (supportedSectionsObj (U : Set X)ᶜ F) ≅
        supportedSectionsObj (j.base ⁻¹' (U : Set X)ᶜ) ((Scheme.Modules.pullback j).obj F),
      e.hom ≫ supportedSectionsι (j.base ⁻¹' (U : Set X)ᶜ)
          ((Scheme.Modules.pullback j).obj F) =
        (Scheme.Modules.pullback j).map (supportedSectionsι (U : Set X)ᶜ F) := by
  let P := Scheme.Modules.pullback j
  let V := j ⁻¹ᵁ U
  let η := (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F
  have : PreservesFiniteLimits P :=
    AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat j
  obtain ⟨e₀, h₀⟩ := exists_supportedSectionsPullbackKernelIso U F
  obtain ⟨e₁, h₁⟩ := exists_kernel_pullback_unit_iso j U F
  obtain ⟨e₂, h₂⟩ := exists_supportedSectionsPullbackKernelIso V (P.obj F)
  refine ⟨P.mapIso e₀ ≪≫ PreservesKernel.iso P η ≪≫ e₁ ≪≫ e₂.symm, ?_⟩
  change (P.mapIso e₀ ≪≫ PreservesKernel.iso P η ≪≫ e₁ ≪≫ e₂.symm).hom ≫
    supportedSectionsι (V : Set Y)ᶜ (P.obj F) = _
  rw [← h₂]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [h₁, PreservesKernel.iso_hom]
  change P.map e₀.hom ≫ kernelComparison η P ≫ kernel.ι (P.map η) = _
  rw [kernelComparison_comp_ι, ← P.map_comp, h₀]

/-- Let `j : Y ⟶ X` be flat, `U` an open of `X` whose inclusion is affine and `F` quasi-coherent.
The pullback along `j` of the quotient of `F` by the sections with support outside `U` is the
quotient of `j^* F` by the sections with support outside `j⁻¹ U`. -/
def flatPullbackSupportedSectionsCokernelIso {Y : Scheme.{u}} (j : Y ⟶ X) [Flat j] (U : X.Opens)
    [IsAffineHom U.ι] (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback j).obj (cokernel (supportedSectionsι (U : Set X)ᶜ F)) ≅
      cokernel (supportedSectionsι (j.base ⁻¹' (U : Set X)ᶜ)
        ((Scheme.Modules.pullback j).obj F)) :=
  PreservesCokernel.iso (Scheme.Modules.pullback j) _ ≪≫
    cokernel.mapIso _ _ (exists_pullbackSupportedSectionsIso_of_flat j U F).choose (Iso.refl _)
      (by simpa using (exists_pullbackSupportedSectionsIso_of_flat j U F).choose_spec.symm)

end DCAG.SupportedQuotient
