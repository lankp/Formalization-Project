/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/GenericAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalSurjectivity
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.Extend.IdealAnnihilatorQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The submodule annihilated by the ideal of an integral closed subscheme

Let `i : Z ⟶ X` be a closed immersion of an integral scheme into a locally Noetherian scheme, `ξ`
the generic point of `Z` and `F` a coherent module on `X` whose stalk at `i ξ` is annihilated by the
maximal ideal of `𝒪_{X, i ξ}`.  The submodule `A ⊆ F` of the sections annihilated by the ideal of
`Z` is coherent, and `A = F` in a neighbourhood of `i ξ`.

## Main definitions

* `DCAG.ClosedImmersion.StalkKilledByMaximalIdeal`: the condition on the stalk.
* `DCAG.ClosedImmersion.kerAnnihilator`: the submodule `A`.

## Main results

* `ClosedImmersion.exists_coherent_annihilator_submodule_isIso_near_of_isLocallyNoetherian`: the
  statement above.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01PO](https://stacks.math.columbia.edu/tag/01PO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ClosedImmersionTFAE
open DCAG.AlgebraicGeometry.CoherentOfFiniteType

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.ClosedImmersion

variable {Z X : Scheme.{u}}

/-- The stalk of `F` at `x` is annihilated by the maximal ideal of the local ring at `x`. -/
def StalkKilledByMaximalIdeal (F : X.Modules) (x : X) : Prop :=
  letI : Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  ∀ a : X.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) →
    ∀ s : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x, a • s = 0

/-! ### The local ring at the generic point of an integral scheme -/

/-- The local ring of an integral scheme at its generic point is a field. -/
@[ega "I 8.2.1" "partial", ega "IV 8.1.2" "partial"]
theorem isField_stalk_of_isGenericPoint [AlgebraicGeometry.IsIntegral Z] (ξ : Z)
    (hξ : IsGenericPoint ξ (Set.univ : Set Z)) : IsField (Z.presheaf.stalk ξ) := by
  have : IrreducibleSpace Z := irreducibleSpace_of_isIntegral Z
  rw [hξ.eq (genericPoint_spec Z)]
  exact Field.toIsField Z.functionField

/-- The maximal ideal of the local ring of an integral scheme at its generic point is zero. -/
theorem maximalIdeal_stalk_eq_bot_of_isGenericPoint [AlgebraicGeometry.IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    IsLocalRing.maximalIdeal (Z.presheaf.stalk ξ) = ⊥ :=
  IsLocalRing.isField_iff_maximalIdeal_eq.mp (isField_stalk_of_isGenericPoint ξ hξ)

/-- Let `i : Z ⟶ X` be a closed immersion of an integral scheme with generic point `ξ`.  The kernel
of `𝒪_{X, i ξ} → 𝒪_{Z, ξ}` is the maximal ideal. -/
theorem ker_stalkMap_eq_maximalIdeal [AlgebraicGeometry.IsIntegral Z] (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] (ξ : Z)
    (hξ : IsGenericPoint ξ (Set.univ : Set Z)) :
    RingHom.ker (i.stalkMap ξ).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (i ξ)) := by
  have hbot : (⊥ : Ideal (Z.presheaf.stalk ξ)).IsMaximal := by
    rw [← maximalIdeal_stalk_eq_bot_of_isGenericPoint ξ hξ]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hkerMax : (RingHom.ker (i.stalkMap ξ).hom).IsMaximal := by
    change (Ideal.comap (i.stalkMap ξ).hom (⊥ : Ideal (Z.presheaf.stalk ξ))).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective _ (i.stalkMap_surjective ξ) (K := ⊥) (H := hbot)
  exact IsLocalRing.eq_maximalIdeal hkerMax

/-- Let `i : Z ⟶ X` be a closed immersion of an integral scheme with generic point `ξ`.  The germ at
`i ξ` of a function on `X` which vanishes on `Z` is in the maximal ideal of `𝒪_{X, i ξ}`. -/
private theorem germ_mem_maximalIdeal_of_app_eq_zero [AlgebraicGeometry.IsIntegral Z]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] (ξ : Z)
    (hξ : IsGenericPoint ξ (Set.univ : Set Z)) (U : X.Opens) (hx : i ξ ∈ U) (a : Γ(X, U))
    (ha : (i.app U).hom a = 0) :
    X.presheaf.germ U (i ξ) hx a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i ξ)) := by
  rw [← ker_stalkMap_eq_maximalIdeal i ξ hξ, RingHom.mem_ker]
  let cStalk := (TopCat.Presheaf.stalkFunctor CommRingCat (i ξ)).map i.toLRSHom.c
  let stPush := Z.presheaf.stalkPushforward CommRingCat i.base ξ
  have hgerm : cStalk.hom (X.presheaf.germ U (i ξ) hx a) =
      TopCat.Presheaf.germ (i.base _* Z.presheaf) U (i ξ) hx ((i.app U).hom a) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U (i ξ) hx i.toLRSHom.c a
  change stPush.hom (cStalk.hom (X.presheaf.germ U (i ξ) hx a)) = 0
  rw [hgerm, ha]
  simp

/-- The germ of `r • s` is the germ of `r` times the germ of `s`. -/
theorem germ_smul_stalk (G : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U)
    (r : Γ(X, U)) (s : Γ(G, U)) :
    letI : Module (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) G.val x
    (ConcreteCategory.hom (TopCat.Presheaf.germ G.val.presheaf U x hx)) (r • s) =
      (ConcreteCategory.hom (X.presheaf.germ U x hx)) r •
        (ConcreteCategory.hom (TopCat.Presheaf.germ G.val.presheaf U x hx)) s := by
  let : Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) G.val x
  exact PresheafOfModules.germ_smul G.val x U hx r s

/-! ### Lifting a section through a kernel -/

/-- A section of `F` in the kernel of `f : F ⟶ G` is the image of a section of `kernel f`. -/
private theorem kernel_section_lift {F G : X.Modules} (f : F ⟶ G) (U : X.Opens)
    (a : F.val.obj (op U)) (ha : (f.val.app (op U)).hom a = 0) :
    ∃ b : (kernel f).val.obj (op U), (kernel.ι f).val.app (op U) b = a := by
  let E := _root_.SheafOfModules.evaluation X.ringCatSheaf (op U)
  have : E.Additive := { map_add := by intros; rfl }
  let fU := E.map f
  let b : fU.hom.ker := ⟨a, ha⟩
  let e := PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer fU
  refine ⟨e.inv b, ?_⟩
  have hα : (PreservesKernel.iso E f).inv ≫ E.map (kernel.ι f) = kernel.ι (E.map f) :=
    PreservesKernel.iso_inv_ι (G := E) (f := f)
  have he : e.inv ≫ E.map (kernel.ι f) = ModuleCat.ofHom fU.hom.ker.subtype := by
    calc
      e.inv ≫ E.map (kernel.ι f) =
          (ModuleCat.kernelIsoKer fU).inv ≫
            ((PreservesKernel.iso E f).inv ≫ E.map (kernel.ι f)) := by
        simp [e, Category.assoc]
      _ = (ModuleCat.kernelIsoKer fU).inv ≫ kernel.ι fU := by rw [hα]
      _ = ModuleCat.ofHom fU.hom.ker.subtype := ModuleCat.kernelIsoKer_inv_kernel_ι fU
  exact congrArg (fun g => g.hom b) he

/-- The inclusion of the kernel of a morphism of modules is a monomorphism. -/
private theorem mono_kernel_ι {F G : X.Modules} (f : F ⟶ G) : Mono (kernel.ι f) := by
  have hfork : Mono (Fork.ι (Fork.ofι (kernel.ι f)
      ((kernel.condition f).trans comp_zero.symm))) :=
    Fork.IsLimit.mono (kernelIsKernel f)
  exact hfork

/-! ### Restriction to an open, in the two spellings -/

/-- A morphism of modules which is an isomorphism over the slice site at `U` is an isomorphism on
the open subscheme `U`. -/
private theorem isIso_restrictFunctor_map_of_isIso_over (U : X.Opens) {F G : X.Modules}
    (f : F ⟶ G) (h : IsIso (f.over U)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  let E := Scheme.Modules.overEquiv U
  let η := Scheme.Modules.overFunctorEquiv U
  let eF := η.app F
  let eG := η.app G
  have hnat : E.functor.map (f.over U) ≫ eG.hom =
      eF.hom ≫ (Scheme.Modules.restrictFunctor U.ι).map f := η.hom.naturality f
  have : IsIso (E.functor.map (f.over U)) := Functor.map_isIso _ (f.over U)
  have heq : eF.inv ≫ E.functor.map (f.over U) ≫ eG.hom =
      (Scheme.Modules.restrictFunctor U.ι).map f := by
    rw [hnat, Iso.inv_hom_id_assoc]
  rw [← heq]
  infer_instance

/-- If a morphism of modules is bijective on the stalks at `x`, then it induces an isomorphism of
the stalks of the underlying presheaves of abelian groups. -/
private theorem isIso_stalkFunctor_map_val_of_bijective {F G : X.Modules} (φ : F ⟶ G) (x : X)
    (h : Function.Bijective ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
      (Scheme.Modules.Hom.mapPresheaf φ))) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ.val)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 h

/-! ### The annihilator subsheaf of the ideal sheaf -/

/-- The morphism `𝒪_X ⟶ i_* 𝒪_Z`. -/
private abbrev unitComorphism (i : Z ⟶ X) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- The largest submodule of `F` annihilated by the ideal of `Z`. -/
private abbrev kerAnnihilator (i : Z ⟶ X) (F : X.Modules) : F.Submodule :=
  @AlgebraicGeometry.annihilatorSubsheaf X (kernel (unitComorphism i)) F
    (kernel.ι (unitComorphism i)) (mono_kernel_ι _)

/-- The ideal of a closed immersion is quasi-coherent. -/
private theorem isQuasicoherent_kernel_unitComorphism (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    (kernel (unitComorphism i)).IsQuasicoherent :=
  isQuasicoherent_idealSheaf i

/-- A section over `U` of the ideal of `Z`, as a function on `U`. -/
private abbrev idealSection (i : Z ⟶ X) (U : X.Opens)
    (r : Γ(kernel (unitComorphism i), U)) : Γ(X, U) :=
  Scheme.Modules.Hom.app (X := X) (kernel.ι (unitComorphism i)) U r

/-- A section of the ideal of `Z` vanishes on `Z`. -/
private theorem app_idealSection_eq_zero (i : Z ⟶ X) (U : X.Opens)
    (r : Γ(kernel (unitComorphism i), U)) : (i.app U).hom (idealSection i U r) = 0 :=
  congrArg (fun f => (f.val.app (op U)).hom r) (kernel.condition (unitComorphism i))

/-- The inclusion of a submodule is injective on stalks. -/
private theorem injective_stalk_submodule_ι (F : X.Modules) (A : F.Submodule) (x : X) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
      (Scheme.Modules.Hom.mapPresheaf A.ι)) :=
  TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (fun _ _ _ h => Subtype.ext h) x

/-- The ideal of a closed immersion into a locally Noetherian scheme is of finite type. -/
private theorem isFiniteType_kernel_unitComorphism_of_isLocallyNoetherian (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsLocallyNoetherian X] :
    (kernel (unitComorphism i)).IsFiniteType :=
  @isFiniteType_of_mono_of_isQuasicoherent X inferInstance (kernel (unitComorphism i))
    (SheafOfModules.unit X.ringCatSheaf) (isQuasicoherent_kernel_unitComorphism i)
    (_root_.SheafOfModules.isQuasicoherent_of_isCoherent _)
    (@_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ _
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X))
    (kernel.ι (unitComorphism i)) (mono_kernel_ι _)

/-- The submodule of `F` annihilated by the ideal of `Z` is quasi-coherent. -/
private theorem isQuasicoherent_kerAnnihilator_of_isLocallyNoetherian (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsLocallyNoetherian X]
    (F : X.Modules)
    [F.IsCoherent] : (kerAnnihilator i F).toSheafOfModules.IsQuasicoherent :=
  @AlgebraicGeometry.annihilatorSubsheaf_isQuasicoherent X (kernel (unitComorphism i)) F
    (kernel.ι (unitComorphism i)) (mono_kernel_ι _) (isQuasicoherent_kernel_unitComorphism i)
    (isFiniteType_kernel_unitComorphism_of_isLocallyNoetherian i)
    (_root_.SheafOfModules.isQuasicoherent_of_isCoherent F)

/-- The submodule of `F` annihilated by the ideal of `Z` is coherent. -/
private theorem isCoherent_kerAnnihilator_of_isLocallyNoetherian (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsLocallyNoetherian X]
    (F : X.Modules)
    [F.IsCoherent] : (kerAnnihilator i F).toSheafOfModules.IsCoherent :=
  DCAG.AlgebraicGeometry.IdealPowerSmul.isCoherent_of_isQuasicoherent_submodule F
    (kerAnnihilator i F) (isQuasicoherent_kerAnnihilator_of_isLocallyNoetherian i F)

/-- The ideal of `Z` annihilates the submodule `kerAnnihilator`. -/
private theorem annihilatedByKer_kerAnnihilator_of_isLocallyNoetherian (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsLocallyNoetherian X]
    (F : X.Modules)
    [F.IsCoherent] : AnnihilatedByKer i (kerAnnihilator i F).toSheafOfModules := by
  rw [annihilatedByKer_iff_ker_ideal]
  intro U a ha m
  have ha' : (i.app U.1).hom a = 0 := RingHom.mem_ker.mp (i.ideal_ker_le U ha)
  have hq : ((unitComorphism i).val.app (op U.1)).hom a = 0 := ha'
  obtain ⟨b, hb⟩ := kernel_section_lift (unitComorphism i) U.1 a hq
  set mF : Γ(F, U.1) :=
    Scheme.Modules.Hom.app (X := X) (kerAnnihilator i F).ι U.1 m
  have hz := (@AlgebraicGeometry.mem_annihilatorSubsheaf_iff_of_isAffine X
    (kernel (unitComorphism i)) F (kernel.ι (unitComorphism i)) (mono_kernel_ι _)
    (isQuasicoherent_kernel_unitComorphism i) U mF).mp m.property b
  refine Subtype.ext ?_
  change (show Γ(X, U.1) from a) • mF = 0
  rwa [← hb]

/-- If the maximal ideal of `𝒪_{X, i ξ}` annihilates the stalk of `F` at `i ξ`, then the inclusion
of the submodule annihilated by the ideal of `Z` is surjective on the stalks at `i ξ`. -/
private theorem surjective_stalk_kerAnnihilator_of_isLocallyNoetherian
    [AlgebraicGeometry.IsIntegral Z] (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsLocallyNoetherian X] (ξ : Z)
    (hξ : IsGenericPoint ξ (Set.univ : Set Z)) (F : X.Modules)
    (hF : StalkKilledByMaximalIdeal F (i ξ)) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor Ab.{u} (i ξ)).map
      (Scheme.Modules.Hom.mapPresheaf (kerAnnihilator i F).ι)) := by
  intro s
  refine (@AlgebraicGeometry.mem_range_stalk_annihilatorSubsheaf_iff X
    (kernel (unitComorphism i)) F (kernel.ι (unitComorphism i)) (mono_kernel_ι _)
    (isQuasicoherent_kernel_unitComorphism i)
    (isFiniteType_kernel_unitComorphism_of_isLocallyNoetherian i) (i ξ) s).2 ?_
  intro U hx t _ r
  exact (germ_smul_stalk F (i ξ) U hx (idealSection i U r) t).trans
    (hF _ (germ_mem_maximalIdeal_of_app_eq_zero i ξ hξ U hx (idealSection i U r)
      (app_idealSection_eq_zero i U r)) (TopCat.Presheaf.germ F.val.presheaf U (i ξ) hx t))

/-! ### The main result -/

/-- **Stacks 01YE.** Let `i : Z ⟶ X` be a closed immersion of an integral scheme with generic point
`ξ` into a locally Noetherian scheme, and let `F` be a coherent module on `X` whose stalk at `i ξ`
is annihilated by the maximal ideal of `𝒪_{X, i ξ}`.  There is a coherent submodule `A ⊆ F`,
annihilated by the ideal of `Z`, whose inclusion is an isomorphism over a neighbourhood of `i ξ`. -/
theorem exists_coherent_annihilator_submodule_isIso_near_of_isLocallyNoetherian
    [AlgebraicGeometry.IsLocallyNoetherian X]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z))
    (F : X.Modules) [F.IsCoherent] (hF : StalkKilledByMaximalIdeal F (i ξ)) :
    ∃ A : F.Submodule, A.toSheafOfModules.IsCoherent ∧
      AnnihilatedByKer i A.toSheafOfModules ∧
      ∃ U : X.Opens, i ξ ∈ U ∧
        IsIso ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).map A.ι) := by
  have hAcoh : (kerAnnihilator i F).toSheafOfModules.IsCoherent :=
    isCoherent_kerAnnihilator_of_isLocallyNoetherian i F
  have hstalk := isIso_stalkFunctor_map_val_of_bijective (kerAnnihilator i F).ι (i ξ)
    ⟨injective_stalk_submodule_ι F (kerAnnihilator i F) (i ξ),
      surjective_stalk_kerAnnihilator_of_isLocallyNoetherian i ξ hξ F hF⟩
  obtain ⟨U, hU, hiso⟩ :=
    @AlgebraicGeometry.exists_isIso_over_of_stalk_isIso _ _ F
      (kerAnnihilator i F).toSheafOfModules inferInstance
      (@_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ _ hAcoh)
      (kerAnnihilator i F).ι (i ξ) hstalk
  exact ⟨kerAnnihilator i F, hAcoh, annihilatedByKer_kerAnnihilator_of_isLocallyNoetherian i F,
    U, hU, isIso_restrictFunctor_map_of_isIso_over U (kerAnnihilator i F).ι hiso⟩

end DCAG.ClosedImmersion

end
