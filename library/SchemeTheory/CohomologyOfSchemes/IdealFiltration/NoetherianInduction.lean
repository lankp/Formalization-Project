/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/NoetherianInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.SupportSeparation

/-!
# Filtrations of coherent modules

Let `X` be a Noetherian scheme.

## Main results

* `AlgebraicGeometry.CoherentDevissage.exists_filtration_by_integral_ideal_pushforwards`: a coherent
  module on `X` has a finite filtration by coherent submodules whose successive quotients are direct
  images of nonzero coherent ideals of integral closed subschemes.
* `DCAG.AlgebraicGeometry.CoherentDevissage.hasIntegralFiltration`: the same as the statement
  `HasIntegralFiltration`.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YD](https://stacks.math.columbia.edu/tag/01YD)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01Y9](https://stacks.math.columbia.edu/tag/01Y9)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.DevissageNoetherian (isClosed_supp_of_isCoherent
  isZero_of_supp_eq_empty)
open DCAG.AlgebraicGeometry.RegularIdealSheaf (kernelSubmodule kernelSubmoduleIso definingIdealOfHom
  mem_definingIdealOfHom)
open DCAG.SheafOfModules.OnSpace (sheafHom)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-! ### The powers of an ideal acting on a module -/

section IdealAction

attribute [local implicit_reducible] restrFun ORestr PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀ ModuleCat.restrictScalars internalHom

/-- A section of the ideal `J` over an object `V` of the site of opens of `U`, as a function on `V`.
-/
private abbrev idealValue {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    {U : TopologicalSpace.Opens X} (V : (Over U)ᵒᵖ)
    (r : ((restrFun X.presheaf U).obj J.toSheafOfModules.val).obj V) :
    X.presheaf.obj (op V.unop.left) :=
  r.val

/-- A scalar over an object of the site of opens of `U`, as a function. -/
private abbrev restrScalar {X : RingedSpace.{u, u}}
    {U : TopologicalSpace.Opens X} (V : (Over U)ᵒᵖ) (a : (ORestr X.presheaf U).obj V) :
    X.presheaf.obj (op V.unop.left) :=
  a

/-- The homomorphism `r ↦ r • s` from the restriction of `J` to that of `F`, for a section `s` of
`F`. -/
private def idealActionSection {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X) (s : F.val.obj (op U)) :
    (sheafHom X J.toSheafOfModules F).val.obj (op U) where
  app V := ModuleCat.ofHom
    { toFun := fun r => idealValue J V r • DCAG.SheafOfModules.OnSpace.resSection X F V s
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun a r =>
        mul_smul (restrScalar V a) (idealValue J V r)
          (DCAG.SheafOfModules.OnSpace.resSection X F V s) }
  naturality {V W} k := by
    ext r
    have hres : (F.val.map W.unop.hom.op).hom s =
        (F.val.map k.unop.left.op).hom ((F.val.map V.unop.hom.op).hom s) := by
      rw [← Over.w k.unop, op_comp]
      exact PresheafOfModules.map_comp_apply _ _ _ _
    have hsmul := PresheafOfModules.map_smul F.val k.unop.left.op (idealValue J V r)
      (DCAG.SheafOfModules.OnSpace.resSection X F V s)
    have h : (X.presheaf.map k.unop.left.op).hom (idealValue J V r) •
          DCAG.SheafOfModules.OnSpace.resSection X F W s =
        (F.val.map k.unop.left.op).hom (idealValue J V r •
          DCAG.SheafOfModules.OnSpace.resSection X F V s) := by
      refine Eq.trans ?_ hsmul.symm
      exact congrArg (fun y : F.val.obj (op W.unop.left) =>
        (X.presheaf.map k.unop.left.op).hom (idealValue J V r) • y) hres
    exact h

/-- The homomorphism `idealActionSection` is additive in the section. -/
private theorem idealActionSection_add {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X) (s t : F.val.obj (op U)) :
    idealActionSection J F U (s + t) = idealActionSection J F U s + idealActionSection J F U t := by
  refine PresheafOfModules.hom_ext fun V => ?_
  ext r
  exact (congrArg (fun y : F.val.obj (op V.unop.left) => idealValue J V r • y)
    (map_add (F.val.map V.unop.hom.op).hom s t)).trans (smul_add _ _ _)

/-- The homomorphism `idealActionSection` is linear in the section. -/
private theorem idealActionSection_smul {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X) (a : X.presheaf.obj (op U)) (s : F.val.obj (op U)) :
    idealActionSection J F U (a • s) =
      (show (structureSheafRing X).obj.obj (op U) from a) • idealActionSection J F U s := by
  refine PresheafOfModules.hom_ext fun V => ?_
  ext r
  exact (congrArg (fun y : F.val.obj (op V.unop.left) => idealValue J V r • y)
    (PresheafOfModules.map_smul F.val V.unop.hom.op a s)).trans
      (smul_comm (idealValue J V r) ((X.presheaf.map V.unop.hom.op).hom a)
        (DCAG.SheafOfModules.OnSpace.resSection X F V s))

/-- The homomorphism from `F` to the sheaf of homomorphisms from `J` to `F` which maps `s` to
`r ↦ r • s`. -/
private def idealAction {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    F ⟶ sheafHom X J.toSheafOfModules F where
  val :=
    { app := fun U => ModuleCat.ofHom (X := F.val.obj U)
        (Y := (sheafHom X J.toSheafOfModules F).val.obj U)
        { toFun := idealActionSection J F U.unop
          map_add' := idealActionSection_add J F U.unop
          map_smul' := idealActionSection_smul J F U.unop }
      naturality := fun {U V} k => by
        ext s
        refine PresheafOfModules.hom_ext fun W => ?_
        ext r
        refine congrArg (fun y : F.val.obj (op W.unop.left) => idealValue J W r • y) ?_
        exact (PresheafOfModules.map_comp_apply F.val k W.unop.hom.op s).symm }

/-- The sheaf of homomorphisms from `J` to a module, applied `n` times to `F`. -/
private def iteratedIdealHom {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    ℕ → _root_.SheafOfModules.{u} (structureSheafRing X)
  | 0 => F
  | n + 1 => sheafHom X J.toSheafOfModules (iteratedIdealHom J F n)

/-- The `n`-fold iterate of `idealAction`. -/
private def iteratedIdealAction {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    (n : ℕ) → F ⟶ iteratedIdealHom J F n
  | 0 => 𝟙 F
  | n + 1 => iteratedIdealAction J F n ≫ idealAction J (iteratedIdealHom J F n)

/-- For coherent `J` and `F` the module `iteratedIdealHom J F n` is coherent. -/
private theorem iteratedIdealHom_isCoherent {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    (hJ : J.toSheafOfModules.IsCoherent) (hF : F.IsCoherent) (n : ℕ) :
    (iteratedIdealHom J F n).IsCoherent := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    have hfp : J.toSheafOfModules.IsFinitePresentation :=
      @SheafOfModules.isFinitePresentation_of_isCoherent _ _ _ _ hJ
    exact @DCAG.SheafOfModules.sheafHom_isCoherent X.carrier X.presheaf
      (structureSheafRing X).property J.toSheafOfModules (iteratedIdealHom J F n) hfp ih

/-- The submodule of the sections of `F` annihilated by `Jⁿ`. -/
private abbrev idealAnnihilator {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℕ) :=
  kernelSubmodule (iteratedIdealAction J F n)

/-- The submodule of the sections annihilated by `Jⁿ` is contained in that of the sections
annihilated by `Jⁿ⁺¹`. -/
private theorem idealAnnihilator_le_succ {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℕ) :
    idealAnnihilator J F n ≤ idealAnnihilator J F (n + 1) := by
  intro U s hs
  change (idealAction J (iteratedIdealHom J F n)).val.app U
    ((iteratedIdealAction J F n).val.app U s) = 0
  change (iteratedIdealAction J F n).val.app U s = 0 at hs
  rw [hs, map_zero]

/-- If `idealActionSection` of `s` is zero, then `J` annihilates `s`. -/
private theorem smul_eq_zero_of_idealActionSection_eq_zero {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X) (s : F.val.obj (op U))
    (h : idealActionSection J F U s = 0) (r : X.presheaf.obj (op U)) (hr : r ∈ J.obj (op U)) :
    r • s = 0 := by
  have hz := congrArg (fun t => (t.app (op (Over.mk (𝟙 U)))).hom ⟨r, hr⟩) h
  dsimp [idealActionSection] at hz
  change r • (show F.val.obj (op U) from F.val.map (𝟙 U).op s) = 0 at hz
  have hm : F.val.map (𝟙 U).op s = s := ConcreteCategory.congr_hom (F.val.map_id (op U)) s
  rwa [hm] at hz

/-- If `φ` maps the products of sections of `J` with restrictions of `s` to zero, then
`idealActionSection` of `φ s` is zero. -/
private theorem idealValue_smul_map_eq_zero {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    {F G : _root_.SheafOfModules.{u} (structureSheafRing X)} (φ : F ⟶ G)
    (U : TopologicalSpace.Opens X) (s : F.val.obj (op U)) (V : (Over U)ᵒᵖ)
    (r : ((restrFun X.presheaf U).obj J.toSheafOfModules.val).obj V)
    (h : (φ.val.app (op V.unop.left)).hom
      (idealValue J V r • DCAG.SheafOfModules.OnSpace.resSection X F V s) = 0) :
    idealValue J V r • G.val.map V.unop.hom.op (φ.val.app (op U) s) = 0 := by
  rw [← PresheafOfModules.naturality_apply φ.val V.unop.hom.op s]
  exact (map_smul _ _ _).symm.trans h

/-- The product of a section of `J` and a section annihilated by `Jⁿ⁺¹` is annihilated by `Jⁿ`. -/
private theorem smul_mem_idealAnnihilator {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℕ)
    (U : TopologicalSpace.Opens X) (r : X.presheaf.obj (op U)) (hr : r ∈ J.obj (op U))
    (s : F.val.obj (op U)) (hs : s ∈ (idealAnnihilator J F (n + 1)).obj (op U)) :
    r • s ∈ (idealAnnihilator J F n).obj (op U) := by
  change (iteratedIdealAction J F n).val.app (op U) (r • s) = 0
  rw [map_smul]
  exact smul_eq_zero_of_idealActionSection_eq_zero J (iteratedIdealHom J F n) U _ hs r hr

/-- If `Jⁿ` annihilates the restrictions of a section, then `iteratedIdealAction` maps it to zero.
-/
private theorem iteratedIdealAction_eq_zero_of_pow_annihilation {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℕ)
    (U : TopologicalSpace.Opens X) (s : F.val.obj (op U))
    (h : ∀ (V : TopologicalSpace.Opens X) (i : V ⟶ U) (r : X.presheaf.obj (op V)),
      r ∈ (show Ideal (X.presheaf.obj (op V)) from J.obj (op V)) ^ n →
      r • F.val.map i.op s = 0) :
    (iteratedIdealAction J F n).val.app (op U) s = 0 := by
  induction n generalizing U s with
  | zero =>
    have hz := h U (𝟙 U) 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    have hm : (F.val.map (𝟙 U).op).hom s = s :=
      ConcreteCategory.congr_hom (F.val.map_id (op U)) s
    rw [hm] at hz
    exact (one_smul (X.presheaf.obj (op U)) s).symm.trans hz
  | succ n ih =>
    apply PresheafOfModules.hom_ext
    intro V
    ext r
    have hkey : ((iteratedIdealAction J F n).val.app (op V.unop.left)).hom
        (idealValue J V r • DCAG.SheafOfModules.OnSpace.resSection X F V s) = 0 := by
      apply ih
      intro W k a ha
      rw [PresheafOfModules.map_smul, smul_smul]
      have hr : (X.presheaf.map k.op).hom (idealValue J V r) ∈ J.obj (op W) :=
        J.map k.op r.property
      have hp : a * (X.presheaf.map k.op).hom (idealValue J V r) ∈
          (show Ideal (X.presheaf.obj (op W)) from J.obj (op W)) ^ (n + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha hr
      have hz := h W (k ≫ V.unop.hom) _ hp
      rwa [op_comp, PresheafOfModules.map_comp_apply] at hz
    exact idealValue_smul_map_eq_zero J (iteratedIdealAction J F n) U s V r hkey

/-- The ideal `J` annihilates the module `F`. -/
private def IdealAnnihilates {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) : Prop :=
  ∀ (U : TopologicalSpace.Opens X) (r : X.presheaf.obj (op U)), r ∈ J.obj (op U) →
    ∀ s : F.val.obj (op U), r • s = 0

/-- If `idealAction J F` is zero, then `J` annihilates `F`. -/
private theorem idealAnnihilates_of_idealAction_eq_zero {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (h : idealAction J F = 0) :
    IdealAnnihilates J F := by
  intro U r hr s
  exact smul_eq_zero_of_idealActionSection_eq_zero J F U s
    (congrArg (fun f => (f.val.app (op U)).hom s) h) r hr

/-- If the products of the sections of `J` with those of the target of a homomorphism are in the
image, then `J` annihilates the cokernel. -/
private theorem idealAnnihilates_cokernel {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    {A B : _root_.SheafOfModules.{u} (structureSheafRing X)} (f : A ⟶ B)
    (h : ∀ (U : TopologicalSpace.Opens X) (r : X.presheaf.obj (op U)),
      r ∈ J.obj (op U) → ∀ b : B.val.obj (op U),
      ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = r • b) :
    IdealAnnihilates J (cokernel f) := by
  refine idealAnnihilates_of_idealAction_eq_zero J (cokernel f) ?_
  apply (cancel_epi (cokernel.π f)).mp
  rw [comp_zero]
  ext U b
  apply PresheafOfModules.hom_ext
  intro V
  ext r
  have hkey : ((cokernel.π f).val.app (op V.unop.left)).hom
      (idealValue J V r • DCAG.SheafOfModules.OnSpace.resSection X B V b) = 0 := by
    obtain ⟨a, ha⟩ := h V.unop.left (idealValue J V r) r.property
      (DCAG.SheafOfModules.OnSpace.resSection X B V b)
    rw [← ha]
    exact congrArg (fun q : A ⟶ cokernel f => (q.val.app (op V.unop.left)).hom a)
      (cokernel.condition f)
  exact idealValue_smul_map_eq_zero J (cokernel.π f) U.unop b V r hkey

/-- The submodule of the sections annihilated by `J⁰` is zero. -/
private theorem isZero_idealAnnihilator_zero {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    IsZero (idealAnnihilator J F 0).toSheafOfModules := by
  apply IsZero.of_mono_eq_zero (idealAnnihilator J F 0).ι
  ext U s
  exact s.property

/-- If `iteratedIdealAction J F n` is zero, the isomorphism of the submodule of the sections
annihilated by `Jⁿ` with `F`. -/
private def idealAnnihilatorIso {X : RingedSpace.{u, u}}
    (J : (SheafOfModules.unit (structureSheafRing X)).Submodule)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℕ)
    (hn : ∀ (U : (TopologicalSpace.Opens X)ᵒᵖ) (s : F.val.obj U),
      (iteratedIdealAction J F n).val.app U s = 0) :
    (idealAnnihilator J F n).toSheafOfModules ≅ F := by
  have hzero : iteratedIdealAction J F n = 0 := by
    ext U s
    exact hn U s
  haveI : IsIso (kernel.ι (iteratedIdealAction J F n)) := by
    rw [hzero]
    infer_instance
  exact kernelSubmoduleIso (iteratedIdealAction J F n) ≪≫ asIso (kernel.ι _)

end IdealAction

/-- A section of the zero submodule is zero. -/
private theorem eq_zero_of_mem_bot {X : Scheme.{u}} (F : X.Modules)
    (U : X.Opens) (s : Γ(F, U)) (hs : s ∈ (⊥ : F.Submodule).obj (op U)) : s = 0 :=
  (show (⊥ : F.Submodule) ≤ kernelSubmodule (𝟙 F) from bot_le) (op U) hs

/-- If `Iⁿ F = 0`, then the `n`-th power of the ideal of the closed subscheme of `I` annihilates the
sections of `F`. -/
private theorem definingIdeal_pow_kills_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) (n : ℕ)
    (h : DCAG.Algebraization.idealPowerMultiple I n F = ⊥)
    (U : X.Opens) (r : Γ(X, U))
    (hr : r ∈ (show Ideal Γ(X, U) from
      (definingIdealOfHom I.subschemeι).obj (op U)) ^ n)
    (s : Γ(F, U)) : r • s = 0 := by
  let J := definingIdealOfHom I.subschemeι
  apply (Scheme.Modules.isSheaf F).section_ext
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨V, hVU, hxV, ?_⟩
  let k : V ⟶ U := homOfLE hVU
  have hJV : (show Ideal Γ(X, V) from J.obj (op V)) = I.ideal ⟨V, hV⟩ :=
    I.ker_subschemeι_app ⟨V, hV⟩
  have hm : Ideal.map (X.presheaf.map k.op).hom (show Ideal Γ(X, U) from J.obj (op U)) ≤
      (show Ideal Γ(X, V) from J.obj (op V)) :=
    Ideal.map_le_iff_le_comap.mpr (fun a ha => J.map k.op ha)
  have hrV : X.presheaf.map k.op r ∈ I.ideal ⟨V, hV⟩ ^ n := by
    rw [← hJV]
    apply pow_le_pow_left' hm n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  have hp := (DCAG.Algebraization.idealPowerMultiple_le_iff I n F ⊥).mp (le_of_eq h) ⟨V, hV⟩
  have hz := eq_zero_of_mem_bot F V
    ((show Γ(X, V) from X.presheaf.map k.op r) • (show Γ(F, V) from F.val.map k.op s))
    (hp (Submodule.smul_mem_smul hrV Submodule.mem_top))
  have hgoal : (show Γ(F, V) from F.presheaf.map k.op (r • s)) =
      (show Γ(F, V) from F.presheaf.map k.op 0) := by
    rwa [Scheme.Modules.map_smul, map_zero]
  exact hgoal

/-- The ideal of a closed immersion into a locally Noetherian scheme is coherent. -/
private theorem definingIdeal_isCoherent {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] :
    (definingIdealOfHom i).toSheafOfModules.IsCoherent := by
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let : (SheafOfModules.unit Z.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_isCoherent _
  let f := SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)
  have : (SheafOfModules.unit (structureSheafRing
      X.toSheafedSpace)).IsCoherent := CoherenceCriteria.structureSheaf_isCoherent X
  have : ((SheafOfModules.pushforward
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)).obj
      (SheafOfModules.unit (structureSheafRing Z.toSheafedSpace))).IsCoherent :=
    FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i
      (SheafOfModules.unit Z.ringCatSheaf)
  exact @isCoherent_of_iso _ _ _ _ _ (kernelSubmoduleIso f)
    (DCAG.SheafOfModules.isCoherent_kernel f)

/-- For coherent `J` and `F` the submodule of the sections annihilated by `Jⁿ` is coherent. -/
private theorem idealAnnihilator_isCoherent {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (F : X.Modules)
    (hJ : J.toSheafOfModules.IsCoherent) (hF : F.IsCoherent) (n : ℕ) :
    (idealAnnihilator (X := X.toRingedSpace) J F n).toSheafOfModules.IsCoherent :=
  @isCoherent_of_iso _ _ _ _ _ (kernelSubmoduleIso (iteratedIdealAction J F n))
    (have : SheafOfModules.IsCoherent
        (R := structureSheafRing X.toSheafedSpace) F := hF
     have := iteratedIdealHom_isCoherent J F hJ hF n
     DCAG.SheafOfModules.isCoherent_kernel _)

/-! ### Noetherian induction on the support -/

/-- Let `F` be a coherent module with support in `T` and `J` a coherent ideal with
`iteratedIdealAction J F n = 0`.  If the coherent modules annihilated by `J` with support in `T`
have filtrations, then so does `F`. -/
private theorem hasIntegralFiltration_of_nilpotent
    {X : Scheme.{u}}
    (J : (SheafOfModules.unit X.ringCatSheaf).Submodule)
    (hJ : J.toSheafOfModules.IsCoherent)
    (T : Set X)
    (hgood : ∀ (G : X.Modules), G.IsCoherent → SheafOfModules.supp G ⊆ T →
      IdealAnnihilates (X := X.toRingedSpace) J G → HasIntegralFiltration G)
    (F : X.Modules) [hFc : F.IsCoherent] (hF : SheafOfModules.supp F ⊆ T)
    (n : ℕ)
    (hn : ∀ (U : (TopologicalSpace.Opens X.toRingedSpace)ᵒᵖ) (s : F.val.obj U),
      (iteratedIdealAction (X := X.toRingedSpace) J F n).val.app U s = 0) :
    HasIntegralFiltration F := by
  classical
  let A (k : ℕ) := idealAnnihilator (X := X.toRingedSpace) J F k
  let M (k : ℕ) : X.Modules := (A k).toSheafOfModules
  have hM (k : ℕ) : (M k).IsCoherent := idealAnnihilator_isCoherent J F hJ hFc k
  have hD (k : ℕ) : HasIntegralFiltration (M k) := by
    induction k with
    | zero => exact .of_isZero (isZero_idealAnnihilator_zero J F)
    | succ k ih =>
      let f : M k ⟶ M (k + 1) :=
        ⟨PresheafOfModules.Submodule.homOfLE (idealAnnihilator_le_succ J F k)⟩
      have : Mono f := (_root_.SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
        (inferInstanceAs (Mono (PresheafOfModules.Submodule.homOfLE
          (idealAnnihilator_le_succ J F k))))
      have : Mono (Y := F) (A (k + 1)).ι := SheafOfModules.Submodule.instMonoι (A (k + 1))
      refine .of_mono f ih (hgood (cokernel f)
        (DCAG.SheafOfModules.isCoherent_cokernel f) ?_ ?_)
      · exact (supp_subset_of_epi (cokernel.π f)).trans
          ((supp_subset_of_mono (F := M (k + 1)) (G := F) (A (k + 1)).ι).trans hF)
      · exact idealAnnihilates_cokernel _ _ fun U r hr b =>
          ⟨⟨r • b.val, smul_mem_idealAnnihilator J F k U r hr b.val b.property⟩, rfl⟩
  exact .of_iso (idealAnnihilatorIso J F n hn) (hD n)

/-- Let `F` be a coherent module with irreducible support `T`.  If the coherent modules with support
strictly in `T` have filtrations, then so does `F`. -/
private theorem hasIntegralFiltration_of_irreducible_support
    {X : Scheme.{u}} [IsNoetherian X] (T : TopologicalSpace.Closeds X)
    (hT : IsIrreducible (T : Set X))
    (ih : ∀ (G : X.Modules), G.IsCoherent → SheafOfModules.supp G ⊂ (T : Set X) →
      HasIntegralFiltration G)
    (F : X.Modules) [F.IsCoherent] (hF : SheafOfModules.supp F = (T : Set X)) :
    HasIntegralFiltration F := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal T
  let i := I.subschemeι
  have hi : Set.range i = (T : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : IrreducibleSpace I.subscheme := by
    have : IrreducibleSpace (Set.range i) := Subtype.irreducibleSpace (hi.symm ▸ hT)
    exact i.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩
  let ξ := genericPoint I.subscheme
  have hξ := genericPoint_spec I.subscheme
  let J := definingIdealOfHom i
  have hJ : J.toSheafOfModules.IsCoherent := definingIdeal_isCoherent i
  obtain ⟨n, hn⟩ :=
    (AlgebraicGeometry.exists_idealPowerMultiple_eq_bot_iff_supp_subset F I).mpr
      (by simp [I, hF])
  refine hasIntegralFiltration_of_nilpotent J hJ T ?_ F hF.le n ?_
  · intro G hG hs hzero
    exact .of_stalkKilledByMaximalIdeal i ξ hξ T hi ih G hs
      (stalkKilledByMaximalIdeal_of_definingIdeal_kills_sections i ξ hξ G
        fun U _ r s hr => hzero U r hr s)
  · intro U s
    apply iteratedIdealAction_eq_zero_of_pow_annihilation
    intro V k r hr
    exact definingIdeal_pow_kills_of_idealPowerMultiple_eq_bot I F n hn V r hr
      (F.val.map k.op s)

/-- A coherent module on a Noetherian scheme has a finite filtration whose successive quotients are
direct images of nonzero coherent ideals of integral closed subschemes. -/
theorem hasIntegralFiltration {X : Scheme.{u}} [IsNoetherian X] (F : X.Modules)
    [hF : F.IsCoherent] : HasIntegralFiltration F := by
  suffices h : ∀ T : TopologicalSpace.Closeds X, ∀ G : X.Modules, G.IsCoherent →
      SheafOfModules.supp G = (T : Set X) → HasIntegralFiltration G from
    h ⟨SheafOfModules.supp F, isClosed_supp_of_isCoherent F hF⟩ F hF rfl
  intro T
  induction T using WellFoundedLT.induction with | _ T ih
  intro G hG hs
  have hsmall (H : X.Modules) (hH : H.IsCoherent) (h : SheafOfModules.supp H ⊂ (T : Set X)) :
      HasIntegralFiltration H :=
    ih ⟨SheafOfModules.supp H, isClosed_supp_of_isCoherent H hH⟩ h H hH rfl
  by_cases he : (T : Set X) = ∅
  · exact .of_isZero (isZero_of_supp_eq_empty G (hs.trans he))
  by_cases hp : IsPreirreducible (T : Set X)
  · exact hasIntegralFiltration_of_irreducible_support T
      ⟨Set.nonempty_iff_ne_empty.mpr he, hp⟩ hsmall G hs
  rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
  push Not at hp
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hcover, hn₁, hn₂⟩ := hp
  obtain ⟨A, B, f, g, w, hex, hA, hB, hsA, hsB⟩ :=
    HigherDirectImageCoherent.exists_shortExact_coherent_of_supp_eq_union X G
      ((T : Set X) ∩ Z₁) ((T : Set X) ∩ Z₂) (T.isClosed.inter hZ₁) (T.isClosed.inter hZ₂)
      (by rw [hs, ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hcover])
  exact .of_shortExact hex
    (hsmall A hA (hsA.trans_ssubset (Set.inter_ssubset_left_iff.mpr hn₂)))
    (hsmall B hB (hsB.trans_ssubset (Set.inter_ssubset_left_iff.mpr hn₁)))

/-! ### The filtration -/

/-- **Stacks 01YF.** A coherent module on a Noetherian scheme has a finite filtration by coherent
submodules from `⊥` to `⊤` whose successive quotients are direct images of nonzero coherent ideals
of integral closed subschemes. -/
@[stacks 01YF]
public theorem exists_filtration_by_integral_ideal_pushforwards
    (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) [F.IsCoherent] :
    ∃ (n : ℕ) (G : Fin (n + 1) → Subobject F) (hG : Monotone G),
      G 0 = ⊥ ∧ G (Fin.last n) = ⊤ ∧
      (∀ j : Fin (n + 1), (G j : X.Modules).IsCoherent) ∧
      ∀ j : Fin n,
        ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsClosedImmersion i) (_ : IsIntegral Z)
          (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
          I.toSheafOfModules.IsCoherent ∧ ¬ IsZero I.toSheafOfModules ∧
          Nonempty (cokernel (Subobject.ofLE (G j.castSucc) (G j.succ)
            (hG j.castSucc_le_succ)) ≅
            (Scheme.Modules.pushforward i).obj I.toSheafOfModules) := by
  obtain ⟨n, G, h₀, h₁, hG⟩ := exists_fin_chain (hasIntegralFiltration F)
  refine ⟨n, G, Fin.monotone_iff_le_succ.mpr fun j => (hG j).1, h₀, h₁, fun j => ?_,
    fun j => (hG j).2⟩
  refine isCoherent_of_chain ?_
  induction j using Fin.induction with
  | zero => rw [h₀]
  | succ j ih => exact ih.tail (hG j)

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
