/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingTrivialization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf

/-!
# A section trivializes an invertible module where it does not vanish

## Main results

* `DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen`: multiplication by `s` is
  bijective on sections over the open subsets of `X_s`.
* `DCAG.SheafOfModules.isIso_over_nonvanishingOpen`: Let `s` be a section of an invertible module
  `L`. Over the open set `X_s` where `s` does not vanish, multiplication by `s` is an isomorphism `𝒪
  ≅ L`.
* `DCAG.SheafOfModules.Scheme.isIso_over_nonvanishingOpen`: Let `s` be a section of an invertible
  module `L`. Over the open set `X_s` where `s` does not vanish, multiplication by `s` is an
  isomorphism `𝒪 ≅ L`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry IsLocalRing
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u v₁ u₁

namespace DCAG.SheafOfModules

section Componentwise

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- A morphism of sheaves of modules that is an isomorphism on sections is an isomorphism. -/
theorem isIso_of_isIso_val_app (φ : M ⟶ N) (h : ∀ A, IsIso (φ.val.app A)) : IsIso φ := by
  let e : (SheafOfModules.forget R).obj M ≅ (SheafOfModules.forget R).obj N :=
    PresheafOfModules.isoMk (fun A ↦ @asIso _ _ _ _ (φ.val.app A) (h A))
      (fun A B f ↦ φ.val.naturality f)
  have he : (SheafOfModules.forget R).map φ = e.hom := by
    apply PresheafOfModules.hom_ext
    intro A
    rfl
  have : IsIso ((SheafOfModules.forget R).map φ) := by rw [he]; infer_instance
  exact isIso_of_reflects_iso φ (SheafOfModules.forget R)

end Componentwise

variable {X : RingedSpace.{u, u}} {L N : SheafOfModules.{u} (structureSheafRing X)}

/-- The germ of a global section is that of its restriction. -/
theorem grpGerm_eval (s : L.sections) (y : X.carrier) (V : Opens X.carrier) (hyV : y ∈ V) :
    grpGerm X L.val y V hyV (s.eval (op V))
      = grpGerm X L.val y ⊤ (Opens.mem_top y) (s.eval (op ⊤)) := by
  have hres : L.val.map (homOfLE (le_top (a := V))).op (s.eval (op ⊤)) = s.eval (op V) :=
    PresheafOfModules.sections_property s (homOfLE (le_top (a := V))).op
  rw [← hres]
  exact TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
    (homOfLE (le_top (a := V))) y hyV (s.eval (op ⊤))

/-- The germ of a section is that of its restriction. -/
theorem grpGerm_res (U V : Opens X.carrier) (hVU : V ≤ U) (y : X.carrier) (hyV : y ∈ V)
    (a : L.val.obj (op U)) :
    grpGerm X L.val y V hyV (ConcreteCategory.hom (L.val.map (homOfLE hVU).op) a) =
      grpGerm X L.val y U (hVU hyV) a := by
  change (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) L.val.presheaf V y hyV).hom
      (ConcreteCategory.hom (L.val.presheaf.map (homOfLE hVU).op)
        ((PresheafOfModules.presheaf_obj_coe (M := L.val) (op U)).symm ▸ a)) = _
  rw [TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
    (homOfLE hVU) y hyV _]
  rfl

/-- On stalks, multiplication by `s` sends the germ of `α` to `α_y • s_y`. -/
theorem stalkMapL_unitHomEquiv_symm_grpGerm (s : L.sections) (y : X.carrier)
    (W : Opens X.carrier) (hyW : y ∈ W) (α : X.presheaf.obj (op W)) :
    stalkMapL X (SheafOfModules.unit (structureSheafRing X)).val L.val
        (L.unitHomEquiv.symm s).val y
        (grpGerm X (SheafOfModules.unit (structureSheafRing X)).val y W hyW α)
      = ringGerm X y W hyW α • grpGerm X L.val y ⊤ (Opens.mem_top y) (s.eval (op ⊤)) :=
  have happ : ((L.unitHomEquiv.symm s).val.app (op W)).hom α = α • s.eval (op W) := rfl
  (stalkMapL_germ X (L.unitHomEquiv.symm s).val y W hyW α).trans <|
    (congrArg (grpGerm X L.val y W hyW) happ).trans <|
      (stalkModule_germ_smul X L.val y W hyW α (s.eval (op W))).trans <|
        congrArg (fun m ↦ ringGerm X y W hyW α • m) (grpGerm_eval s y W hyW)

/-- On stalks, multiplication by `s` is `c ↦ c • s_y`. -/
theorem stalkMapL_unitHomEquiv_symm_comp (s : L.sections) (y : X.carrier) :
    (stalkMapL X (SheafOfModules.unit (structureSheafRing X)).val L.val
        (L.unitHomEquiv.symm s).val y) ∘ (unitStalkLinearEquiv X y)
      = fun c : ringStalk X y ↦ c • grpGerm X L.val y ⊤ (Opens.mem_top y) (s.eval (op ⊤)) := by
  funext c
  obtain ⟨W, hyW, α, rfl⟩ := X.presheaf.exists_germ_eq c
  have hu : unitStalkLinearEquiv X y (ringGerm X y W hyW α)
      = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val y W hyW α := by
    rw [← unitStalkLinearEquiv_symm_grpGerm X y W hyW α, LinearEquiv.apply_symm_apply]
  exact (congrArg (stalkMapL X (SheafOfModules.unit (structureSheafRing X)).val L.val
      (L.unitHomEquiv.symm s).val y) hu).trans
    (stalkMapL_unitHomEquiv_symm_grpGerm s y W hyW α)

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- Multiplication by `s` is bijective on the stalk at a point where `s` does not vanish. -/
theorem bijective_stalkMapL_unitHomEquiv_symm
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X))
    (s : L.sections) (y : X.carrier) (hy : y ∈ nonvanishingLocus L s) :
    Function.Bijective (stalkMapL X (SheafOfModules.unit (structureSheafRing X)).val L.val
      (L.unitHomEquiv.symm s).val y) := by
  have hinv : Module.Invertible (ringStalk X y) (grpStalk X L.val y) := .left (stalkPairing ψ y)
  have hg : Function.Bijective
      (fun c : ringStalk X y ↦ c • grpGerm X L.val y ⊤ (Opens.mem_top y) (s.eval (op ⊤))) :=
    Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top _ hy
  refine (Function.Bijective.of_comp_iff _ (unitStalkLinearEquiv X y).bijective).mp ?_
  rw [stalkMapL_unitHomEquiv_symm_comp]
  exact hg

/-- Multiplication by `s` is bijective on sections over the open subsets of `X_s`. -/
theorem bijective_smul_eval_of_le_nonvanishingOpen
    (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (s : L.sections)
    (V : Opens X.carrier) (hV : V ≤ nonvanishingOpen L s) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦ c • s.eval (op V) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  exact TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    ((SheafOfModules.toSheaf (structureSheafRing X)).map (L.unitHomEquiv.symm s)) V
    fun y hy ↦ bijective_stalkMapL_unitHomEquiv_symm ψ s y (hV hy)

/-- Let `s` be a section of an invertible module `L`.  Over the open set `X_s` where `s` does not
vanish, multiplication by `s` is an isomorphism `𝒪 ≅ L`. -/
@[stacks 01CY "trivialization", instance]
theorem isIso_over_nonvanishingOpen (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (s : L.sections) :
    IsIso ((L.unitHomEquiv.symm s).over (nonvanishingOpen L s)) := by
  refine isIso_of_isIso_val_app _ fun A ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_smul_eval_of_le_nonvanishingOpen L s A.unop.left (leOfHom A.unop.hom)

/-- **An invertible sheaf of modules is quasi-coherent.** It is finite locally free of rank one
by `isFiniteLocallyFreeOfRank_one_of_isInvertible`, hence locally free, and a locally free sheaf
of modules is quasi-coherent (Tag 01C7). -/
instance (priority := 100) isQuasicoherent_of_isInvertible
    (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] : L.IsQuasicoherent :=
  have := isFiniteLocallyFreeOfRank_one_of_isInvertible L
  have := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
  inferInstance

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules

/-- The statement of `isIso_over_nonvanishingOpen` for a scheme. -/
theorem Scheme.isIso_over_nonvanishingOpen (Y : Scheme.{u}) (L : Y.Modules)
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] (s : L.sections) :
    IsIso ((L.unitHomEquiv.symm s).over (nonvanishingOpen (X := Y.toRingedSpace) L s)) :=
  have : ∀ z : Y.toRingedSpace.carrier, IsLocalRing (ringStalk Y.toRingedSpace z) :=
    fun z ↦ Y.isLocalRing z
  _root_.DCAG.SheafOfModules.isIso_over_nonvanishingOpen (X := Y.toRingedSpace) L s

/-- **An invertible module on a scheme is quasi-coherent.** This is the form that the global
generation arguments of Chapter 31 consume. -/
instance (priority := 100) Scheme.isQuasicoherent_of_isInvertible (Y : Scheme.{u})
    (L : Y.Modules)
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] :
    L.IsQuasicoherent :=
  have : ∀ z : Y.toRingedSpace.carrier, IsLocalRing (ringStalk Y.toRingedSpace z) :=
    fun z ↦ Y.isLocalRing z
  _root_.DCAG.SheafOfModules.isQuasicoherent_of_isInvertible (X := Y.toRingedSpace) L

end DCAG.SheafOfModules

end
