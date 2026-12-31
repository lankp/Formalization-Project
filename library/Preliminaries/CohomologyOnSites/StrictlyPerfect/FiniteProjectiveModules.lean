/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/MapOutOfALocallyConstantComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on finite projective
modules; docstrings.
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafFiniteness

/-!
# Strictly perfect complexes from finite projective modules

Let `Λ` be a ring, `R` a sheaf of rings on a site, and `Φ` a right exact additive functor from the
`Λ`-modules to the `R`-modules that sends `Λ` to `R`, such as the constant sheaf. Then `Φ` sends
bounded complexes of finite projective modules to strictly perfect complexes.

## Main results

* `DCAG.SheafOfModules.isDirectSummandOfFiniteFree_obj_of_finite_projective`
* `DCAG.SheafOfModules.isStrictlyPerfect_mapHomologicalComplex_of_finite_projective`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

variable {Λ : Type w} [Ring Λ] {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Presheaves of modules have coproducts. -/
local instance (priority := high) (K : Type w) :
    HasColimitsOfShape (Discrete K) (PresheafOfModules.{w} R.obj) :=
  PresheafOfModules.hasColimitsOfShape _ _

/-- The functor `Φ` sends the module `Λ^I` to the free module on `I`. -/
noncomputable def freeIsoMapFinitePi (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R)
    [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R)
    (I : Type w) [Fintype I] [DecidableEq I] :
    _root_.SheafOfModules.free (R := R) I ≅ Φ.obj (ModuleCat.of Λ (I → Λ)) :=
  letI e1 : _root_.SheafOfModules.free (R := R) I ≅
      ∐ (fun _ : I ↦ Φ.obj (ModuleCat.of Λ Λ)) :=
    HasColimit.isoOfNatIso (Discrete.natIso (fun _ ↦ e.symm))
  e1 ≪≫ (HasColimit.isoOfNatIso
      (Discrete.compNatIsoDiscrete (fun _ : I ↦ ModuleCat.of Λ Λ) Φ)).symm ≪≫
    (preservesColimitIso Φ (Discrete.functor (fun _ : I ↦ ModuleCat.of Λ Λ))).symm ≪≫
    Φ.mapIso (DCAG.SheafOfModules.Constant.coprodIsoPi I)

/-- The functor `Φ` sends finite projective modules to direct summands of finite free modules. -/
theorem isDirectSummandOfFiniteFree_obj_of_finite_projective
    (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R) [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R) (M : ModuleCat.{w} Λ)
    (hfin : Module.Finite Λ M) (hproj : Module.Projective Λ M) :
    IsDirectSummandOfFiniteFree R (Φ.obj M) := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Λ M
  let τ : ModuleCat.of Λ (Fin n → Λ) ≅ ModuleCat.of Λ (ULift.{w} (Fin n) → Λ) :=
    (LinearEquiv.funCongrLeft Λ Λ (Equiv.ulift.{w} (α := Fin n))).toModuleIso
  have hir : (ModuleCat.ofHom g ≫ τ.hom) ≫ (τ.inv ≫ ModuleCat.ofHom f) = 𝟙 M := by
    rw [Category.assoc, ← Category.assoc τ.hom, τ.hom_inv_id, Category.id_comp,
      ← ModuleCat.ofHom_comp, hfg, ModuleCat.ofHom_id]
  refine (isDirectSummandOfFiniteFree_iff_free R (Φ.obj M)).mpr
    ⟨n, Φ.map (ModuleCat.ofHom g ≫ τ.hom) ≫ (freeIsoMapFinitePi Φ e (ULift.{w} (Fin n))).inv,
      (freeIsoMapFinitePi Φ e (ULift.{w} (Fin n))).hom ≫
        Φ.map (τ.inv ≫ ModuleCat.ofHom f), ?_⟩
  rw [Category.assoc, ← Category.assoc _ _ (Φ.map (τ.inv ≫ ModuleCat.ofHom f)),
    Iso.inv_hom_id, Category.id_comp, ← Φ.map_comp, hir, CategoryTheory.Functor.map_id]

/-- The functor `Φ` sends bounded complexes of finite projective modules to strictly perfect
complexes. -/
theorem isStrictlyPerfect_mapHomologicalComplex_of_finite_projective
    (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R) [Φ.Additive]
    [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R)
    {P : CochainComplex (ModuleCat.{w} Λ) ℤ} (hb : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hfin : ∀ i : ℤ, Module.Finite Λ (P.X i)) (hproj : ∀ i : ℤ, Module.Projective Λ (P.X i)) :
    IsStrictlyPerfect R ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  bounded := hb.subset fun _ hi hz ↦ hi (Functor.map_isZero Φ hz)
  termDirectSummand i :=
    isDirectSummandOfFiniteFree_obj_of_finite_projective Φ e (P.X i) (hfin i) (hproj i)

end DCAG.SheafOfModules

end
