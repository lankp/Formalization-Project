/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormAmple/Nonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# The nonvanishing locus of a section and local generators

Let `L` be an invertible module on a space with local rings as stalks, and `t` a generator of `L`
over an open.

## Main results

* `DCAG.SheafOfModules.exists_smul_grpGerm_eq_of_generator`: the germs of `t` generate the stalks.
* `DCAG.SheafOfModules.notMem_maximalIdeal_smul_top_of_generator`: `t` vanishes nowhere.
* `DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm`: a global section `a t` is
  nonzero at a point if and only if the germ of `a` is a unit.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0BCZ](https://stacks.math.columbia.edu/tag/0BCZ)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry IsLocalRing
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)

universe u

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : RingedSpace.{u, u}}

/-- A local generator generates the stalk at every point of its open. -/
theorem exists_smul_grpGerm_eq_of_generator
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    {U : Opens X.carrier} (t : GeneratorSections X L U) (x : X.carrier) (hx : x ∈ U)
    (m : grpStalk X L.val x) :
    ∃ c : ringStalk X x, c • grpGerm X L.val x U hx t.val = m := by
  obtain ⟨V, hxV, mV, hmV⟩ := exists_grpGerm_eq X L.val x m
  have hxW : x ∈ V ⊓ U := ⟨hxV, hx⟩
  obtain ⟨c, hc⟩ := (t.property (V ⊓ U) inf_le_right).2
    (L.val.restrictₛₗ (homOfLE (inf_le_left : V ⊓ U ≤ V)).op mV)
  refine ⟨ringGerm X x (V ⊓ U) hxW c, ?_⟩
  have h2 : grpGerm X L.val x (V ⊓ U) hxW
      (L.val.restrictₛₗ (homOfLE (inf_le_right : V ⊓ U ≤ U)).op t.val)
      = grpGerm X L.val x U hx t.val :=
    TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
      (homOfLE (inf_le_right : V ⊓ U ≤ U)) x hxW t.val
  have h1 : grpGerm X L.val x (V ⊓ U) hxW
      (L.val.restrictₛₗ (homOfLE (inf_le_left : V ⊓ U ≤ V)).op mV) = m :=
    (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
      (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW mV).trans hmV
  refine Eq.trans ?_ h1
  rw [← hc, ← h2]
  exact (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul X L.val x (V ⊓ U) hxW c
    (L.val.restrictₛₗ (homOfLE (inf_le_right : V ⊓ U ≤ U)).op t.val)).symm

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The germ of a local generator is nonvanishing. -/
theorem notMem_maximalIdeal_smul_top_of_generator
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    {U : Opens X.carrier} (t : GeneratorSections X L U) (x : X.carrier) (hx : x ∈ U) :
    grpGerm X L.val x U hx t.val ∉
      maximalIdeal (ringStalk X x) • (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  have : Module.Invertible (ringStalk X x) (grpStalk X L.val x) := .left (stalkPairing ψ x)
  obtain ⟨e⟩ := Invertible.nonempty_linearEquiv_of_module_invertible
    (ringStalk X x) (grpStalk X L.val x)
  rw [Invertible.mem_maximalIdeal_smul_top_iff e]
  refine notMem_maximalIdeal.2 ?_
  obtain ⟨c, hc⟩ := exists_smul_grpGerm_eq_of_generator L t x hx (e.symm 1)
  refine IsUnit.of_mul_eq_one c ?_
  have h := congrArg e hc
  rw [map_smul, e.apply_symm_apply] at h
  simpa [mul_comm] using h

/-- If `s = a • t` on `U` for a generator `t` of `L` over `U`, then `s` does not vanish at a point
of `U` exactly when the germ of `a` there is a unit. -/
theorem mem_nonvanishingLocus_iff_isUnit_ringGerm
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    (s : L.sections) {U : Opens X.carrier} (t : GeneratorSections X L U)
    (a : (structureSheafRing X).obj.obj (op U))
    (ha : s.eval (op U) =
      @SMul.smul ((structureSheafRing X).obj.obj (op U)) (L.val.obj (op U)) _ a t.val)
    (x : X.carrier) (hx : x ∈ U) :
    x ∈ nonvanishingLocus L s ↔ IsUnit (ringGerm X x U hx a) := by
  have hres : L.val.map (homOfLE (le_top : U ≤ ⊤)).op (s.eval (op ⊤)) = s.eval (op U) :=
    PresheafOfModules.sections_property s (homOfLE (le_top : U ≤ ⊤)).op
  have key : grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤))
      = ringGerm X x U hx a • grpGerm X L.val x U hx t.val := by
    refine Eq.trans ?_ (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule_germ_smul X L.val x
      U hx a t.val)
    refine Eq.trans ?_ (congrArg (grpGerm X L.val x U hx) (hres.trans ha))
    exact (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
      (homOfLE (le_top : U ≤ ⊤)) x hx (s.eval (op ⊤))).symm
  rw [show (x ∈ nonvanishingLocus L s) ↔
      grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) ∉
        maximalIdeal (ringStalk X x) •
          (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) from Iff.rfl,
    key, smul_notMem_maximalIdeal_smul_top_iff]
  exact and_iff_left (notMem_maximalIdeal_smul_top_of_generator L t x hx)

end RingedSpace

end DCAG.SheafOfModules

end
