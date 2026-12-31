/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/IdealPowerAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections annihilated by a power of an ideal sheaf

Let `I` be an ideal sheaf on a scheme, given as a submodule of the structure sheaf, and `F` a
module.

## Main definitions

* `AlgebraicGeometry.idealPower`: the powers of `I`.
* `AlgebraicGeometry.idealPowerAnnihilator`: the submodule of the sections of `F` annihilated by a
  power of `I` ([Stacks, Tag 01PQ]).

## Main results

* `AlgebraicGeometry.mem_idealPowerAnnihilator`: its sections.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The powers of an ideal sheaf `I`, as a decreasing family: the `n`-th one is the smallest
submodule of the structure sheaf that contains the `n`-th powers of the ideals of sections. -/
@[implicit_reducible]
noncomputable def idealPower
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) :
    ℕᵒᵈ →o (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule where
  toFun n := sInf { J | ∀ V : (Opens X)ᵒᵖ,
    (show Ideal _ from I.toSubmodule.obj V) ^ (n : ℕ) ≤ J.toSubmodule.obj V }
  monotone' _ _ h := sInf_le_sInf fun _ hJ V ↦ (Ideal.pow_le_pow_right h).trans (hJ V)

/-- The sections of `F` all of whose restrictions are annihilated by the `n`-th power of `I`, as a
submodule of the presheaf of modules of `F`. -/
noncomputable def idealPowerAnnihilatorSubmodule
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) (F : X.Modules) (n : ℕ) :
    F.val.Submodule where
  obj := fun V ↦
    { carrier := {s | ∀ (W : (TopologicalSpace.Opens X)ᵒᵖ) (f : V ⟶ W)
          (a : (X.ringCatSheaf).obj.obj W),
            a ∈ (idealPower I n).toSubmodule.obj W →
            a • F.val.presheaf.map f s = 0}
      zero_mem' := fun W f a _ ↦ (congrArg (fun z ↦ a • z)
        (map_zero (ConcreteCategory.hom (F.val.presheaf.map f)))).trans (smul_zero a)
      add_mem' := fun {x y} hx hy W f a ha ↦ ((congrArg (fun z ↦ a • z)
          (map_add (ConcreteCategory.hom (F.val.presheaf.map f)) x y)).trans
        (smul_add a _ _)).trans
        ((congrArg₂ (· + ·) (hx W f a ha) (hy W f a ha)).trans (add_zero 0))
      smul_mem' := by
        intro r s hs W f a ha
        have h := hs W f a ha
        change a • F.val.map f s = 0 at h
        change a • F.val.map f (r • s) = 0
        rw [F.val.map_smul, smul_smul]
        let _ : CommRing ((X.ringCatSheaf).obj.obj W) :=
          inferInstanceAs (CommRing (X.presheaf.obj W))
        rw [mul_comm a, ← smul_smul, h, smul_zero] }
  map := by
    intro V W f s hs Y g a ha
    change a • F.val.map g (F.val.map f s) = 0
    rw [← F.val.map_comp_apply]
    exact hs Y (f ≫ g) a ha

/-- A section of `F` that is locally annihilated by the `n`-th power of `I` is annihilated by it. -/
lemma idealPowerAnnihilatorSubmodule_isSheaf
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) (F : X.Modules) (n : ℕ) :
    ∀ ⦃V : (TopologicalSpace.Opens X)ᵒᵖ⦄ (s : F.val.obj V),
      (idealPowerAnnihilatorSubmodule I F n).toSubfunctor.sieveOfSection s ∈
        (Opens.grothendieckTopology X) V.unop →
      s ∈ (idealPowerAnnihilatorSubmodule I F n).obj V := by
  intro V s hs W f a ha
  change a • F.val.map f s = (0 : F.val.obj W)
  let N := idealPowerAnnihilatorSubmodule I F n
  let S := N.toSubfunctor.sieveOfSection s
  have hF : Presieve.IsSheaf (Opens.grothendieckTopology X)
      (F.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (SheafOfModules.isSheaf F))
  refine (hF (S.pullback f.unop)
    ((Opens.grothendieckTopology X).pullback_stable f.unop hs)).isSeparatedFor.ext ?_
  intro Y g hg
  change F.val.restrictₛₗ g.op (a • F.val.map f s) = F.val.restrictₛₗ g.op 0
  rw [map_zero]
  refine (F.val.restrictₛₗ g.op).map_smulₛₗ a _ |>.trans ?_
  let t : F.val.obj (op Y) := F.val.presheaf.map g.op (F.val.presheaf.map f s)
  change (X.ringCatSheaf.obj.map g.op).hom a • t = 0
  have helem : t = ConcreteCategory.hom (F.val.presheaf.map ((g ≫ f.unop).op)) s :=
    (F.val.presheaf.map_comp_apply f g.op s).symm
  have hmem : t ∈ N.obj (op Y) := by
    rw [helem]
    exact hg
  have hz := hmem (op Y) (𝟙 _) _ ((idealPower I n).toSubmodule.map g.op ha)
  change (X.ringCatSheaf.obj.map g.op).hom a • F.val.presheaf.map (𝟙 _) t = 0 at hz
  have hid : ConcreteCategory.hom (F.val.presheaf.map (𝟙 (op Y))) t = t :=
    congr($(F.val.presheaf.map_id (op Y)) t)
  exact (congrArg (fun z ↦ (X.ringCatSheaf.obj.map g.op).hom a • z) hid).symm.trans hz

/-- The submodule of `F` of the sections annihilated by the `n`-th power of `I` ([Stacks, Tag
01PQ]). -/
@[stacks 01PQ "ideal_power_annihilator_subsheaf"]
noncomputable def idealPowerAnnihilator
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) (F : X.Modules) (n : ℕ) :
    F.Submodule where
  toSubmodule := idealPowerAnnihilatorSubmodule I F n
  isSheaf := idealPowerAnnihilatorSubmodule_isSheaf I F n

/-- A section lies in `idealPowerAnnihilator I F n` if and only if its restrictions are annihilated
by the sections of the `n`-th power of `I`. -/
@[simp]
lemma mem_idealPowerAnnihilator
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule) (F : X.Modules) (n : ℕ)
    {V : (TopologicalSpace.Opens X)ᵒᵖ} (s : F.val.obj V) :
    s ∈ (idealPowerAnnihilator I F n).toSubmodule.obj V ↔
      ∀ (W : (TopologicalSpace.Opens X)ᵒᵖ) (f : V ⟶ W)
        (a : (X.ringCatSheaf).obj.obj W),
          a ∈ (idealPower I n).toSubmodule.obj W →
            a • F.val.presheaf.map f s = 0 :=
  Iff.rfl

end AlgebraicGeometry
