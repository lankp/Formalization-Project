/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Nilpotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication

/-!
# Powers of sections of an invertible module over an open

## Main definitions

* `DCAG.SheafOfModules.Invertible.sectionPowOver`: the powers of a section over an open.

## Main results

* `DCAG.SheafOfModules.Invertible.sectionPowOver_smul`: `(c • x)^k = c^k • x^k`.
* `DCAG.SheafOfModules.eval_eq_zero_of_iSup_eq_top`: a global section that is zero on the members of
  an open cover is zero.
* `DCAG.SheafOfModules.isInvertible_of_tensorInvertible`: comparison of the two definitions of
  invertible modules.
* `AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_generator`: the
  nonvanishing locus of a section in terms of its coefficient in a local generator.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpGerm)

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- A global section of a sheaf of modules that is zero on the members of an open cover is zero. -/
theorem eval_eq_zero_of_iSup_eq_top {M : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (m : M.sections) {ι : Type*} (U : ι → Opens X.carrier) (hcov : (⨆ i, U i) = ⊤)
    (h : ∀ i, m.eval (op (U i)) = 0) (V : Opens X.carrier) : m.eval (op V) = 0 := by
  have hres : ∀ W : Opens X.carrier,
      M.val.map (homOfLE (le_top (a := W))).op (m.eval (op ⊤)) = m.eval (op W) := fun W ↦
    PresheafOfModules.sections_property m (homOfLE (le_top (a := W))).op
  have htop : m.eval (op ⊤) = 0 := by
    refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) ⟨M.val.presheaf, M.isSheaf⟩ ⊤ _ 0
      fun y hy ↦ ?_
    obtain ⟨i, hyi⟩ : ∃ i, y ∈ U i :=
      Opens.mem_iSup.1 (hcov ▸ (Opens.mem_top y : y ∈ (⊤ : Opens X.carrier)))
    change grpGerm X M.val y ⊤ hy (m.eval (op ⊤)) = grpGerm X M.val y ⊤ hy 0
    rw [map_zero]
    have e1 : grpGerm X M.val y (U i) hyi
        (M.val.map (homOfLE (le_top (a := U i))).op (m.eval (op ⊤)))
        = grpGerm X M.val y ⊤ hy (m.eval (op ⊤)) :=
      TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.val.presheaf
        (homOfLE (le_top (a := U i))) y hyi (m.eval (op ⊤))
    rw [← e1, hres, h i, map_zero]
  rw [← hres V, htop]
  exact map_zero _

/-- A module that is invertible in the sense of `DCAG.SheafOfModules.IsInvertible` is
so in the sense of `DCAG.SheafOfModules.IsInvertible`. -/
theorem isInvertible_of_tensorInvertible
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [h : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L] :
    IsInvertible X.presheaf (structureSheafRing X).property L := by
  obtain ⟨F, hF, ⟨u⟩⟩ := h.exists_tensorFunctor
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules.Invertible

variable {X : RingedSpace.{u, u}}
  (L : _root_.SheafOfModules.{u} (structureSheafRing X))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- The `k`-th power of a section of `L^{⊗ n}` over an open. -/
def sectionPowOver {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) :
    (k : ℕ) → Lpow[n * k].val.obj U
  | 0 => (sectionOne X.presheaf (structureSheafRing X).property L).eval U
  | k + 1 => sectionMulOver L (n * k) n U (sectionPowOver U x k) x

/-- The zeroth power of a section over an open is the unit section. -/
theorem sectionPowOver_zero {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) :
    sectionPowOver L U x 0
      = (sectionOne X.presheaf (structureSheafRing X).property L).eval U := rfl

/-- The power of exponent `k + 1` of `x` is its `k`-th power times `x`. -/
theorem sectionPowOver_succ {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) (k : ℕ) :
    sectionPowOver L U x (k + 1)
      = sectionMulOver L (n * k) n U (sectionPowOver L U x k) x := rfl

/-- The restriction to `U` of the power of a global section is the power of the restriction. -/
theorem eval_sectionPow' {n : ℕ} (s : Lpow[n].sections) (U : (Opens X.carrier)ᵒᵖ) (k : ℕ) :
    (sectionPow' L s k).eval U = sectionPowOver L U (s.eval U) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sectionPow'_succ, sectionMul'_eval, ih, sectionPowOver_succ]

/-- The powers of a multiple of a section: `(c • x)^k = c^k • x^k`. -/
theorem sectionPowOver_smul {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U)
    (x : Lpow[n].val.obj U) (k : ℕ) :
    sectionPowOver L U (c • x) k = c ^ k • sectionPowOver L U x k := by
  induction k with
  | zero => rw [sectionPowOver_zero, sectionPowOver_zero, pow_zero, one_smul]
  | succ k ih =>
      rw [sectionPowOver_succ, sectionPowOver_succ, ih, sectionMulOver_smul_left,
        sectionMulOver_smul_right, smul_smul, ← pow_succ]

end DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

variable {X : Scheme.{u}} (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- Let `g` generate `L^{⊗ n}` over `U` and let the global section `s` be `a • g` there. The basic
open of `a` is the intersection of `U` with the nonvanishing locus of `s`. -/
theorem basicOpen_eq_inf_nonvanishingOpen_of_generator {n : ℕ} (s : Lpow[n].sections)
    {U : X.Opens} (g : GeneratorSections X.toRingedSpace Lpow[n] U) (a : Γ(X, U))
    (ha : s.eval (op U) = a • g.val) :
    X.basicOpen a = nonvanishingOpen (X := X.toRingedSpace) Lpow[n] s ⊓ U := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hxU : x ∈ U := X.basicOpen_le a hx
    exact ⟨(mem_nonvanishingLocus_iff_isUnit_ringGerm Lpow[n] s g a ha x hxU).mpr
      ((isUnit_ringGerm_iff_mem_basicOpen a x hxU).mpr hx), hxU⟩
  · exact (isUnit_ringGerm_iff_mem_basicOpen a x hx.2).mp
      ((mem_nonvanishingLocus_iff_isUnit_ringGerm Lpow[n] s g a ha x hx.2).mp hx.1)

end AlgebraicGeometry.Scheme.Modules
