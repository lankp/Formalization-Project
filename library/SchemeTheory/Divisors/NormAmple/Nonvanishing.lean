/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormAmple/Nonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# The nonvanishing locus of a global section, read in a local frame

Let `(X, 𝒪_X)` be a ringed space with local stalks and let `L` be an invertible sheaf of
`𝒪_X`-modules. Over an open `U` carrying a generator `t` of `L` a global section `s` is a unique
multiple `a · t`, and this file proves that `s` is nonvanishing at a point of `U` exactly when
`a` is: the nonvanishing locus of Tag 01CY is computed by the frame calculus of
[Stacks, Tag 0BCZ](https://stacks.math.columbia.edu/tag/0BCZ).

That identification is what connects the two ways this repository records "vanishing at a
point". `DCAG.SheafOfModules.nonvanishingLocus` is about a *global section* of an invertible
module and is what ampleness (Tag 01PS) is defined with; `DCAG.SheafOfModules.zeroAt` is about
a *map* of invertible modules and is what the norm of a map (Tag 0BCZ) is characterized by. For
a map `φ` out of a module carrying a nowhere-vanishing global section `g`, the last result below
says the two agree: the nonvanishing locus of `φ(g)` is the complement of the vanishing locus of
`φ`. Taking `g` to be the unit section of the structure sheaf turns a global section of `L` into
a map `𝒪_X ⟶ L` with the same locus, which is how Tag 0BD0 feeds a section into Tag 0BCZ.

## Main results

* `DCAG.SheafOfModules.exists_smul_grpGerm_eq_of_generator`: a local generator generates every
  stalk over its open.
* `DCAG.SheafOfModules.notMem_maximalIdeal_smul_top_of_generator`: **the germ of a local
  generator lies outside `𝔪_x L_x`**, that is, a generator is nonvanishing.
* `DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm`: **the nonvanishing locus of
  a global section, read off a local frame.**

## Implementation notes

The germ of a generator is shown to be a unit under *some* identification `L_x ≃ₗ 𝒪_{X,x}`
rather than by exhibiting a basis: the stalk of an invertible module over a local ring is free
of rank one (`DCAG.SheafOfModules.Invertible.nonempty_linearEquiv_of_module_invertible`,
through `DCAG.SheafOfModules.stalkPairing`), and a cyclic generator of a free rank-one module
has unit image. No finiteness of the stalk is used, which is the same route as the converse half
of Tag 0B8M in `library/Preliminaries/SheavesOfModules/InvertibleTrivialization/Basic.lean`.

The frame-independence of the answer is not reproved here: both sides of the last result are
computed in *one* frame, chosen at the point, and the two existing frame-independence
statements — `DCAG.SheafOfModules.zeroAt_iff_evaluation_eq_zero` for a map and the frame
calculus behind it — do the rest.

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

/-- **The germ of a local generator is nonvanishing.** -/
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

/-- **The nonvanishing locus read off a local frame.** -/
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
