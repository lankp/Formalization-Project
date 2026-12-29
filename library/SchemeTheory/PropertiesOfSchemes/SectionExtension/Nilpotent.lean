/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Nilpotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# A section of an invertible module with empty nonvanishing locus is nilpotent

Let `X` be a scheme and `L` an invertible `𝒪_X`-module.  A global section `s` of `L^{⊗ n}` has a
nonvanishing locus `X_s` ([Stacks, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)), and if
`X_s` is empty then `s` is *nilpotent*: some power `s^N`, a global section of `L^{⊗ nN}`, is zero.
This file proves that, and the local calculus of powers of sections over an open that it needs.

The hypothesis is **quasi-compactness of `X` and nothing else**: no reducedness, no Noetherian
hypothesis and no bound on the dimension.  On a reduced scheme `N = 1` works, by
`AlgebraicGeometry.Scheme.eq_zero_of_basicOpen_eq_bot`; the point of the statement below is
precisely the non-reduced case, where `s` vanishes at every point and is not zero, and where the
*uniformity* of the nilpotence exponent is what quasi-compactness buys.

## The route

Over an open `U` carrying a frame `g` of `L^{⊗ n}` — which exists near every point, `L` being
invertible — the section is a unique multiple `s|_U = a · g` of the frame, and
`DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm` says that `s` is nonvanishing at
a point of `U` exactly when `a` is.  So an empty `X_s` makes the basic open `X_a` empty, and on a
*compact* `U` that forces `a` to be nilpotent
(`AlgebraicGeometry.Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact`).  The power of a section
over an open is the corresponding power of its coefficient times the power of the frame
(`sectionPowOver_smul`), so `s^N|_U = a^N · g^N = 0`.  Finitely many such `U` cover a quasi-compact
`X`, the largest of their exponents works for all of them at once, and a section of a sheaf
vanishing on an open cover is zero.

## Main definitions

* `DCAG.SheafOfModules.Invertible.sectionPowOver`: the `k`-th power of a section of `L^{⊗ n}`
  **over an open**, built from `DCAG.SheafOfModules.Invertible.sectionMulOver`.  The global
  `sectionPow'` is its value on a global section, `eval_sectionPow'`.

## Main results

* `DCAG.SheafOfModules.eval_eq_zero_of_iSup_eq_top`: a global section of a sheaf of modules
  vanishing on an open cover vanishes.
* `DCAG.SheafOfModules.isInvertible_of_tensorInvertible`: the two `IsInvertible` classes of this
  development agree.
* `DCAG.SheafOfModules.Invertible.sectionPowOver_smul`: `(c · x)^k = c^k · x^k` over an open.
* `AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_generator`: **the basic
  open of the coefficient of a section in a local frame is the part of the nonvanishing locus
  inside the frame's open.**

## Implementation notes

`DCAG.SheafOfModules.IsInvertible` and `AlgebraicGeometry.SheafOfModules.IsInvertible` are the
same definition written twice as two constants, and
`library/Preliminaries/SheavesOfModules/NonvanishingTrivialization/Basic.lean` records, at its line
76,
that no bridge between them exists.  `isInvertible_of_tensorInvertible` is that bridge, written as
a theorem rather than an instance so that it changes no instance search anywhere else; it is used
once below, to reach the local frames of
`DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible` from the class that
`DCAG.SheafOfModules.Invertible.tensorPowerModule'` binds.

**The two classes' paths are crossed relative to their names**, so pairing them by the order they
are mentioned in gets them the wrong way round: `DCAG.SheafOfModules.IsInvertible` is declared in
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorInvertible.lean`, and
`AlgebraicGeometry.SheafOfModules.IsInvertible` in
`library/Preliminaries/SheavesOfModules/Invertible.lean`.  Neither the path nor the single field
name
distinguishes them; only the namespace does.

Powers of sections are taken through `sectionMulOver` rather than through the monoidal
`DCAG.SheafOfModules.Invertible.sectionMul` of
`library/Preliminaries/SheavesOfModules/GradedSectionRing/Basic.lean`, for the following reason:
only the `sectionMulOver` spelling has an evaluation rule over an open, and the whole argument here
is a computation over an open.  The two products are not identified anywhere in the development.

No `@[stacks]` attribute is attached.  The statement is the nilpotence step that the proof of
[Stacks, Tag 09NX] needs in order to replace a section by a power vanishing on a closed subscheme;
09NX is the ampleness criterion, which is not proved here, and the source states this step nowhere
as a numbered result.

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

/-- **A global section of a sheaf of modules vanishing on an open cover vanishes.** -/
theorem eval_eq_zero_of_iSup_eq_top {M : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (m : M.sections) {ι : Type*} (U : ι → Opens X.carrier) (hcov : (⨆ i, U i) = ⊤)
    (h : ∀ i, m.eval (op (U i)) = 0) (V : Opens X.carrier) : m.eval (op V) = 0 := by
  have hres : ∀ W : Opens X.carrier,
      M.val.map (homOfLE (le_top (a := W))).op (m.eval (op ⊤)) = m.eval (op W) := fun W =>
    PresheafOfModules.sections_property m (homOfLE (le_top (a := W))).op
  have htop : m.eval (op ⊤) = 0 := by
    refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) ⟨M.val.presheaf, M.isSheaf⟩ ⊤ _ 0
      fun y hy => ?_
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

/-- An invertible sheaf in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible` is
invertible in the sense of `DCAG.SheafOfModules.IsInvertible`. -/
theorem isInvertible_of_tensorInvertible
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [h : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L] :
    IsInvertible X.presheaf (structureSheafRing X).property L := by
  obtain ⟨F, hF, ⟨u⟩⟩ := h.exists_tensorFunctor
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules.Invertible

variable {X : RingedSpace.{u, u}}
  (L : _root_.SheafOfModules.{u} (structureSheafRing X))
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- The `k`-th power of a section of `L^{⊗ n}` **over an open**. -/
def sectionPowOver {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) :
    (k : ℕ) → Lpow[n * k].val.obj U
  | 0 => (sectionOne X.presheaf (structureSheafRing X).property L).eval U
  | k + 1 => sectionMulOver L (n * k) n U (sectionPowOver U x k) x

/-- The `0`-th power of a section over an open is the unit section. -/
theorem sectionPowOver_zero {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) :
    sectionPowOver L U x 0
      = (sectionOne X.presheaf (structureSheafRing X).property L).eval U := rfl

/-- The `(k + 1)`-th power of a section `x` over an open is the product of its `k`-th power
with `x`. -/
theorem sectionPowOver_succ {n : ℕ} (U : (Opens X.carrier)ᵒᵖ) (x : Lpow[n].val.obj U) (k : ℕ) :
    sectionPowOver L U x (k + 1)
      = sectionMulOver L (n * k) n U (sectionPowOver L U x k) x := rfl

/-- The power of a global section, read over an open, is the power of its value there. -/
theorem eval_sectionPow' {n : ℕ} (s : Lpow[n].sections) (U : (Opens X.carrier)ᵒᵖ) (k : ℕ) :
    (sectionPow' L s k).eval U = sectionPowOver L U (s.eval U) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sectionPow'_succ, sectionMul'_eval, ih, sectionPowOver_succ]

/-- Powers of a scalar multiple over an open. -/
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
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- **The basic open of the coefficient of a section in a local frame** is the part of the
nonvanishing locus lying inside the frame's open.  This is
`AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_smul_eq` with the global
trivializing section replaced by a local frame, which is the only form available when `L` has no
nowhere-vanishing global section. -/
theorem basicOpen_eq_inf_nonvanishingOpen_of_generator {n : ℕ} (s : Lpow[n].sections)
    {U : X.Opens} (g : GeneratorSections X.toRingedSpace Lpow[n] U) (a : Γ(X, U))
    (ha : s.eval (op U) = a • g.val) :
    X.basicOpen a = nonvanishingOpen (X := X.toRingedSpace) Lpow[n] s ⊓ U := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have hxU : x ∈ U := X.basicOpen_le a hx
    exact ⟨(mem_nonvanishingLocus_iff_isUnit_ringGerm Lpow[n] s g a ha x hxU).mpr
      ((isUnit_ringGerm_iff_mem_basicOpen a x hxU).mpr hx), hxU⟩
  · exact (isUnit_ringGerm_iff_mem_basicOpen a x hx.2).mp
      ((mem_nonvanishingLocus_iff_isUnit_ringGerm Lpow[n] s g a ha x hx.2).mp hx.1)

end AlgebraicGeometry.Scheme.Modules

end
