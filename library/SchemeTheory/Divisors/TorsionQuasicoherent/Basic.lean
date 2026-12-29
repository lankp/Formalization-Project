/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TorsionQuasicoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
public import SchemeTheory.Divisors.TorsionSubsheaf.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Away
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence of the torsion subsheaf

Let `X` be an integral scheme and `F` a quasi-coherent `𝒪_X`-module. This file proves that the
torsion subsheaf `torsionSubsheaf F` of `F` -- equivalently, by
`torsionSubmodule_eq_torsionSubsheaf`, the supremum `torsionSubmodule F` of all submodule
sheaves of `F` with torsion sections -- is quasi-coherent.

## Implementation notes

Quasi-coherence of a subsheaf cannot be read off a presentation, so it is checked through the
localization criterion `isQuasicoherent_of_isLocalizedModule_restrictₗ`: it suffices that for
each affine open `U` and each `a : Γ(X, U)`, the torsion sections over `X.basicOpen a` are the
localization away from `a` of the torsion sections over `U`. The three conditions of
`IsLocalizedModule.Away.mk_of_addCommGroup` are discharged as follows, the corresponding
statements for `F` itself coming from `QuasicoherentBaseChange.isLocalizedModule_restrictₗ`.

* That `a` acts invertibly on the torsion sections over `X.basicOpen a` is purely a germ
  computation: the germ of `a` is a unit at each point of `X.basicOpen a`, and dividing a
  torsion germ by a unit leaves it torsion (`isTorsionElement_of_isUnit_smul`).
* Injectivity up to powers of `a` is inherited from `F` verbatim, the torsion sections being a
  subobject.
* Surjectivity up to powers of `a` is the one place where [Stacks, Tag 0AXR] is needed: a
  section of `F` over `U` whose restriction to `X.basicOpen a` is torsion must itself be
  torsion. The argument runs through the generic point `η` of `X`, which lies in every nonempty
  open: the local ring at `η` is a field, so a torsion germ there vanishes, a vanishing germ
  means the section dies on some basic open `X.basicOpen c` with `c ≠ 0`, and the localization
  property of `F` away from `c` then produces the single annihilator `c ^ n` on all of `U`.

The torsion subsheaf is bundled as `torsionModule F : X.Modules`, with `mk` and `val` naming
the two directions of the (definitional) identification of its sections with the torsion
sections of `F`. The type `X.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` that does
not unfold at instance-reducible transparency, so without this bundling the
`Module Γ(X, U) Γ(_, U)` instance of `AlgebraicGeometry.Scheme.Modules` is not found for
`(torsionSubsheaf F).toSheafOfModules`.

The field structure on the local ring at the generic point is used only through
`isUnit_of_ne_zero_stalk_genericPoint`: a `Field` instance in the local context is picked up in
preference to the `CommRingCat` structure when elaborating scalar multiplication, and then the
module structure on the stalk of `F` is no longer found.

## References

* [Stacks Project, Tag 0AXT](https://stacks.math.columbia.edu/tag/0AXT)
* [Stacks Project, Tag 0AXR](https://stacks.math.columbia.edu/tag/0AXR)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.TorsionSubsheaf

universe u

namespace DCAG.AlgebraicGeometry.TorsionQuasicoherent

variable {X : Scheme.{u}}

/-! ### The generic point -/

/-- The generic point of an irreducible scheme belongs to every nonempty open. -/
@[ega "0 2.1.2" "irreducible schemes"]
theorem genericPoint_mem [IrreducibleSpace X] (U : X.Opens) [h : Nonempty U] :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

/-! ### Torsion sections on an affine open -/

/-- A section of a quasi-coherent module over an affine open `U` that dies on `X.basicOpen a` is
killed by a power of `a`. -/
private theorem exists_pow_smul_eq_zero_of_map_eq_zero (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U)) {s : Γ(F, U)}
    (hs : F.presheaf.map (homOfLE (X.basicOpen_le a)).op s = 0) : ∃ n : ℕ, a ^ n • s = 0 := by
  let := moduleOfLE F (X.basicOpen_le a)
  have hloc : IsLocalizedModule.Away a (restrictₗ F (X.basicOpen_le a)) :=
    isLocalizedModule_restrictₗ F hU a rfl (X.basicOpen_le a)
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq a
    (show restrictₗ F (X.basicOpen_le a) s = restrictₗ F (X.basicOpen_le a) 0 by
      rw [map_zero]; exact hs)
  exact ⟨n, by rw [hn, smul_zero]⟩

/-- On an affine open of an integral scheme, a section of a quasi-coherent module whose germ at
the generic point vanishes is annihilated by a nonzero function: the section already dies on a
basic open `X.basicOpen c` containing the generic point, so `c ≠ 0`, and the sections of `F`
over `X.basicOpen c` are the localization of `Γ(F, U)` away from `c`. -/
theorem exists_ne_zero_smul_eq_zero [IsIntegral X] (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {s : Γ(F, U)}
    (hs : F.presheaf.germ U (genericPoint X) (genericPoint_mem U) s = 0) :
    ∃ b : Γ(X, U), b ≠ 0 ∧ b • s = 0 := by
  have hη : genericPoint X ∈ U := genericPoint_mem U
  obtain ⟨W, hηW, i, j, hW⟩ :=
    F.presheaf.germ_eq (genericPoint X) hη hη s 0 (by rw [hs, map_zero])
  rw [map_zero] at hW
  obtain ⟨c, hcW, hηc⟩ := hU.exists_basicOpen_le ⟨genericPoint X, hηW⟩ hη
  have hc : c ≠ 0 := fun h ↦ by simp [h, Scheme.basicOpen_zero] at hηc
  have hcomp : (homOfLE (X.basicOpen_le c) : X.basicOpen c ⟶ U) = homOfLE hcW ≫ i :=
    Subsingleton.elim _ _
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_map_eq_zero F hU c
    (by rw [hcomp, op_comp, Functor.map_comp_apply, hW, map_zero])
  exact ⟨c ^ n, pow_ne_zero n hc, hn⟩

/-! ### Invertible scalars on a module -/

/-- Multiplication by `r` is a unit of `Module.End R M` as soon as it is bijective. -/
theorem isUnit_algebraMap_end {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {r : R} (hinj : ∀ m₁ m₂ : M, r • m₁ = r • m₂ → m₁ = m₂)
    (hsurj : ∀ m : M, ∃ m' : M, r • m' = m) :
    IsUnit (algebraMap R (Module.End R M) r) :=
  (Module.End.isUnit_iff _).mpr
    ⟨fun _ _ h ↦ hinj _ _ (by simpa only [Module.algebraMap_end_apply] using h), fun m ↦ by
      obtain ⟨m', hm'⟩ := hsurj m
      exact ⟨m', by simpa only [Module.algebraMap_end_apply] using hm'⟩⟩

/-- In a localization away from `r`, multiplication by `r` is bijective. -/
theorem smul_bijective_of_isLocalizedModule {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (r : R)
    [IsLocalizedModule.Away r f] :
    (∀ n₁ n₂ : N, r • n₁ = r • n₂ → n₁ = n₂) ∧ ∀ n : N, ∃ n' : N, r • n' = n := by
  have h := (Module.End.isUnit_iff _).mp (IsLocalizedModule.Away.isUnit_algebraMap f r)
  refine ⟨fun n₁ n₂ hn ↦ h.1 (by simpa only [Module.algebraMap_end_apply] using hn), fun n ↦ ?_⟩
  obtain ⟨n', hn'⟩ := h.2 n
  exact ⟨n', by simpa only [Module.algebraMap_end_apply] using hn'⟩

end DCAG.AlgebraicGeometry.TorsionQuasicoherent

end
