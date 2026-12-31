/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Reflexive/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Torsion-free and dual modules on a scheme

Let `X` be a scheme. The *dual* of an `𝒪_X`-module `F` is the internal Hom `SheafHom(F, 𝒪_X)`. A
local section of `F` is *torsion* when its germ at every point of its domain is a torsion element of
the stalk, and `F` is *torsion free* when its only torsion local sections are zero.

## Main definitions

* `dualSheaf`: the dual `F^∨ = SheafHom(F, 𝒪_X)` of a module on a scheme: the internal Hom from `F`
  into the structure sheaf
* `dualPairing`: the value of a local section `t` of `F^∨` over `U` on a local section `x` of `F`
  over the open `W.left` lying over `U`
* `IsTorsionSection`: a local section of a module on a scheme is *torsion* if its germ at every
  point of its domain is a torsion element of the stalk
* `IsTorsionFree`: a module on a scheme is *torsion free* if every torsion local section vanishes

## References

* [Stacks Project, Tag 0AVR](https://stacks.math.columbia.edu/tag/0AVR)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0AY2](https://stacks.math.columbia.edu/tag/0AY2)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-- The dual `F^∨ = SheafHom(F, 𝒪_X)` of a module on a scheme: the internal Hom from `F` into
the structure sheaf.  Its sections over an open `U` are the morphisms `F|_U ⟶ 𝒪_U` of
`𝒪_U`-modules. -/
@[ega "0 4.1.5",
  ega "0 5.4.2",
  ega "IV 18.5.1",
  sga "3 I 4.6.5.1",
  sga "3 III 0.6",
  sga "3 VIIA 4.3.3"]
public noncomputable def dualSheaf (F : X.Modules) : X.Modules where
  val := internalHom X.sheaf.obj F.val (SheafOfModules.unit (structureSheaf X.sheaf)).val
  isSheaf := internalHom_isSheaf X.sheaf.obj F.val
    (SheafOfModules.unit (structureSheaf X.sheaf)).val
    (SheafOfModules.unit (structureSheaf X.sheaf)).isSheaf

/-- The value of a local section `t` of `F^∨` over `U` on a local section `x` of `F` over the
open `W.left` lying over `U`. -/
public noncomputable def dualPairing (F : X.Modules) {U : X.Opens} (t : Γ(dualSheaf F, U))
    (W : Over U) (x : Γ(F, W.left)) : Γ(X, W.left) :=
  (t.app (op W)).hom x

/-- The `𝒪_X(U)`-action on the sections of `F^∨` over `U` is pointwise multiplication. -/
@[simp] public theorem dualPairing_smul (F : X.Modules) {U : X.Opens} (a : Γ(X, U))
    (t : Γ(dualSheaf F, U)) (W : Over U) (x : Γ(F, W.left)) :
    dualPairing F (a • t) W x = X.presheaf.map W.hom.op a * dualPairing F t W x :=
  rfl

/-- Restricting a section of `F^∨` restricts the corresponding morphism. -/
@[simp] public theorem dualPairing_map (F : X.Modules) {U V : X.Opens} (hVU : V ≤ U)
    (t : Γ(dualSheaf F, U)) (W : Over V) (x : Γ(F, W.left)) :
    dualPairing F ((dualSheaf F).presheaf.map (homOfLE hVU).op t) W x =
      dualPairing F t (Over.mk (W.hom ≫ homOfLE hVU)) x :=
  rfl

/-- The pairing of a section of `F^∨` with sections of `F` commutes with restriction. -/
public theorem dualPairing_naturality (F : X.Modules) {U : X.Opens} (t : Γ(dualSheaf F, U))
    {W W' : Over U} (g : W' ⟶ W) (x : Γ(F, W.left)) :
    dualPairing F t W' (F.presheaf.map g.left.op x) =
      X.presheaf.map g.left.op (dualPairing F t W x) :=
  PresheafOfModules.naturality_apply t (op g) x

/-- A local section of a module on a scheme is *torsion* if its germ at every point of its domain is
a torsion element of the stalk. -/
@[stacks 0AVR "part (1)", ega "I 7.4.1" "torsion section"]
public def IsTorsionSection (F : X.Modules) {U : X.Opens} (s : Γ(F, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), ∃ r : X.presheaf.stalk x,
    r ≠ 0 ∧ r • F.presheaf.germ U x hx s = 0

/-- A module on a scheme is *torsion free* if every torsion local section vanishes. -/
@[stacks 0AVR "part (2)", ega "I 7.4.1" "torsion free", ega "IV 20.1.5" "quasi-coherent case"]
public def IsTorsionFree (F : X.Modules) : Prop :=
  ∀ (U : X.Opens) (s : Γ(F, U)), IsTorsionSection F s → s = 0

/-- Unfolding of torsion freeness. -/
public theorem isTorsionFree_iff (F : X.Modules) :
    IsTorsionFree F ↔ ∀ (U : X.Opens) (s : Γ(F, U)), IsTorsionSection F s → s = 0 :=
  Iff.rfl

/-- A torsion germ is witnessed by an honest function on a neighbourhood: if the germ of `s`
at `x` is torsion, then on some neighbourhood `W ⊆ U` of `x` there is a function `a` with
nonzero germ at `x` which annihilates `s|_W`. -/
public theorem exists_annihilator_of_isTorsionSection {F : X.Modules} {U : X.Opens}
    {s : Γ(F, U)} {x : X} (hx : x ∈ U)
    (h : ∃ r : X.presheaf.stalk x, r ≠ 0 ∧ r • F.presheaf.germ U x hx s = 0) :
    ∃ (W : X.Opens) (hWU : W ≤ U) (hxW : x ∈ W) (a : Γ(X, W)),
      X.presheaf.germ W x hxW a ≠ 0 ∧ a • F.presheaf.map (homOfLE hWU).op s = 0 := by
  obtain ⟨r, hr, hrs⟩ := h
  obtain ⟨V, hxV, b, hb⟩ := X.presheaf.exists_germ_eq r
  have hxW₀ : x ∈ V ⊓ U := ⟨hxV, hx⟩
  have hW₀U : (V ⊓ U : X.Opens) ≤ U := inf_le_right
  have hW₀V : (V ⊓ U : X.Opens) ≤ V := inf_le_left
  have hgerm : ∀ (W : X.Opens) (hxW : x ∈ W) (hWV : W ≤ V),
      X.presheaf.germ W x hxW (X.presheaf.map (homOfLE hWV).op b) = r := fun W hxW hWV => by
    rw [X.presheaf.germ_res_apply, hb]
  have hzero : F.presheaf.germ (V ⊓ U) x hxW₀
      (X.presheaf.map (homOfLE hW₀V).op b •
        F.presheaf.map (homOfLE hW₀U).op s) = F.presheaf.germ (V ⊓ U) x hxW₀ 0 := by
    exact (F.val.germ_smul x (V ⊓ U) hxW₀ _ _).trans ((congrArg₂ (· • ·) (hgerm _ hxW₀ hW₀V)
      (F.presheaf.germ_res_apply _ _ _ _)).trans (hrs.trans (map_zero _).symm))
  obtain ⟨N, hxN, iN, iN', hN⟩ := F.presheaf.germ_eq x hxW₀ hxW₀ _ (0 : Γ(F, V ⊓ U)) hzero
  have hNzero : F.presheaf.map iN.op
      (X.presheaf.map (homOfLE hW₀V).op b •
        F.presheaf.map (homOfLE hW₀U).op s) = 0 := by
    rw [hN, map_zero]
  have hNW₀ : N ≤ V ⊓ U := leOfHom iN
  have hiN₂ : iN = homOfLE hNW₀ := Subsingleton.elim _ _
  refine ⟨N, le_trans hNW₀ hW₀U, hxN,
    X.presheaf.map (homOfLE (le_trans hNW₀ hW₀V)).op b, ?_, ?_⟩
  · rwa [hgerm]
  · rw [hiN₂, Scheme.Modules.map_smul] at hNzero
    refine Eq.trans ?_ hNzero
    congr 1
    · exact ConcreteCategory.congr_hom (X.presheaf.map_comp _ _) b
    · exact F.presheaf.map_comp_apply _ _ _

end DCAG.AlgebraicGeometry.ReflexiveModules
