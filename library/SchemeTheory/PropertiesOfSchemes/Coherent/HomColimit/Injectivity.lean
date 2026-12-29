/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/Injectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Coherent.HomColimit.IdealPowerSections
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSections.Basic
public import SchemeTheory.PropertiesOfSchemes.QcqsLocalization
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The colimit of `Hom(Iⁿ, F)` injects into the sections away from `V(I)`

Let `X` be a quasi-compact scheme, let `I` be a quasi-coherent sheaf of ideals of finite type,
let `Z` be the closed subscheme it defines and let `U = X \ Z`. For a quasi-coherent
`𝒪_X`-module `F` this file builds the canonical map

`colim_n Hom_{𝒪_X}(Iⁿ, F) ⟶ Γ(U, F)`

and proves it injective. This is the *first* assertion of Tag 01PQ.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.idealPow`: `Iⁿ` as a sheaf of modules on `X`,
  namely `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple I n 𝒪_X`.
* `DCAG.AlgebraicGeometry.IdealPowerColimit.oneSection`: the unit section of `Iⁿ` over the
  complement of the support of `I`, where `Iⁿ` restricts to the whole structure sheaf.

## Implementation notes

**Which `Iⁿ`.** The tree carries two unrelated encodings of the powers of an ideal sheaf:
`AlgebraicGeometry.idealPower`, an order homomorphism `ℕᵒᵈ →o (SheafOfModules.unit
X.ringCatSheaf).Submodule` defined as an infimum over *all* opens, and
`DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple`, a submodule of an arbitrary sheaf of
modules defined as an infimum over the *affine* opens of `X` for an
`AlgebraicGeometry.Scheme.IdealSheafData`. This file uses the latter, because it is the only one
whose sections can be computed: `idealPowerMultiple_obj_affineOpen` identifies the sections over
an affine open `V` with `I(V)ⁿ`, which is what makes the affine statement Tag 01PM applicable, and
`idealPowerMultiple_obj_eq_top_of_disjoint_support` identifies the restriction to the complement
of the support with the whole structure sheaf, which is what defines the canonical map at all.
`idealPower` has neither computation, and its domain carries no quasi-coherence and no support.

That `idealPow I n` really is the `n`-th power of `I` as a quasi-coherent ideal sheaf — and not
merely some subsheaf squeezed between `Iⁿ` and `𝒪_X` — is recorded by
`obj_idealPow_affineOpen_eq_ideal_pow`, which identifies its sections over an affine open with
`(I ^ n).ideal V` for Mathlib's own `Pow` on `X.IdealSheafData`.

**Finite type.** The hypothesis is spelled out as `∀ V : X.affineOpens, (I.ideal V).FG` rather
than through a predicate.

**No Hom comparison.** Rather than an equivalence `Hom_{𝒪_W}(Iⁿ|_W, F|_W) ≅ Hom_A(I(W)ⁿ, M)` on
an affine open `W`, `homOnIdealPow` reads off the `A`-linear map `I(W)ⁿ → M` directly from the
sections of `φ` over `W`, and the vanishing of a section of `F` over `W` on `D(f)` is turned into
its annihilation by a power of `f` through
`DCAG.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact`.

**Kernel cost.** `val_subInclusion_app` is stated for an arbitrary pair of submodules rather
than for `idealPowMap` directly. Specialised to `idealPowerMultiple` the same `rfl` makes the
kernel unfold the defining `sInf`, which does not terminate within the heartbeat budget; with
the submodules kept as variables there is nothing to unfold.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM) (the affine case)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### The structure sheaf and subsheaves as objects of `X.Modules` -/

/-- The structure sheaf of `X`, as a sheaf of modules over itself. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf of `X` is quasi-coherent. -/
local instance instIsQuasicoherentStructureModule (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-- A subsheaf of a sheaf of modules, as an object of `X.Modules`. -/
noncomputable abbrev subMod {M : X.Modules} (N : M.Submodule) : X.Modules :=
  N.toSheafOfModules

/-- The inclusion of one subsheaf of a sheaf of modules into a larger one. -/
noncomputable abbrev subInclusion {M : X.Modules} {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂) :
    subMod N₁ ⟶ subMod N₂ :=
  SheafOfModules.Submodule.homOfLE hle

/-- An inclusion of subsheaves does not change the value of a section. -/
theorem val_subInclusion_app {M : X.Modules} {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂)
    (V : X.Opens) (z : Γ(subMod N₁, V)) :
    (((subInclusion hle).app V z).1 : Γ(M, V)) = (z.1 : Γ(M, V)) := rfl

/-- The inclusion of a subsheaf into itself is the identity. -/
theorem subInclusion_refl {M : X.Modules} (N : M.Submodule) :
    subInclusion (le_refl N) = 𝟙 (subMod N) := by
  ext V z
  exact Subtype.ext (val_subInclusion_app (le_refl N) V z)

/-- A morphism of sheaves of modules commutes with restriction of sections. -/
theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    N.presheaf.map (homOfLE h).op (φ.app U x)
      = φ.app V (M.presheaf.map (homOfLE h).op x) :=
  (congr($(φ.mapPresheaf.naturality (homOfLE h).op) x)).symm

/-! ### `Iⁿ` as a sheaf of modules -/

/-- `Iⁿ` as a sheaf of modules on `X`. -/
noncomputable abbrev idealPow (I : X.IdealSheafData) (n : ℕ) : X.Modules :=
  subMod (idealPowerMultiple I n (structureModule X))

/-- The sections of `Iⁿ` over an affine open `V` are `I(V)ⁿ`. -/
theorem obj_idealPow_affineOpen (I : X.IdealSheafData) (n : ℕ) (V : X.affineOpens) :
    (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V.1)
      = (I.ideal V ^ n : Ideal Γ(X, V.1)) := by
  rw [idealPowerMultiple_obj_affineOpen I n (structureModule X) V]
  change (I.ideal V ^ n) • (⊤ : Ideal Γ(X, V.1)) = _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- Over the complement of the support of `I` the subsheaf `Iⁿ` is the whole structure sheaf,
so it has a unit section there. -/
noncomputable def oneSection (I : X.IdealSheafData) (n : ℕ) :
    Γ(idealPow I n, (I.support.compl : X.Opens)) :=
  ⟨(1 : Γ(X, (I.support.compl : X.Opens))), by
    rw [idealPowerMultiple_obj_eq_top_of_disjoint_support I n (structureModule X)
      (W := (I.support.compl : X.Opens)) disjoint_compl_left le_rfl]
    exact Submodule.mem_top⟩

/-! ### A morphism out of `Iⁿ`, read off on sections -/

variable {I : X.IdealSheafData} {n : ℕ} {F : X.Modules}

/-! ### The affine case -/

/-- A basic open of an affine open cut out by a section of `I` misses the support of `I`. -/
theorem basicOpen_le_compl_support (I : X.IdealSheafData) (V : X.affineOpens)
    {f : Γ(X, V.1)} (hf : f ∈ I.ideal V) :
    X.basicOpen f ≤ (I.support.compl : X.Opens) := by
  intro x hx
  have hxV : x ∈ V.1 := X.basicOpen_le f hx
  have hz : x ∉ X.zeroLocus (U := V.1) (I.ideal V : Set Γ(X, V.1)) := by
    rw [Scheme.mem_zeroLocus_iff]
    exact fun h ↦ h f hf hx
  exact fun h ↦ hz ((Scheme.IdealSheafData.mem_supportSet_iff_of_mem hxV).mp h)

end DCAG.AlgebraicGeometry.IdealPowerColimit

end
