/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Preliminaries.Categories.Adjunction.BarResolution
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.BaseChange

/-!
# The bar resolution of a module along a ring homomorphism

Let `f : S₀ →+* S` be a homomorphism of commutative rings and `M` an `S`-module.  The bar
resolution of `M` relative to `f` ([Wei94, §8.6.12]) is the bar resolution of the adjunction
between extension and restriction of scalars along `f`: with `B₀ = M` and
`Bₙ₊₁ = S ⊗[S₀] Bₙ`, it has `Bₙ₊₁` in degree `n`, the differential
$$b'(s \otimes x) = s \cdot x - s \otimes b'(x)$$
and the augmentation `s ⊗ m ↦ s • m` to `M`.  The map `x ↦ 1 ⊗ x` is an `S₀`-linear contracting
homotopy of the augmented complex, so that the augmentation is a quasi-isomorphism.

For `S₀ = k` and `M = S` this is the complex with terms `S ⊗[k] ⋯ ⊗[k] S`; for
`f : A → A ⊗[k] A` and `M = A` it is the two-sided bar resolution of `A`.

## Main definitions

* `ModuleCat.barResolution`: the bar resolution of `M` relative to `f`.
* `ModuleCat.barResolutionAugmentation`: its augmentation to `M`, a quasi-isomorphism.
* `ModuleCat.barProjectiveResolution`: the bar resolution as a projective resolution of `M`, when
  `S` and `M` are projective over `S₀`.

## Main results

* `ModuleCat.extendRestrictScalarsAdj_barD_succ_mk`: the formula for the differential.
* `ModuleCat.extendRestrictScalarsAdj_barUnit_apply`: the contracting homotopy is `x ↦ 1 ⊗ x`.
* `ModuleCat.projective_barResolution_X`: the terms are projective when `S` and `M` are
  projective over `S₀`.
* `ModuleCat.quasiIso_extendScalars_map_barResolutionAugmentation`: the bar resolution stays a
  resolution after extension of scalars along a pushout of `S₀ → S`.

## References

* [Wei94] C. A. Weibel, *An introduction to homological algebra*, §8.6.12.

## Tags

bar resolution, change of rings
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings TensorProduct

universe u

noncomputable section

namespace ModuleCat

variable {S₀ S : Type u} [CommRing S₀] [CommRing S] (f : S₀ →+* S)

/-- The bar resolution of an `S`-module `M` relative to `f : S₀ →+* S`: the chain complex of
`S`-modules with the `(n + 1)`-fold tensor product `S ⊗[S₀] ⋯ ⊗[S₀] S ⊗[S₀] M` in degree `n`. -/
def barResolution (M : ModuleCat.{u} S) : ChainComplex (ModuleCat.{u} S) ℕ :=
  (extendRestrictScalarsAdj.{u, u, u} f).barComplex M

/-- The augmentation of the bar resolution of `M` to `M`, induced by `s ⊗ m ↦ s • m`. -/
def barResolutionAugmentation (M : ModuleCat.{u} S) :
    barResolution f M ⟶ (ChainComplex.single₀ (ModuleCat.{u} S)).obj M :=
  (extendRestrictScalarsAdj.{u, u, u} f).barAugmentation M

instance (M : ModuleCat.{u} S) : QuasiIso (barResolutionAugmentation f M) :=
  (extendRestrictScalarsAdj.{u, u, u} f).quasiIso_barAugmentation M

/-- The terms `B₀ = M`, `Bₙ₊₁ = S ⊗[S₀] Bₙ` of the augmented bar resolution of `M`.  This is an
abbreviation, so that the module structure of `Bₙ` is found by unification. -/
abbrev barResolutionObj (M : ModuleCat.{u} S) (n : ℕ) : ModuleCat.{u} S :=
  Adjunction.barObj (extendScalars.{u, u, u} f) (restrictScalars.{u, u, u} f) M n

/-- The term of degree `n` of the bar resolution of `M` relative to `f` is the term $B_{n+1}$ of the
augmented bar resolution, where $B_0=M$ and $B_{n+1}=S\otimes_{S_0}B_n$. -/
lemma barResolution_X (M : ModuleCat.{u} S) (n : ℕ) :
    (barResolution f M).X n = barResolutionObj f M (n + 1) :=
  rfl

/-- The differential of the bar resolution of `M` from degree `n + 1` to degree `n` is the
differential $B_{n+2}\to B_{n+1}$ of the bar construction of the adjunction between extension and
restriction of scalars along `f`. -/
lemma barResolution_d (M : ModuleCat.{u} S) (n : ℕ) :
    (barResolution f M).d (n + 1) n = (extendRestrictScalarsAdj.{u, u, u} f).barD M (n + 1) :=
  (extendRestrictScalarsAdj.{u, u, u} f).barComplex_d M n

/-- In degree `0` the augmentation of the bar resolution of `M` is the differential
$B_1=S\otimes_{S_0}M\to B_0=M$ of the augmented bar resolution. -/
lemma barResolutionAugmentation_f_zero (M : ModuleCat.{u} S) :
    (barResolutionAugmentation f M).f 0 = (extendRestrictScalarsAdj.{u, u, u} f).barD M 0 :=
  (extendRestrictScalarsAdj.{u, u, u} f).barAugmentation_f_zero M

section Formulas

/-- The augmentation of the bar resolution is `s ⊗ m ↦ s • m`. -/
lemma extendRestrictScalarsAdj_barD_zero_mk (M : ModuleCat.{u} S) (s : S)
    (m : (restrictScalars.{u, u, u} f).obj M) :
    (extendRestrictScalarsAdj.{u, u, u} f).barD M 0 (ExtendScalars.mk f s m) =
      s • (show M from m) :=
  ExtendScalars.counit_app_mk f M s m

/-- The differential of the bar resolution is $b'(s \otimes x) = s \cdot x - s \otimes b'(x)$. -/
lemma extendRestrictScalarsAdj_barD_succ_mk (M : ModuleCat.{u} S) (n : ℕ) (s : S)
    (x : (restrictScalars.{u, u, u} f).obj (barResolutionObj f M (n + 1))) :
    (extendRestrictScalarsAdj.{u, u, u} f).barD M (n + 1) (ExtendScalars.mk f s x) =
      s • (show barResolutionObj f M (n + 1) from x) -
        (show barResolutionObj f M (n + 1) from ExtendScalars.mk f s
          (show (restrictScalars.{u, u, u} f).obj (barResolutionObj f M n) from
            (extendRestrictScalarsAdj.{u, u, u} f).barD M n x)) := by
  rw [Adjunction.barD_succ]
  exact congrArg₂ (· - ·) (ExtendScalars.counit_app_mk f _ s x) rfl

/-- The contracting homotopy of the augmented bar resolution is `x ↦ 1 ⊗ x`. -/
lemma extendRestrictScalarsAdj_barUnit_apply (M : ModuleCat.{u} S) (n : ℕ)
    (x : (restrictScalars.{u, u, u} f).obj (barResolutionObj f M n)) :
    (extendRestrictScalarsAdj.{u, u, u} f).barUnit M n x = ExtendScalars.mk f 1 x :=
  rfl

end Formulas

section Projective

/-- If `S` and `M` are projective as `S₀`-modules, then the terms of the bar resolution of `M`
relative to `f : S₀ →+* S` are projective `S`-modules. -/
lemma projective_barResolution_X
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] (M : ModuleCat.{u} S)
    [Projective ((restrictScalars.{u, u, u} f).obj M)] (n : ℕ) :
    Projective ((barResolution f M).X n) :=
  have := preservesProjectiveObjects_extendScalars_comp_restrictScalars f
  barResolution_X f M n ▸ Adjunction.projective_barObj_succ _ _ M n

/-- If `S` and `M` are projective as `S₀`-modules, the bar resolution of `M` relative to
`f : S₀ →+* S` is a projective resolution of the `S`-module `M`. -/
def barProjectiveResolution
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] (M : ModuleCat.{u} S)
    [Projective ((restrictScalars.{u, u, u} f).obj M)] : ProjectiveResolution M where
  complex := barResolution f M
  projective := projective_barResolution_X f M
  π := barResolutionAugmentation f M

/-- The complex of `barProjectiveResolution` is the bar resolution. -/
@[simp]
lemma barProjectiveResolution_complex
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] (M : ModuleCat.{u} S)
    [Projective ((restrictScalars.{u, u, u} f).obj M)] :
    (barProjectiveResolution f M).complex = barResolution f M :=
  rfl

/-- The augmentation of `barProjectiveResolution` is that of the bar resolution. -/
@[simp]
lemma barProjectiveResolution_π
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] (M : ModuleCat.{u} S)
    [Projective ((restrictScalars.{u, u, u} f).obj M)] :
    (barProjectiveResolution f M).π = barResolutionAugmentation f M :=
  rfl

end Projective

section Free

/-- Extension of scalars of a free module is free.  AxiomMath has this as `free_extendScalars`
(`StacksFrontier.Homology.HomComplex.Evaluation.TensorHomRestrictKFlat`), which the modules on
Mathlib alone cannot import. -/
lemma free_extendScalars (X : ModuleCat.{u} S₀) [Module.Free S₀ X] :
    Module.Free S ((extendScalars.{u, u, u} f).obj X) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Free S (S ⊗[S₀] X))

/-- If `S` is free over `S₀`, a free `S`-module is free over `S₀`. -/
lemma free_restrictScalars
    [h : Module.Free S₀ ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))]
    (Y : ModuleCat.{u} S) [Module.Free S Y] :
    Module.Free S₀ ((restrictScalars.{u, u, u} f).obj Y) := by
  let := f.toAlgebra
  let : Module S₀ Y := inferInstanceAs (Module S₀ ((restrictScalars.{u, u, u} f).obj Y))
  have : IsScalarTower S₀ S Y := ⟨fun r s y ↦ mul_smul (f r) s y⟩
  have : Module.Free S₀ S := h
  exact Module.Free.trans (R := S₀) (S := S) (M := Y)

/-- If `S` and `M` are free as `S₀`-modules, the terms of the bar resolution of `M` relative to
`f : S₀ →+* S` are free `S`-modules. -/
theorem free_barResolution_X [Module.Free S₀ ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))]
    (M : ModuleCat.{u} S) [Module.Free S₀ ((restrictScalars.{u, u, u} f).obj M)] (n : ℕ) :
    Module.Free S ((barResolution f M).X n) := by
  induction n with
  | zero => exact free_extendScalars f ((restrictScalars.{u, u, u} f).obj M)
  | succ n ih =>
    have := free_restrictScalars f ((barResolution f M).X n)
    exact free_extendScalars f ((restrictScalars.{u, u, u} f).obj ((barResolution f M).X n))

end Free

section BaseChange

variable {B T : Type u} [CommRing B] [CommRing T] (g : S₀ →+* B) (h : S →+* T) (i : B →+* T)

include g i in
/-- For a pushout square of rings with sides `f : S₀ →+* S`, `g : S₀ →+* B`, `h : S →+* T`,
`i : B →+* T`, the bar resolution of an `S`-module `M` relative to `f` stays a resolution after
extension of scalars along `h`: its contracting homotopy is `S₀`-linear. -/
theorem quasiIso_extendScalars_map_barResolutionAugmentation
    (hsq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom h)
      (CommRingCat.ofHom i)) (M : ModuleCat.{u} S) :
    QuasiIso (((extendScalars.{u, u, u} h).mapHomologicalComplex _).map
      (barResolutionAugmentation f M)) :=
  (extendRestrictScalarsAdj.{u, u, u} f).quasiIso_map_barAugmentation
    (extendScalars.{u, u, u} h) (restrictScalars.{u, u, u} i) (extendScalars.{u, u, u} g)
    (extendScalarsBaseChangeIso f g h i hsq).symm M

end BaseChange

end ModuleCat
