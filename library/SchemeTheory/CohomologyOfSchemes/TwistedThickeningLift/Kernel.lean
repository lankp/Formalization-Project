/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/Kernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPullUnital
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackUnitSection
public import SchemeTheory.CohomologyOfSchemes.AmpleThickeningDevissage.GradedUnit
public import SchemeTheory.CohomologyOfSchemes.MoreMorphisms.ThickeningMorphism.QuasiAffineAscent
public import SchemeTheory.ConstructionsOfSchemes.TwistedThickeningLift.LaurentChart

/-!
# Sections of powers that vanish on a closed subscheme

Let `i : Z ⟶ X` be a morphism and `L` an invertible module on `X`.  A section of `L^{⊗ k}` over an
open `W` *dies on `Z`* if its image under the unit `L^{⊗ k} ⟶ i_* i^* L^{⊗ k}` is zero.

## Main definitions

* `DCAG.TwistedThickeningLift.up`: the image of a section under the unit.
* `DCAG.TwistedThickeningLift.Dies`: the sections with image zero.

## Main results

* `DCAG.TwistedThickeningLift.Dies.mul_right`: products with a section that dies on `Z` die on `Z`.
* `DCAG.TwistedThickeningLift.app_eq_zero_of_dies`: a function that dies on `Z` vanishes on `Z`.
* `DCAG.TwistedThickeningLift.corrected_pow_eq`: an identity for elements of a ring that are
  congruent modulo an ideal of square zero.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09MS
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample (IsInvertibleModule)

universe u

namespace DCAG.TwistedThickeningLift

/-! ### A ring identity -/

/-- Let `I` be an ideal of square zero, `x ≡ y` modulo `I`, and `gy ∈ I`.  If `x ^ K` annihilates
`x ^ m (x - y) - (gx - gy)`, then `x ^ N - N x ^ K gx = y ^ N - N y ^ K gy` for `N = K + m + 1`. -/
theorem corrected_pow_eq {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {x y gx gy : R} (K m : ℕ) (hxy : x - y ∈ I)
    (hgy : gy ∈ I) (hkill : x ^ K * (x ^ m * (x - y) - (gx - gy)) = 0) :
    x ^ (K + m + 1) - ((K + m + 1 : ℕ) : R) * (x ^ K * gx)
      = y ^ (K + m + 1) - ((K + m + 1 : ℕ) : R) * (y ^ K * gy) := by
  have h1 : x ^ (K + m + 1) - y ^ (K + m + 1)
      = (((K + m : ℕ) : R) + 1) * x ^ (K + m) * (x - y) :=
    DCAG.Thickenings.pow_sub_pow_of_sub_mem hI hxy (K + m)
  have h2 : y ^ K * gy = x ^ K * gy :=
    (DCAG.Thickenings.pow_mul_left_eq_of_sub_mem hI hxy K hgy).symm
  have h3 : x ^ (K + m) * (x - y) = x ^ K * (gx - gy) := by
    have h := hkill
    rw [mul_sub, sub_eq_zero] at h
    rw [pow_add, mul_assoc]
    exact h
  rw [← sub_eq_zero]
  have expand : (x ^ (K + m + 1) - ((K + m + 1 : ℕ) : R) * (x ^ K * gx))
        - (y ^ (K + m + 1) - ((K + m + 1 : ℕ) : R) * (y ^ K * gy))
      = (x ^ (K + m + 1) - y ^ (K + m + 1))
        - ((K + m + 1 : ℕ) : R) * (x ^ K * gx - y ^ K * gy) := by ring
  rw [expand, h1, h2]
  push_cast
  linear_combination ((K : R) + (m : R) + 1) * h3

/-! ### Sections dying on the closed subscheme -/

variable {X Z : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L] (i : Z ⟶ X)

variable (L) in
/-- The unit `A ⟶ i_* i^* A` for the Laurent algebra `A` of `L`. -/
abbrev unitHom :=
  DCAG.PushforwardGradedAlgebra.gradedUnitUnitalHom i.toLRSHom.toShHom
    (situation L).laurentAlgebra

variable (L) in
/-- The graded algebra `i_* i^* A` for the Laurent algebra `A` of `L`. -/
abbrev pushPull : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf :=
  DCAG.AmpleThickeningDevissage.pushforwardPullbackGradedAlgebra i (situation L).laurentAlgebra

variable (L) in
/-- The module `i_* i^* L^{⊗ k}`, as the piece of degree `k` of `i_* i^* A`. -/
def ppiece (k : ℤ) : X.Modules := (pushPull L i).piece k

variable (L) in
/-- The unit `L^{⊗ k} ⟶ i_* i^* L^{⊗ k}`. -/
def unitApp (k : ℤ) : pow L k ⟶ ppiece L i k := (unitHom L i).app k

/-- The image of a section of `L^{⊗ k}` over `W` in `i_* i^* L^{⊗ k}`: its pullback to `i⁻¹ W`. -/
def up {W : X.Opens} {k : ℤ} (y : Γ(pow L k, W)) : Γ(ppiece L i k, W) :=
  (Scheme.Modules.Hom.app (unitApp L i k) W).hom y

/-- The map `up i` is given by the unit of graded algebras. -/
theorem up_def {W : X.Opens} {k : ℤ} (y : Γ(pow L k, W)) :
    up i y = PresheafOfModules.Hom.app ((unitHom L i).app k).val (op W) y := rfl

/-- The map `up i` commutes with differences. -/
theorem up_sub {W : X.Opens} {k : ℤ} (x y : Γ(pow L k, W)) : up i (x - y) = up i x - up i y :=
  map_sub _ x y

/-- The map `up i` is the pullback of sections along the unit of `i^* ⊣ i_*`. -/
theorem up_eq {W : X.Opens} {k : ℤ} (y : Γ(pow L k, W)) :
    (up i y : Γ(ppiece L i k, W)) =
      DCAG.RingedSpace.pullbackUnit i.toLRSHom.toShHom (pow L k) (op W) y := by
  have h := DCAG.PushforwardGradedAlgebra.pullbackPushforwardGradedAlgebraAdjunction_unit_app_app
    i.toLRSHom.toShHom (situation L).laurentAlgebra k
  exact congrArg (fun φ ↦ PresheafOfModules.Hom.app (SheafOfModules.Hom.val φ) (op W) y) h

variable (L) in
/-- A section of `L^{⊗ k}` over `W` dies on `Z` if its image in `i_* i^* L^{⊗ k}` is zero. -/
def Dies {W : X.Opens} {k : ℤ} (y : Γ(pow L k, W)) : Prop := up i y = 0

variable {i}

/-- The map `up i` commutes with products. -/
private theorem up_mul {W : X.Opens} {a b : ℤ} (x : Γ(pow L a, W)) (y : Γ(pow L b, W)) :
    up i (((situation L).laurentAlgebra.mul a b).app (op W) x y : Γ(pow L (a + b), W)) =
      ((pushPull L i).mul a b).app (op W) (up i x) (up i y) :=
  (up_def i _).trans ((unitHom L i).map_mul a b (op W) x y)

/-- The product of a section that dies on `Z` with any section dies on `Z`. -/
theorem Dies.mul_right {W : X.Opens} {a b : ℤ} {x : Γ(pow L a, W)} (hx : Dies L i x)
    (y : Γ(pow L b, W)) :
    Dies L i (((situation L).laurentAlgebra.mul a b).app (op W) x y : Γ(pow L (a + b), W)) := by
  unfold Dies at hx ⊢
  rw [up_mul, hx]
  exact AddMonoidHom.map_one₂ (((pushPull L i).mul a b).app (op W)) (up i y)

/-- Sections with the same image in `i_* i^* L^{⊗ k}` differ by a section that dies on `Z`. -/
theorem dies_sub_of_up_eq {W : X.Opens} {k : ℤ} {x y : Γ(pow L k, W)} (h : up i x = up i y) :
    Dies L i (x - y) := by
  unfold Dies
  rw [up_sub, h, sub_self]

/-- The map `up i` commutes with restriction. -/
theorem up_pres {W W' : X.Opens} (h : W' ≤ W) {k : ℤ} (y : Γ(pow L k, W)) :
    up i (pres h y) =
      ((Scheme.Modules.presheaf (ppiece L i k)).map (homOfLE h).op).hom (up i y) :=
  PresheafOfModules.naturality_apply ((unitHom L i).app k).val (homOfLE h).op y

/-- To die on `Z` depends only on the image in the Laurent ring. -/
theorem dies_of_incl_eq {W : X.Opens} {k k' : ℤ} (hk : k = k') {y : Γ(pow L k, W)}
    {z : Γ(pow L k', W)} (he : incl k y = incl k' z) (hz : Dies L i z) : Dies L i y := by
  subst hk
  rw [incl_injective k he]
  exact hz

/-! ### Degree zero -/

/-- A function that dies on `Z` vanishes on `Z`. -/
theorem app_eq_zero_of_dies {W : X.Opens} (f : Γ(X, W))
    (hf : Dies L i (show Γ(pow L 0, W) from f)) : (i.app W).hom f = 0 := by
  have h := RingedSpaceModuleAdjunction.pullbackObjUnitToUnit_val_app_unit i.toLRSHom.toShHom W f
  have hup : ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      i.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace))).val.app (op W) f = 0 :=
    (up_eq i (show Γ(pow L 0, W) from f)).symm.trans hf
  revert h hup
  generalize ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      i.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace))).val.app (op W) f = g
  intro h hg
  subst hg
  exact h.symm.trans (map_zero _)

end DCAG.TwistedThickeningLift
