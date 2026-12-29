/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPowerTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.IdealPowerGradedFamily
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Powers of an ideal sheaf along an exact linear functor

Let `I ⊆ 𝒪_X` be a sheaf of ideals generated, on the affine étale charts of an algebraic space
`X`, by finitely many global functions `x₁, …, x_r`, and let `Φ` be an exact additive endofunctor
of the `𝒪_X`-modules which commutes with multiplication by global functions — the twist
`− ⊗ ℒ` by an invertible module is the example.  Then `Φ (Iⁿ M) ≅ Iⁿ (Φ M)` over `Φ M`, and
consequently `Φ (IⁿM/Iⁿ⁺¹M) ≅ Iⁿ(Φ M)/Iⁿ⁺¹(Φ M)`.

Both sides are images: `Iⁿ⁺¹ M` is the image of the multiplications `xᵢ : Iⁿ M ⟶ M`
(`AlgebraicGeometry.Space.eq_zero_of_comp_idealSmulHom_eq_zero`), and an exact functor carries
images to images (`DCAG.Abelian.subobjectIsoOfJointlyEpi`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules (globalSmul)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

section

variable (I : IdealSheaves B S hS X.1 X.2) {r : ℕ}
  (x : Fin r → RingCat.sectionsSubring (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj)
  (hx : ∀ i (W : SmallEtale B S hS X.1), (x i).1 (op W) ∈ I.obj (op W))
  (hgen : ∀ A : SmallEtale B S hS X.1,
    IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj A) →
    ∀ b ∈ I.obj (op A), ∃ c : Fin r → (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
      (op A), b = ∑ i, c i * (x i).1 (op A))
  (Φ : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS X.1 X.2) [Φ.Additive]
  [Φ.PreservesEpimorphisms] [Φ.PreservesMonomorphisms]
  (hΦ : ∀ (a : RingCat.sectionsSubring (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj)
    (M : Modules.{u, u} B S hS X.1 X.2), Φ.map (globalSmul _ a M) = globalSmul _ a (Φ.obj M))
  (M : Modules.{u, u} B S hS X.1 X.2)

/-- The inclusion of `I⁰ M = M` has a section. -/
def idealPowZeroSection : M ⟶ (idealPowSubmodule I 0 M).toSheafOfModules :=
  (idealPowSubmodule I 0 M).factorThru (𝟙 M) fun W y => by
    rw [idealPowSubmodule_zero]
    exact DCAG.SheafOfModules.mem_top_obj y

/-- The section `idealPowZeroSection` composed with the inclusion `I⁰ M ⟶ M` is the identity of
`M`. -/
@[reassoc (attr := simp)]
theorem idealPowZeroSection_ι : idealPowZeroSection I M ≫ (idealPowSubmodule I 0 M).ι = 𝟙 M :=
  (idealPowSubmodule I 0 M).factorThru_ι _ _

/-- The inclusion `I⁰ M ⟶ M` composed with `idealPowZeroSection` is the identity of `I⁰ M`. -/
theorem ι_idealPowZeroSection :
    (idealPowSubmodule I 0 M).ι ≫ idealPowZeroSection I M = 𝟙 _ := by
  rw [← cancel_mono (idealPowSubmodule I 0 M).ι, Category.assoc, idealPowZeroSection_ι,
    Category.comp_id, Category.id_comp]

end

end AlgebraicGeometry.Space

end
