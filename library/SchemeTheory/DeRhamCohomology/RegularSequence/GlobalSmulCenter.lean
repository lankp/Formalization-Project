/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtVanishing.lean
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtVanishingImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Center.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.QuasiRegular

/-!
# Multiplication by a global function on modules

Let `X` be a scheme. Multiplication by a function `r ∈ Γ(X, 𝒪_X)` is an element of the centre of the
category of modules on `X`. A section of the ideal sheaf of a morphism `i : Z ⟶ X` acts as zero on
the direct image of a module on `Z`.

## Main definitions

* `DCAG.RegularSequence.globalSmulCenter`: multiplication by a global function `r ∈ Γ(X, 𝒪_X)` on
  every `𝒪_X`-module, as an element of the centre of the category of `𝒪_X`-modules: on sections over
  `U` it is multiplication by the restriction of `r` to `U`.

## Main results

* `DCAG.RegularSequence.globalSmulCenter_app_app`: on sections, the centre element
  `globalSmulCenter X r` is multiplication by the restriction of `r`.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.definingIdealOfHom_le_annihilator_pushforward`: the
  defining ideal sheaf of a morphism annihilates the sections of a direct image.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.globalSmulCenter_restrict_pushforward_eq_zero`: a
  section of the defining ideal sheaf of a morphism acts as zero on the restriction of a direct
  image to the corresponding open subscheme.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isZero_restrict_pushforward_of_preimage_eq_bot`: a
  direct image restricts to zero on an open whose preimage is empty.

## References

* [Stacks Project, Tag 0G5I](https://stacks.math.columbia.edu/tag/0G5I)
-/

@[expose] public noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.RegularSequence

variable (X : Scheme.{u})

/-- Multiplication by a global function `r ∈ Γ(X, 𝒪_X)` on every `𝒪_X`-module, as an element of the
centre of the category of `𝒪_X`-modules: on sections over `U` it is multiplication by the
restriction of `r` to `U`. -/
def globalSmulCenter (r : Γ(X, ⊤)) : CatCenter X.Modules := .of
  { app M := (⟨{
    app := fun U ↦ by
      letI : CommRing (X.ringCatSheaf.obj.obj U) :=
        inferInstanceAs (CommRing (X.presheaf.obj U))
      exact ModuleCat.ofHom
        (X.ringCatSheaf.obj.map U.unop.leTop.op r •
          LinearMap.id (R := X.ringCatSheaf.obj.obj U) (M := M.val.obj U))
    naturality := fun {U V} f ↦ by
      ext x
      change X.ringCatSheaf.obj.map V.unop.leTop.op r • (M.val.map f).hom x =
        (M.val.map f).hom (X.ringCatSheaf.obj.map U.unop.leTop.op r • x)
      rw [M.val.map_smul]
      congr 1
      exact congrArg (fun g ↦ RingCat.Hom.hom g r)
        (X.ringCatSheaf.obj.map_comp U.unop.leTop.op f) }⟩ : M ⟶ M)
    naturality {M N} φ := by
      ext U x
      exact ((φ.val.app (.op U)).hom.map_smul _ x).symm }

/-- On sections, the centre element `globalSmulCenter X r` is multiplication by the restriction of
`r`. -/
theorem globalSmulCenter_app_app (r : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    ((globalSmulCenter X r).app M).app U m = X.presheaf.map U.leTop.op r • m := rfl

end DCAG.RegularSequence

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-- The defining ideal sheaf of a morphism annihilates the sections of a direct image. -/
theorem definingIdealOfHom_le_annihilator_pushforward {Z X : Scheme.{u}} (i : Z ⟶ X)
    (F : Z.Modules) (U : X.Opens) (s : X.presheaf.obj (op U))
    (hs : s ∈ (definingIdealOfHom i).obj (op U)) :
    s ∈ Module.annihilator Γ(X, U) Γ((Scheme.Modules.pushforward i).obj F, U) := by
  refine Module.mem_annihilator.mpr fun m ↦ ?_
  have hs' := (mem_definingIdealOfHom i U s).mp hs
  change i.app U s = 0 at hs'
  change Γ(F, i ⁻¹ᵁ U) at m
  change (i.app U s) • m = 0
  rw [hs', zero_smul]

/-- A section of the defining ideal sheaf of a morphism acts as zero on the restriction of a direct
image to the corresponding open subscheme. -/
theorem globalSmulCenter_restrict_pushforward_eq_zero {Z X : Scheme.{u}} (i : Z ⟶ X)
    (F : Z.Modules) (U : X.Opens) (s : Γ(X, U))
    (hs : s ∈ (definingIdealOfHom i).obj (op U)) :
    (DCAG.RegularSequence.globalSmulCenter U.toScheme (U.topIso.inv s)).app
      (((Scheme.Modules.pushforward i).obj F).restrict U.ι) = 0 := by
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  rw [DCAG.RegularSequence.globalSmulCenter_app_app]
  have he : U.topIso.inv ≫ U.toScheme.presheaf.map V.leTop.op =
      X.presheaf.map (homOfLE (U.ι_image_le V)).op := by
    have hcomp : ∀ {A B C : (Opens (X : TopCat.{u}))ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C),
        X.presheaf.map a ≫ X.presheaf.map b = X.presheaf.map c := by
      intro A B C a b c
      rw [← X.presheaf.map_comp]
      congr 1
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map]
    exact hcomp _ _ _
  have hh := congrArg (fun g : Γ(X, U) ⟶ Γ(U.toScheme, V) ↦ g s) he
  change U.toScheme.presheaf.map V.leTop.op (U.topIso.inv s) = _ at hh
  rw [hh]
  change Γ((Scheme.Modules.pushforward i).obj F, U.ι ''ᵁ V) at m
  change (U.ι.appIso V).inv (X.presheaf.map (homOfLE (U.ι_image_le V)).op s) • m = 0
  rw [Scheme.Opens.ι_appIso]
  exact Module.mem_annihilator.mp
    (definingIdealOfHom_le_annihilator_pushforward i F (U.ι ''ᵁ V) _
      ((definingIdealOfHom i).toSubmodule.map (homOfLE (U.ι_image_le V)).op hs)) m

/-- A direct image restricts to zero on an open whose preimage is empty. -/
theorem isZero_restrict_pushforward_of_preimage_eq_bot {Z X : Scheme.{u}} (i : Z ⟶ X)
    (F : Z.Modules) (U : X.Opens) (hU : i ⁻¹ᵁ U = ⊥) :
    IsZero (((Scheme.Modules.pushforward i).obj F).restrict U.ι) := by
  have hs : (1 : Γ(X, U)) ∈ (definingIdealOfHom i).obj (op U) := by
    apply (mem_definingIdealOfHom i U (1 : Γ(X, U))).mpr
    change i.app U 1 = 0
    have _ : Subsingleton Γ(Z, i ⁻¹ᵁ U) := by rw [hU]; infer_instance
    exact Subsingleton.elim _ _
  have h := globalSmulCenter_restrict_pushforward_eq_zero i F U 1 hs
  apply (IsZero.iff_id_eq_zero _).mpr
  convert h using 1
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  simp [DCAG.RegularSequence.globalSmulCenter_app_app]

end DCAG.AlgebraicGeometry.RegularIdealSheaf
