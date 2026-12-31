/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAdmissible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTensorEquivalence
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorGradedHom

/-!
# The tensor product of a module with an admissible short exact sequence of bimodules

If `K ⟶ L ⟶ M` is an admissible short exact sequence of differential graded `(A, B)`-bimodules, then
`X ⊗_A K ⟶ X ⊗_A L ⟶ X ⊗_A M` is an admissible short exact sequence of differential graded
`B`-modules for every differential graded `A`-module `X`.

## Main results

* `DifferentialGraded.Bimodule.isAdmissibleShortExact_tensorHomOfBimoduleHom`: `X ⊗_A -`
  preserves admissible short exact sequences of bimodules.

## References

* [Stacks Project, Tag 09JT](https://stacks.math.columbia.edu/tag/09JT)
* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

variable {K L M : Bimodule A B}

/-- Let `r` be a graded retraction of `f` and `s` a graded section of `g`. Then every element of
`X ⊗_A L` is `(1 ⊗ f) (1 ⊗ r) (z - (1 ⊗ s) (1 ⊗ g) z) + (1 ⊗ s) (1 ⊗ g) z`. -/
private theorem tensor_decomposition {f : K ⟶ L} {g : L ⟶ M} (hfg : IsAdmissibleShortExact A B f g)
    {r : GradedHom A B L K} (hr : ∀ x, r.rightHom.toFun (f.rightHom.toFun x) = x)
    {s : GradedHom A B M L} (hs : ∀ x, g.rightHom.toFun (s.rightHom.toFun x) = x)
    (X : DifferentialGradedModule.{u, u, u} A) (z : (tensorObj L X).M) :
    letI z' := (tensorGradedHomOfBimodule M L X s).toFun ((tensorHomOfBimoduleHom g X).toFun z)
    (tensorHomOfBimoduleHom f X).toFun ((tensorGradedHomOfBimodule L K X r).toFun (z - z')) + z' =
      z := by
  have hy (y : L.rightModule.M) : f.rightHom.toFun (r.rightHom.toFun
      (y - s.rightHom.toFun (g.rightHom.toFun y))) + s.rightHom.toFun (g.rightHom.toFun y) = y := by
    obtain ⟨w, hw⟩ : y - s.rightHom.toFun (g.rightHom.toFun y) ∈
        LinearMap.range f.rightHom.toFun := by
      rw [hfg.exact, LinearMap.mem_ker, map_sub, hs, sub_self]
    rw [← hw, hr, hw, sub_add_cancel]
  let t := (tensorGradedHomOfBimodule M L X s).toFun ∘ₗ (tensorHomOfBimoduleHom g X).toFun
  refine LinearMap.congr_fun (tensorObj_linearMap_ext L X ((tensorHomOfBimoduleHom f X).toFun ∘ₗ
    (tensorGradedHomOfBimodule L K X r).toFun ∘ₗ (LinearMap.id - t) + t) LinearMap.id fun x y ↦ ?_)
      z
  have ht : t ((tensorPure L X).toLinearMap x y) =
      (tensorPure L X).toLinearMap x (s.rightHom.toFun (g.rightHom.toFun y)) :=
    (congrArg _ (tensorHomOfBimoduleHom_pure g X x y)).trans (tensorGradedHomOfBimodule_pure M L X s
      x _)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, ht]
  rw [← map_sub, tensorGradedHomOfBimodule_pure, tensorHomOfBimoduleHom_pure, ← map_add, hy]

private theorem tensorHomOfBimoduleHom_comp_eq_zero {f : K ⟶ L} {g : L ⟶ M}
    (hfg : IsAdmissibleShortExact A B f g) (X : DifferentialGradedModule.{u, u, u} A)
    (z : (tensorObj K X).M) :
    (tensorHomOfBimoduleHom g X).toFun ((tensorHomOfBimoduleHom f X).toFun z) = 0 := by
  refine LinearMap.congr_fun (tensorObj_linearMap_ext K X ((tensorHomOfBimoduleHom g X).toFun ∘ₗ
    (tensorHomOfBimoduleHom f X).toFun) 0 fun x y ↦ ?_) z
  have h : g.rightHom.toFun (f.rightHom.toFun y) = 0 :=
    LinearMap.mem_ker.1 (hfg.exact ▸ ⟨y, rfl⟩)
  rw [LinearMap.comp_apply, tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure, h]
  exact map_zero _

/-- For an admissible short exact sequence `K ⟶ L ⟶ M` of differential graded `(A, B)`-bimodules,
the sequence `X ⊗_A K ⟶ X ⊗_A L ⟶ X ⊗_A M` is an admissible short exact sequence of differential
graded `B`-modules. -/
theorem isAdmissibleShortExact_tensorHomOfBimoduleHom {f : K ⟶ L} {g : L ⟶ M}
    (hfg : IsAdmissibleShortExact A B f g) (X : DifferentialGradedModule.{u, u, u} A) :
    DifferentialGradedModule.IsAdmissibleShortExact
      (tensorHomOfBimoduleHom f X) (tensorHomOfBimoduleHom g X) := by
  obtain ⟨r, hr⟩ := hfg.splitMono
  obtain ⟨s, hs⟩ := hfg.splitEpi
  have hr' (z : (tensorObj K X).M) :
      (tensorGradedHomOfBimodule L K X r).toFun ((tensorHomOfBimoduleHom f X).toFun z) = z :=
    LinearMap.congr_fun (tensorObj_linearMap_ext K X ((tensorGradedHomOfBimodule L K X r).toFun ∘ₗ
      (tensorHomOfBimoduleHom f X).toFun) LinearMap.id fun x y ↦ by
        rw [LinearMap.comp_apply, tensorHomOfBimoduleHom_pure, tensorGradedHomOfBimodule_pure, hr]
        rfl) z
  have hs' (z : (tensorObj M X).M) :
      (tensorHomOfBimoduleHom g X).toFun ((tensorGradedHomOfBimodule M L X s).toFun z) = z :=
    LinearMap.congr_fun (tensorObj_linearMap_ext M X ((tensorHomOfBimoduleHom g X).toFun ∘ₗ
      (tensorGradedHomOfBimodule M L X s).toFun) LinearMap.id fun x y ↦ by
        rw [LinearMap.comp_apply, tensorGradedHomOfBimodule_pure, tensorHomOfBimoduleHom_pure, hs]
        rfl) z
  refine
    { injective := (Function.LeftInverse.injective hr' :)
      surjective := (Function.RightInverse.surjective hs' :)
      exact := le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun z _ ↦
        tensorHomOfBimoduleHom_comp_eq_zero hfg X z))
        fun z hz ↦ ?_
      admissibleMono := ⟨tensorGradedHomOfBimodule L K X r, hr'⟩
      admissibleEpi := ⟨tensorGradedHomOfBimodule M L X s, hs'⟩ }
  have h := tensor_decomposition hfg hr hs X z
  rw [LinearMap.mem_ker.1 hz, map_zero, add_zero] at h
  exact ⟨_, h⟩

end DifferentialGraded.Bimodule
