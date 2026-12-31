/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/IdealPowerExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.CohomologyOfSchemes.CoherentExtension.MorphismExtension
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Functoriality

/-!
# Extension of a morphism from an open subscheme after multiplication by an ideal

Let `X` be a Noetherian scheme, `ℱ` a coherent and `𝒢` a quasi-coherent module, `U ⊆ X` an open
subscheme and `ℐ` the ideal of its complement.  A morphism `ℱ|_U ⟶ 𝒢|_U` extends to a morphism `ℐ ^
n ℱ ⟶ 𝒢` for some `n`.

## Main results

* `AlgebraicGeometry.exists_idealPowSmul_hom_restrict`: this statement.
* `AlgebraicGeometry.isIso_restrictFunctor_map_idealPowSmul_ι`: the inclusion of `ℐ ^ n ℱ` into `ℱ`
  is an isomorphism over `U`.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Algebraization (mem_submodule_of_affine)
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerSmul

universe u

namespace AlgebraicGeometry

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### The ideal power of the complement changes nothing over the open -/

/-- Let `ℐ` be the ideal of the complement of `U`.  The inclusion of `ℐ ^ n ℱ` into `ℱ` is an
isomorphism over `U`. -/
theorem isIso_restrictFunctor_map_idealPowSmul_ι (U : X.Opens) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (idealPowSmul (closedIdeal ⟨(U : Set X)ᶜ, isClosed_compl_iff.mpr U.2⟩) n F).ι) :=
  isIso_restrictFunctor_map_submodule_ι _ U
    (idealPowSmul_obj_eq_top _ n F U (closedIdeal_compl_ideal_eq_top U))

/-! ### A morphism whose target has no ideal-power multiples kills the ideal power -/

/-- If `ℐ ^ n` annihilates `𝒢`, then every morphism `ℱ ⟶ 𝒢` is zero on `ℐ ^ n ℱ`. -/
private lemma idealPowSmul_ι_comp_eq_zero (J : X.IdealSheafData) (n : ℕ)
    {F C : X.Modules} [F.IsQuasicoherent] (π : F ⟶ C)
    (hn : ∀ V : X.affineOpens, J.ideal V ^ n • (⊤ : Submodule Γ(X, V.1) Γ(C, V.1)) = ⊥) :
    (idealPowSmul J n F).ι ≫ π = 0 := by
  ext W s
  have hbot : π.val.app W s.val ∈ (⊥ : C.Submodule).toSubmodule.obj W := by
    refine mem_submodule_of_affine (⊥ : C.Submodule) W.unop (π.val.app W s.val) fun V g => ?_
    have hs : F.val.map g.op s.val ∈
        J.ideal V ^ n • (⊤ : Submodule Γ(X, V.1) Γ(F, V.1)) := by
      have h := (idealPowSmul J n F).toSubmodule.map_mem g.op s.property
      rwa [obj_idealPowSmul] at h
    have hmem := mem_smul_top_app π V.1 (J.ideal V ^ n) _ hs
    rw [hn V] at hmem
    rw [← PresheafOfModules.naturality_apply]
    exact (SheafOfModules.Submodule.bot_obj C (op V.1)).ge hmem
  exact (Submodule.mem_bot _).1 ((SheafOfModules.Submodule.bot_obj C W).le hbot)

/-! ### The extension -/

/-- Let `ℱ` be a coherent and `𝒢` a quasi-coherent module on a Noetherian scheme, `U` an open
subscheme and `ℐ` the ideal of its complement.  Every morphism `ℱ|_U ⟶ 𝒢|_U` is, over `U`, the
restriction of a morphism `ℐ ^ n ℱ ⟶ 𝒢` for some `n`. -/
theorem exists_idealPowSmul_hom_restrict [IsNoetherian X] (F G : X.Modules)
    [F.IsCoherent] [F.IsQuasicoherent] [G.IsQuasicoherent] (U : X.Opens)
    (φ : F.restrict U.ι ⟶ G.restrict U.ι) :
    ∃ (n : ℕ) (ψ : (idealPowSmul (closedIdeal ⟨(U : Set X)ᶜ,
        isClosed_compl_iff.mpr U.2⟩) n F).toSheafOfModules ⟶ G),
      (Scheme.Modules.restrictFunctor U.ι).map
          (idealPowSmul (closedIdeal ⟨(U : Set X)ᶜ,
            isClosed_compl_iff.mpr U.2⟩) n F).ι ≫ φ =
        (Scheme.Modules.restrictFunctor U.ι).map ψ := by
  obtain ⟨F', hF', i, hi, ψ', e, he, hψ'⟩ :=
    exists_coherent_submodule_extension_of_isNoetherian F G U φ
  set J : X.IdealSheafData := closedIdeal ⟨(U : Set X)ᶜ, isClosed_compl_iff.mpr U.2⟩ with hJ
  have : (cokernel i).IsCoherent := DCAG.SheafOfModules.isCoherent_cokernel i
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map i) := by
    rw [he]
    infer_instance
  have hsupp : SheafOfModules.supp (cokernel i) ⊆ (J.support : Set X) := fun x hx => by
    rw [hJ, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact fun hxU =>
      DCAG.AlgebraicGeometry.CoherentDevissage.notMem_supp_cokernel_of_isIso_restrict i U x hxU hx
  obtain ⟨n, hn⟩ := (exists_idealPowerMultiple_eq_bot_iff_supp_subset (cokernel i) J).2 hsupp
  have hzero := idealPowSmul_ι_comp_eq_zero J n (cokernel.π i)
    ((idealPowerMultiple_eq_bot_iff J n (cokernel i)).1 hn)
  let γ : (idealPowSmul J n F).toSheafOfModules ⟶ F' := Abelian.monoLift i _ hzero
  have hγ : γ ≫ i = (idealPowSmul J n F).ι := Abelian.monoLift_comp i _ hzero
  refine ⟨n, γ ≫ ψ', ?_⟩
  rw [← hγ]
  refine (congrArg (· ≫ φ)
    (Functor.map_comp (Scheme.Modules.restrictFunctor U.ι) γ i)).trans ?_
  rw [he, Category.assoc, hψ']
  exact (Functor.map_comp (Scheme.Modules.restrictFunctor U.ι) γ ψ').symm

end AlgebraicGeometry

end
