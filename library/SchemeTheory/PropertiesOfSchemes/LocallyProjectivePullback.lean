/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/LocallyProjectivePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import SchemeTheory.Descent.Modules.FpqcLocallyProjective
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.LocallyProjectiveCover
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Pullback preserves local projectivity

## Main results

* `AlgebraicGeometry.projective_sections_pullback_of_le`: over an affine open that maps to an affine
  open `U`, the sections of `f^* F` are projective if those of `F` over `U` are.
* `AlgebraicGeometry.pullback_isLocallyProjective`: the pullback of a locally projective
  quasi-coherent module is locally projective.

## References

* [Stacks Project, Tag 060M](https://stacks.math.columbia.edu/tag/060M)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `f : Y ⟶ X` and `V` an affine open of `Y` that maps to an affine open `U` of `X`. If the
sections of a quasi-coherent module `F` over `U` are projective, then so are those of `f^* F` over
`V`. -/
lemma projective_sections_pullback_of_le {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hproj : Module.Projective Γ(X, U) Γ(F, U)) :
    Module.Projective Γ(Y, V) Γ((Scheme.Modules.pullback f).obj F, V) := by
  let : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U V hVU).hom.toAlgebra
  have : Module.Projective Γ(X, U) Γ(F, U) := hproj
  have hbc : Module.Projective Γ(Y, V) (Γ(Y, V) ⊗[Γ(X, U)] Γ(F, U)) := by
    have : Module.Projective Γ(Y, V) Γ(Y, V) := inferInstance
    exact Module.Projective.tensorProduct
  have : Module.Projective Γ(Y, V) ((ModuleCat.extendScalars (f.appLE U V hVU).hom).obj
      (ModuleCat.of Γ(X, U) Γ(F, U))) := hbc
  exact Module.Projective.of_equiv'
    (affinePullbackSectionsBaseChangeIso f F hU hV hVU).toLinearEquiv

/-- The pullback of a locally projective quasi-coherent module is locally projective. -/
@[stacks 060M]
theorem pullback_isLocallyProjective {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules)
    [G.IsQuasicoherent] (hG : Scheme.Modules.IsLocallyProjective G) :
    Scheme.Modules.IsLocallyProjective ((Scheme.Modules.pullback f).obj G) := by
  have hFqc : ((Scheme.Modules.pullback f).obj G).IsQuasicoherent :=
    @SheafOfModules.modulePullback_isQuasicoherent X.toRingedSpace Y.toRingedSpace
      f.toLRSHom.toShHom G (show G.IsQuasicoherent from inferInstance)
  refine isLocallyProjective_of_pullback_fpqc _ hFqc
    (I := {p : X.Opens × Y.Opens // IsAffineOpen p.1 ∧ IsAffineOpen p.2 ∧ p.1 ≤ f ⁻¹ᵁ p.2})
    (fun i ↦ Spec Γ(X, i.1.1)) (fun i ↦ i.2.1.fromSpec) ?_ ?_
  · refine Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ ?_
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ i.2.1.isOpenImmersion_fromSpec⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (a := f x) (TopologicalSpace.Opens.mem_top _) (TopologicalSpace.Opens.isOpen ⊤)
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (a := x) hxW (TopologicalSpace.Opens.isOpen (f ⁻¹ᵁ W))
    obtain ⟨y, hy⟩ : x ∈ Set.range hV.fromSpec.base := hV.range_fromSpec ▸ hxV
    exact ⟨⟨(V, W), hV, hW, hVW⟩, y, hy⟩
  · rintro ⟨⟨V, W⟩, hV, hW, hVW⟩ U' hU'
    refine projective_sections_pullback_of_le hV.fromSpec _ hV hU' ?_
      (projective_sections_pullback_of_le f G hW hV hVW (hG W hW))
    rw [hV.fromSpec_preimage_self]
    exact le_top

end AlgebraicGeometry
