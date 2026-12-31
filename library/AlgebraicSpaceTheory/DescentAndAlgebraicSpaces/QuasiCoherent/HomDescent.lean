/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/HomDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact

/-!
# Morphisms of modules are determined on an étale covering

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.modulePullback_map_injective_of_isEtaleCovering`:
  two morphisms of modules with equal pullbacks along an étale covering are equal.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Two morphisms of modules whose inverse images along an étale morphism agree have equal étale
restrictions. -/
theorem etaleModulePullback_map_eq_of_modulePullback {A C : AlgebraicSpaces B S hS} (g : A ⟶ C)
    (hg : IsEtale B S hS g.hom) {M N : Modules.{u, u} B S hS C.1 C.2} (φ ψ : M ⟶ N)
    (h : (modulePullback B S hS g).map φ = (modulePullback B S hS g).map ψ) :
    (etaleModulePullback.{u, u} B S hS g hg).map φ =
      (etaleModulePullback.{u, u} B S hS g hg).map ψ := by
  have heq : (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app M ≫
        (etaleModulePullback.{u, u} B S hS g hg).map φ =
      (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app M ≫
        (etaleModulePullback.{u, u} B S hS g hg).map ψ := by
    rw [← (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.naturality φ,
      ← (modulePullbackIsoEtaleModulePullback B S hS g hg).hom.naturality ψ, h]
  exact
    (((modulePullbackIsoEtaleModulePullback B S hS g hg).app M).cancel_iso_hom_left _ _).1 heq

/-- On sections over a chart of the source, the étale restriction of a morphism of modules is that
morphism on sections over the chart of the target obtained by postcomposition. -/
theorem etaleModulePullback_map_val_app {A C : AlgebraicSpaces B S hS} (g : A ⟶ C)
    (hg : IsEtale B S hS g.hom) {M N : Modules.{u, u} B S hS C.1 C.2} (φ : M ⟶ N)
    (V : SmallEtale B S hS A.1) :
    ((etaleModulePullback.{u, u} B S hS g hg).map φ).val.app (.op V) =
      φ.val.app (.op ((smallEtalePostcomp B S hS g hg).obj V)) :=
  rfl

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- Along an étale covering, two morphisms of `𝒪_X`-modules with equal inverse images agree on
sections over every chart of the small étale site of `X`. -/
theorem val_app_eq_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom))
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ ψ : M ⟶ N)
    (h : ∀ i, (modulePullback B S hS (f i)).map φ = (modulePullback B S hS (f i)).map ψ)
    (W : SmallEtale B S hS X.1) :
    φ.val.app (.op W) = ψ.val.app (.op W) := by
  have hsec : ∀ (i : I) (V : SmallEtale B S hS (Yi i).1),
      φ.val.app (.op ((smallEtalePostcomp B S hS (f i) (hcov.etale i)).obj V)) =
        ψ.val.app (.op ((smallEtalePostcomp B S hS (f i) (hcov.etale i)).obj V)) := by
    intro i V
    exact congrArg (fun a ↦ a.val.app (.op V))
      (etaleModulePullback_map_eq_of_modulePullback B S hS (f i) (hcov.etale i) φ ψ (h i))
  have hN : Presieve.IsSheaf (SmallEtale.topology B S hS X.1)
      (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (Presheaf.isSheaf_comp_of_isSheaf _ _ _ N.isSheaf)
  obtain ⟨V, q, hcover⟩ := exists_refinement_of_isEtaleCovering B S hS Yi f hcov W
  ext s
  have hloc : ∀ i, N.val.map (q i).op (φ.val.app (.op W) s) =
      N.val.map (q i).op (ψ.val.app (.op W) s) := fun i ↦
    (PresheafOfModules.naturality_apply φ.val (q i).op s).symm.trans
      ((CategoryTheory.congr_fun (hsec i (V i)) (M.val.map (q i).op s)).trans
        (PresheafOfModules.naturality_apply ψ.val (q i).op s))
  apply (hN.isSeparated _ hcover).ext
  rintro Z r ⟨_, b, _, ⟨i⟩, rfl⟩
  exact (N.val.map_comp_apply (q i).op b.op (φ.val.app (.op W) s)).trans
    ((congrArg (fun x ↦ N.val.map b.op x) (hloc i)).trans
      (N.val.map_comp_apply (q i).op b.op (ψ.val.app (.op W) s)).symm)

/-- A morphism of `𝒪_X`-modules is determined by its inverse images along an étale covering. -/
theorem modulePullback_map_injective_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom))
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ ψ : M ⟶ N)
    (h : ∀ i, (modulePullback B S hS (f i)).map φ = (modulePullback B S hS (f i)).map ψ) :
    φ = ψ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    val_app_eq_of_isEtaleCovering B S hS Yi f hcov φ ψ h U.unop)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
