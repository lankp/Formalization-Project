/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherentSheaves/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf associated to a module on an affine scheme

For an `R`-module `M`, the sheaf `M̃` on `Spec R` is the sheafification of `U ↦ 𝒪(U) ⊗_R M`,
naturally in `M`: both are left adjoints of the global sections as an `R`-module.

## Main definitions

* `AlgebraicGeometry.tildeAssociatedSheafNatIso`: the natural isomorphism, with its value `1 ⊗ m` on
  the global section of `m`.

## References

* [Stacks Project, Tag 01I7](https://stacks.math.columbia.edu/tag/01I7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.AssociatedSheaf

universe u

namespace AlgebraicGeometry

/-- The natural isomorphism of `M̃` with the sheafification of `U ↦ 𝒪(U) ⊗_R M`, with the equation
that it sends the global section of `m` to `1 ⊗ m`. -/
@[stacks 01I7 "canonical functorial comparison", ega "I 1.8.6" "u = id on Spec R"]
noncomputable def tildeAssociatedSheafNatIso (R : CommRingCat.{u}) :
    { e : tilde.functor R ≅
        associatedSheafFunctor (Spec R).toRingedSpace
          (Scheme.ΓSpecIso R).inv.hom //
      ∀ (M : ModuleCat R) (m : M),
        (e.hom.app M).val.app (op ⊤) (tilde.toOpen M ⊤ m) =
          tensorUnitSection (X := (Spec R).toRingedSpace)
            (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m } := by
  let X := (Spec R).toRingedSpace
  let θ := globalSectionsMap X (Scheme.ΓSpecIso R).inv.hom
  let adjCR : DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ ⊣
      DCAG.PresheafOfModules.ChangeOfRings.restrictScalars θ :=
    DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction θ
  let adjT := tilde.adjunction (R := R)
  let adjA : associatedSheafFunctor (Spec R).toRingedSpace
      (Scheme.ΓSpecIso R).inv.hom ⊣ moduleSpecΓFunctor :=
    associatedSheafAdjunction.{u, u} (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom
  let e := adjT.leftAdjointUniq adjA
  refine ⟨e, ?_⟩
  intro M m
  have h := adjT.homEquiv_leftAdjointUniq_hom_app adjA M
  rw [adjT.homEquiv_unit] at h
  have h' := congrArg (fun f ↦ f m) h
  let G := constantModulePresheaf X M
  let : Algebra R (X.presheaf.obj (op ⊤)) := (θ.app (op ⊤)).hom.toAlgebra
  have hCR : (adjCR.unit.app G).app (op ⊤) m =
      (1 : X.presheaf.obj (op ⊤)) ⊗ₜ[R] m :=
    DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction_unit_app_apply θ G (op ⊤) m
  change ((e.hom.app M).val.app (op ⊤)) (tilde.toOpen M ⊤ m) =
    (adjA.unit.app M) m at h'
  have hunitA : (adjA.unit.app M) m =
      tensorUnitSection (X := (Spec R).toRingedSpace)
        (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m := by
    simp only [adjA]
    change ((PresheafOfModules.sheafificationAdjunction
      (R := structureSheafRing X)
      (𝟙 (structureSheafRing X).obj)).unit.app
        ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj G)).app (op ⊤)
        (((adjCR.unit.app G).app (op ⊤)) m) = _
    rw [hCR]
    rfl
  simpa only [hunitA] using h'

add_to_stacks 01I7 "quasi-coherence"
  AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde
add_to_sga "6 0 2.5" "partial"
  AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde
add_to_ega "I 1.4.1" "a ⇒ c for V = Spec A"
  AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde
add_to_ega "I 4.1.1" "affine case"
  AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde
add_to_stacks 01I7 "mapping property" AlgebraicGeometry.tilde.adjunction

end AlgebraicGeometry
