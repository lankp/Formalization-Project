/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness over an affine base at a point

* `AlgebraicGeometry.isFlatOverAt_spec_tilde_iff_flat_localizedModule`: for a ring map `A → B` and a
  `B`-module `M`, the quasi-coherent module `M^~` is flat over `Spec A` at a prime `q` of `B` if and
  only if `M_q` is a flat `A`-module. -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

noncomputable section

/-- For a ring map `φ : A ⟶ B` and a `B`-module `M`, the module `M^~` on `Spec B` is flat over `Spec
A` at a prime `q` if and only if the localization `M_q` is a flat `A`-module. -/
theorem isFlatOverAt_spec_tilde_iff_flat_localizedModule {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : ModuleCat.{u} B) [Algebra (A : Type u) (B : Type u)] [Module (A : Type u) (M : Type u)]
    [IsScalarTower (A : Type u) (B : Type u) (M : Type u)]
    (hφ : φ.hom = algebraMap (A : Type u) (B : Type u)) (q : PrimeSpectrum (B : Type u)) :
    IsFlatOverAt (Spec.map φ).toLRSHom.toShHom (tilde M) q ↔
      Module.Flat (A : Type u) (LocalizedModule.AtPrime q.asIdeal (M : Type u)) := by
  let p : Ideal (A : Type u) := q.asIdeal.comap φ.hom
  have hp : p.IsPrime := Ideal.comap_isPrime φ.hom q.asIdeal
  let : Algebra (B : Type u) ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
  let : Algebra (A : Type u) ((Spec A).presheaf.stalk ⟨p, hp⟩) :=
    StructureSheaf.stalkAlgebra A ⟨p, hp⟩
  let : IsLocalization.AtPrime ((Spec A).presheaf.stalk ⟨p, hp⟩) p :=
    StructureSheaf.IsLocalization.to_stalk A ⟨p, hp⟩
  let : Module ((Spec B).presheaf.stalk q) ((tilde M).presheaf.stalk q) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := (Spec B).presheaf) (tilde M).val q
  let : Module (B : Type u) ((tilde M).presheaf.stalk q) :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M q
  let : Module (A : Type u) ((tilde M).presheaf.stalk q) :=
    Module.compHom _ (algebraMap (A : Type u) (B : Type u))
  let : IsScalarTower (A : Type u) (B : Type u) ((tilde M).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module ((Spec A).presheaf.stalk ⟨p, hp⟩) ((tilde M).presheaf.stalk q) :=
    Module.compHom _ ((Spec.map φ).stalkMap q).hom
  have : IsScalarTower (A : Type u) ((Spec A).presheaf.stalk ⟨p, hp⟩)
      ((tilde M).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun r n => by
      refine (congrArg (fun z : (Spec B).presheaf.stalk q => z • n)
        (congrArg (fun k : CommRingCat.Hom _ _ => k.hom r) (stalkMap_toStalk φ q))).trans ?_
      change (φ.hom r) • n = r • n
      rw [hφ, IsScalarTower.algebraMap_smul]
  let e := IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl (M : Type u)) (tilde.toStalk M q).hom
  change Module.Flat ((Spec A).presheaf.stalk ⟨p, hp⟩) ((tilde M).presheaf.stalk q) ↔ _
  rw [Module.flat_iff_of_isLocalization ((Spec A).presheaf.stalk ⟨p, hp⟩) p.primeCompl]
  exact (Module.Flat.equiv_iff (e.restrictScalars (A : Type u))).symm

end

end AlgebraicGeometry
