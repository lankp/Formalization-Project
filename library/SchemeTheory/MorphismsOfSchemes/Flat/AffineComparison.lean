/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/AffineComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness over the base at a point, read in an affine chart

The two stalkwise flatness conditions of a morphism of schemes — flatness of the morphism at a
point and flatness over the target of a quasi-coherent module at a point — are conditions on
local rings and their modules. On an affine chart each of them becomes a statement about a
localization of a ring of sections, and this file supplies the two translations.

For a morphism `f : X ⟶ S` and compatible affine opens `x ∈ V ⊆ f⁻¹(U)`, flatness of `f` at
`x` is flatness of the localization of `Γ(X, V)` at the prime of `x`, as a module over
`Γ(S, U)`. For a ring map `A → B` and a `B`-module `M`, flatness of `M^~` over `Spec A` at a
prime `q` of `B` is flatness of the localization `M_q` as an `A`-module.

## Main results

* `AlgebraicGeometry.isFlatOverAt_spec_tilde_iff_flat_localizedModule`: the translation for a
  quasi-coherent module on an affine scheme.

## Implementation notes

The first translation is Mathlib's `AlgebraicGeometry.IsAffineOpen.arrowStalkMapIso`, which
identifies the stalk map of `f` at `x` with the induced map of localizations of `f.appLE U V`,
followed by `Module.flat_localizationAtPrime_iff_flat_localRingHom`.

The second is the identification of the stalk of `M^~` at `q` with the localized module `M_q`
(`AlgebraicGeometry.tilde.toStalk`, which is a localization map by
`AlgebraicGeometry.tilde.isLocalizedModule_toStalk`), together with the fact that the base
stalk `A_p` is a localization of `A` through which the module structure factors
(`Module.flat_iff_of_isLocalization`). That the two composites `A → A_p → M_q` and
`A → B → M_q` agree is `AlgebraicGeometry.stalkMap_toStalk`.

Since `Localization q.primeCompl` is by definition `LocalizedModule q.primeCompl B`, the first
statement's conclusion is also a statement about the local ring of `X` at `x`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

noncomputable section

/-- **Flatness of `M^~` over an affine base at a prime.** For a ring map `φ : A ⟶ B` presenting
`B` as an `A`-algebra and a `B`-module `M`, the module `M^~` on `Spec B` is flat over `Spec A` at
a prime `q` exactly when the localization `M_q` is flat as an `A`-module. -/
theorem isFlatOverAt_spec_tilde_iff_flat_localizedModule {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : ModuleCat.{u} B) [Algebra (A : Type u) (B : Type u)] [Module (A : Type u) (M : Type u)]
    [IsScalarTower (A : Type u) (B : Type u) (M : Type u)]
    (hφ : φ.hom = algebraMap (A : Type u) (B : Type u)) (q : PrimeSpectrum (B : Type u)) :
    IsFlatOverAt (Spec.map φ).toLRSHom.toShHom (tilde M) q ↔
      Module.Flat (A : Type u) (LocalizedModule.AtPrime q.asIdeal (M : Type u)) := by
  let : q.asIdeal.IsPrime := q.isPrime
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
  have hB (b : B) (m : (tilde M).presheaf.stalk q) :
      (algebraMap (B : Type u) ((Spec B).presheaf.stalk q) b) • m = b • m := rfl
  let : Module (A : Type u) ((tilde M).presheaf.stalk q) :=
    Module.compHom _ (algebraMap (A : Type u) (B : Type u))
  let : IsScalarTower (A : Type u) (B : Type u) ((tilde M).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module ((Spec A).presheaf.stalk ⟨p, hp⟩) ((tilde M).presheaf.stalk q) :=
    Module.compHom _ ((Spec.map φ).stalkMap q).hom
  have hbase (r : (A : Type u)) : ((Spec.map φ).stalkMap q).hom
      (algebraMap (A : Type u) ((Spec A).presheaf.stalk ⟨p, hp⟩) r) =
      (algebraMap (B : Type u) ((Spec B).presheaf.stalk q)) (φ.hom r) :=
    congrArg (fun k : CommRingCat.Hom _ _ => k.hom r) (stalkMap_toStalk φ q)
  let : IsScalarTower (A : Type u) ((Spec A).presheaf.stalk ⟨p, hp⟩)
      ((tilde M).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun r n => by
      change ((Spec.map φ).stalkMap q).hom
        (algebraMap (A : Type u) ((Spec A).presheaf.stalk ⟨p, hp⟩) r) • n = r • n
      rw [hbase r, hB, hφ]
      exact IsScalarTower.algebraMap_smul (B : Type u) r n
  let e : LocalizedModule.AtPrime q.asIdeal (M : Type u) ≃ₗ[(B : Type u)]
      ((tilde M).presheaf.stalk q) :=
    IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap _ (M : Type u)) (tilde.toStalk M q).hom
  change Module.Flat ((Spec A).presheaf.stalk ⟨p, hp⟩) ((tilde M).presheaf.stalk q) ↔ _
  rw [Module.flat_iff_of_isLocalization ((Spec A).presheaf.stalk ⟨p, hp⟩) p.primeCompl]
  exact (Module.Flat.equiv_iff (e.restrictScalars (A : Type u))).symm

end

end AlgebraicGeometry
