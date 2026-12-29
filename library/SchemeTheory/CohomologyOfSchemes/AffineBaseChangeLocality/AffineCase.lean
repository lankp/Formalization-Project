/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeLocality/AffineCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units

/-!
# Base change for the direct image over affine schemes

For ring maps `A ⟶ B` and `A ⟶ A'`, the square of spectra
```
Spec (B ⊗[A] A') --g'--> Spec B
|f'                      |f
Spec A'          --g-->   Spec A
```
is cartesian, and the base-change morphism `g^* f_* ⟶ f'_* (g')^*` of
`DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` ought to be invertible at every
quasi-coherent module.  This file assembles that statement: it reduces invertibility to
bijectivity on global sections, exhibits the resulting comparison of `A'`-modules
`A' ⊗[A] Γ(𝓕, ⊤) ⟶ (B ⊗[A] A') ⊗[B] Γ(𝓕, ⊤)`, and proves that any `A'`-linear map of that shape
which carries `1 ⊗ m` to `1 ⊗ m` is bijective.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBaseChangeLocality.tildeΓIso`: a quasi-coherent module on
  `Spec R` is the module associated to its global sections.

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChangeLocality.sectionsPullbackIso_hom_unit`: under the
  identification of the global sections of the inverse image along `Spec.map φ` with
  `T ⊗_R Γ(𝓕, ⊤)`, the unit of the pullback--pushforward adjunction is `m ↦ 1 ⊗ m`.

## Implementation notes

`tildeΓIso` is written through `AlgebraicGeometry.Scheme.Modules.fromTildeΓNatTrans` rather than
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ`, matching the components of
`DCAG.AlgebraicGeometry.SectionsColimit.sectionsPullbackIso`. The middle object of that composite
is `(tilde.functor R).obj (moduleSpecΓFunctor.obj 𝓕)` in one spelling and
`tilde ((modulesSpecToSheaf.obj 𝓕).presheaf.obj (op ⊤))` in the other, and the two are
interconvertible only by unfolding a semireducible definition, which `simp` and `rw` will not do.
With the components in the first spelling the composite can be taken apart by `Iso.trans_hom`.

The module-theoretic half is phrased throughout in terms of `ModuleCat.extendScalars` and
`ModuleCat.restrictScalars`, whose module structures are `Module.compHom` of the given ring map.
Those are *not* definitionally the `Algebra`-derived structures, so the tensor products appearing
here are not the ones `TensorProduct.AlgebraTensorModule.cancelBaseChange` is stated for; the
inverse comparison is therefore built by hand from `TensorProduct.liftAddHom`, which needs no
module structure on its target.  For the same reason pure tensors are introduced through the
abbreviations `tmulA` and `tmulB`: a tensor written twice with different expected types picks up
different instance paths and the two terms are then not syntactically equal, which defeats `rw`.
`toRestrictScalars` and `ofRestrictScalars` are the identity on elements, present only to put a
syntactic marker on the module structure in play.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped ChangeOfRings TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeLocality

variable {R T : CommRingCat.{u}} (φ : R ⟶ T)

/-- A quasi-coherent module on an affine scheme is the module associated to its global
sections. -/
noncomputable def tildeΓIso (F : (Spec R).Modules) [F.IsQuasicoherent] :
    (tilde.functor R).obj (moduleSpecΓFunctor.obj F) ≅ F :=
  @asIso _ _ _ _ (Scheme.Modules.fromTildeΓNatTrans.app F)
    (show IsIso (Scheme.Modules.fromTildeΓ F) from inferInstance)

/-- On global sections, the inverse of `tildeΓIso F` is the unit `Γ(F, ⊤) ⟶ Γ(Γ(F, ⊤)^~, ⊤)`. -/
theorem moduleSpecΓFunctor_map_tildeΓIso_inv (F : (Spec R).Modules) [F.IsQuasicoherent] :
    moduleSpecΓFunctor.map (tildeΓIso F).inv =
      tilde.toTildeΓNatIso.hom.app (moduleSpecΓFunctor.obj F) := by
  rw [← Functor.mapIso_inv]
  exact ((Iso.comp_hom_eq_id _).mp
    (tilde.adjunction.right_triangle_components F)).symm

open SectionsColimit in
/-- Under the identification `SectionsColimit.sectionsPullbackIso` of the global sections of the
inverse image of `F` along `Spec.map φ` with `T ⊗_R Γ(F, ⊤)`, the unit of the
pullback--pushforward adjunction sends `m` to `1 ⊗ m`. -/
theorem sectionsPullbackIso_hom_unit (F : (Spec R).Modules) [F.IsQuasicoherent]
    (x : moduleSpecΓFunctor.obj F)
    (y : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map φ)).obj F))
    (hy : (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app F)).hom x = y) :
    (SectionsColimit.sectionsPullbackIso φ F).hom.hom y = (1 : T) ⊗ₜ[R, φ.hom] x := by
  have hnat := congr(moduleSpecΓFunctor.map
    $((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality
      (tildeΓIso F).inv))
  rw [Functor.map_comp, Functor.map_comp] at hnat
  have hnat' := congr(ModuleCat.Hom.hom $hnat x)
  simp only [Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply] at hnat'
  have h3 : (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullback (Spec.map φ)).map (tildeΓIso F).inv)).hom y =
      (moduleSpecΓFunctor.map ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map φ)).unit.app ((tilde.functor R).obj (moduleSpecΓFunctor.obj F)))).hom
        ((tilde.toTildeΓNatIso.hom.app (moduleSpecΓFunctor.obj F)).hom x) := by
    rw [← moduleSpecΓFunctor_map_tildeΓIso_inv, hnat', ← hy]
    rfl
  have hdef : SectionsColimit.sectionsPullbackIso φ F =
      moduleSpecΓFunctor.mapIso
          ((Scheme.Modules.pullback (Spec.map φ)).mapIso (tildeΓIso F).symm) ≪≫
        tildeSectionsPullbackIso φ (moduleSpecΓFunctor.obj F) := rfl
  rw [hdef]
  simp only [tildeSectionsPullbackIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h3, AffineBaseChange.tildePullbackIso_unit φ (moduleSpecΓFunctor.obj F) x]
  exact congr(ModuleCat.Hom.hom
    $((tilde.toTildeΓNatIso.app
        ((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj F))).hom_inv_id)
    ((1 : T) ⊗ₜ[R, φ.hom] x))

section Core

/-- Restriction of scalars does not change the underlying set: this is the identity map on
elements, written so that its target carries the restricted module structure. -/
def toRestrictScalars {R S : Type u} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{u} S}
    (m : M) : (ModuleCat.restrictScalars f).obj M := m

end Core

end DCAG.AlgebraicGeometry.AffineBaseChangeLocality

end
