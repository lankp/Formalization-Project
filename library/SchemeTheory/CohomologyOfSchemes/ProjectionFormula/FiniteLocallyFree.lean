/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/FiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.LocalityTransport
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality

/-!
# The projection formula at a finite locally free module on the target

For a morphism of ringed spaces `f : Z ⟶ X`, an `𝒪_Z`-module `𝒢` and an `𝒪_X`-module `ℋ`, there is
the canonical map

`DCAG.AffineProjectionFormula.projectionFormulaMap f 𝒢 ℋ : f_*𝒢 ⊗_{𝒪_X} ℋ ⟶ f_*(𝒢 ⊗_{𝒪_Z} f^*ℋ)`.

For a morphism of schemes it is invertible if `ℋ` is finite locally free: each point of `X` has a
neighbourhood on which `ℋ` is isomorphic to `SheafOfModules.free I` for a finite `I`. A free module
on a finite index type is a finite biproduct of copies of the structure sheaf, for which
`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_biproduct_structureModule` gives the
invertibility, and the map is compatible with restriction to opens.

## Main definitions

* `DCAG.AffineProjectionFormula.freeIsoBiproductStructureModule`: a free sheaf of modules on a
  finite index type is a finite biproduct of copies of the structure sheaf.
* `DCAG.AffineProjectionFormula.openRestrictFreeIso`: the restriction of a free sheaf of modules to
  an open of a scheme is the free sheaf of modules on the same index type.

## Main results

* `DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_free`: the projection formula at a free
  module of finite rank on the target, for any morphism of ringed spaces.
* `DCAG.AffineProjectionFormula.isIso_openRestrictHom_projectionFormulaMap_of_isIso`: if the map is
  invertible for a module that is isomorphic to `ℋ` on an open `V`, then the map for `ℋ` is
  invertible on `V`.
* `DCAG.AffineProjectionFormula.isIso_projectionFormulaMap_of_isFiniteLocallyFree`: the projection
  formula at a finite locally free module, for a morphism of schemes.

## Implementation notes

The hypothesis is `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree ℋ`, written out.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01E7](https://stacks.math.columbia.edu/tag/01E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry

namespace DCAG.AffineProjectionFormula

universe u

/-! ### A finite free module is a finite biproduct of copies of the structure sheaf -/

/-- **A free sheaf of modules on a finite index type is a finite biproduct of copies of the
structure sheaf.**  The free sheaf is the coproduct of `I` copies of the unit; reindexing it
along `I ≃ Fin (Nat.card I)` brings the index type down to `Type`, where the coproduct is a
biproduct. -/
def freeIsoBiproductStructureModule (W : AlgebraicGeometry.RingedSpace.{u, u}) (I : Type u)
    [Finite I] :
    SheafOfModules.free.{u} (R := structureRingSheaf W) I ≅
      freeStructureModule W (Fin (Nat.card I)) :=
  (Sigma.whiskerEquiv (Finite.equivFin I) (fun _ => Iso.refl (structureModule W)) :
      (∐ fun _ : I => structureModule W) ≅
        ∐ fun _ : Fin (Nat.card I) => structureModule W) ≪≫
    (biproduct.isoCoproduct fun _ : Fin (Nat.card I) => structureModule W).symm

/-- **The projection formula at a free module of finite rank on the target**, for an arbitrary
morphism of ringed spaces and with no hypothesis on `𝒢`. -/
theorem isIso_projectionFormulaMap_free {X Z : AlgebraicGeometry.RingedSpace.{u, u}} (f : Z ⟶ X)
    (G : SheafOfModules.{u} (structureRingSheaf Z)) (I : Type u) [Finite I] :
    IsIso (projectionFormulaMap f G (SheafOfModules.free.{u} (R := structureRingSheaf X) I)) :=
  isIso_projectionFormulaMap_of_iso f G (freeIsoBiproductStructureModule X I).symm
    (isIso_projectionFormulaMap_biproduct_structureModule f G (Fin (Nat.card I)))

/-! ### The restriction of a free module to an open -/

/-- **The restriction of a free sheaf of modules to an open of a scheme is the free sheaf of
modules on the same index type.**  Restriction is the inverse image
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`), and the inverse image of a free
module along an arbitrary morphism of ringed spaces is free
(`RingedSpaceModuleAdjunction.modulePullbackObjFreeIso`). -/
def openRestrictFreeIso {X : Scheme.{u}} (V : X.Opens) (I : Type u) :
    openRestrictModule V
        (SheafOfModules.free.{u} (R := structureRingSheaf X.toRingedSpace) I) ≅
      SheafOfModules.free.{u}
        (R := structureRingSheaf (V : Scheme.{u}).toRingedSpace) I :=
  (Scheme.Modules.restrictFunctorIsoPullback V.ι).app
      (show X.Modules from SheafOfModules.free.{u} I) ≪≫
    modulePullbackObjFreeIso V.ι.toLRSHom.toShHom I

/-! ### The projection formula at a finite locally free module -/

section Locality

variable {Z X : Scheme.{u}} (f : Z ⟶ X)
  (G : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))
  (H : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace))

/-- **The restriction of the projection-formula map to an open on which the module on the target
agrees with one at which the map is already invertible is invertible.** -/
theorem isIso_openRestrictHom_projectionFormulaMap_of_isIso (V : X.Opens)
    (E : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace))
    (hE : IsIso (projectionFormulaMap f.toLRSHom.toShHom G E))
    (e : openRestrictModule V E ≅ openRestrictModule V H) :
    IsIso (openRestrictHom V (projectionFormulaMap f.toLRSHom.toShHom G H)) := by
  refine (isIso_openRestrictHom_iff V _).mpr ?_
  have c0 : IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map
      (projectionFormulaMap f.toLRSHom.toShHom G E)) :=
    ((pullbackFunctor V.ι.toLRSHom.toShHom).mapIso
      (@asIso _ _ _ _ (projectionFormulaMap f.toLRSHom.toShHom G E) hE)).isIso_hom
  have c1 := (isIso_pullback_projectionFormulaMap_congr f V G (openRestrictUnit V E)
    (isIso_pullback_openRestrictUnit V E)).mp c0
  have hk2 := ((pullbackFunctor V.ι.toLRSHom.toShHom).mapIso
    ((Scheme.Modules.pushforward V.ι).mapIso e)).isIso_hom
  have c2 := (isIso_pullback_projectionFormulaMap_congr f V G _ hk2).mp c1
  exact (isIso_pullback_projectionFormulaMap_congr f V G (openRestrictUnit V H)
    (isIso_pullback_openRestrictUnit V H)).mpr c2

/-- **The projection formula for a morphism of schemes at a module on the target which is free of
finite rank on each member of an open covering**, in the free-sheaf spelling: the canonical map
`f_*𝒢 ⊗_{𝒪_X} ℋ ⟶ f_*(𝒢 ⊗_{𝒪_Z} f^*ℋ)` is an isomorphism, with no hypothesis on `𝒢` and none on
`f`. -/
theorem isIso_projectionFormulaMap_of_restrict_free
    (I : X.carrier → Type u) [∀ x, Finite (I x)]
    (V : X.carrier → X.Opens) (hx : ∀ x, x ∈ V x)
    (e : ∀ x, openRestrictModule (V x) H ≅ SheafOfModules.free.{u} (I x)) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom G H) := by
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict
    (show (show X.Modules from _) ⟶ (show X.Modules from _) from
      projectionFormulaMap f.toLRSHom.toShHom G H) V (IsOpenCover.mk ?_) fun x =>
    isIso_openRestrictHom_projectionFormulaMap_of_isIso f G H (V x)
      (SheafOfModules.free.{u} (I x))
      (isIso_projectionFormulaMap_free f.toLRSHom.toShHom G (I x))
      (openRestrictFreeIso (V x) (I x) ≪≫ (e x).symm)
  refine le_antisymm le_top ?_
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- **The projection formula for a morphism of schemes at a finite locally free module on the
target**: for `𝒢` an arbitrary `𝒪_Z`-module and `ℋ` an `𝒪_X`-module such that every point of `X`
has a neighbourhood on which `ℋ` is free of finite rank, the canonical map
`f_*𝒢 ⊗_{𝒪_X} ℋ ⟶ f_*(𝒢 ⊗_{𝒪_Z} f^*ℋ)` is an isomorphism.

The condition on `ℋ` is `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree ℋ` written out. -/
theorem isIso_projectionFormulaMap_of_isFiniteLocallyFree
    (hH : ∀ x : X.carrier, ∃ (V : X.Opens) (_ : x ∈ V) (I : Type u) (_ : Finite I),
      Nonempty (openRestrictModule V H ≅ SheafOfModules.free.{u} I)) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom G H) := by
  choose V hV I hI e using hH
  exact isIso_projectionFormulaMap_of_restrict_free f G H I V hV fun x => (e x).some

end Locality

end DCAG.AffineProjectionFormula

end
