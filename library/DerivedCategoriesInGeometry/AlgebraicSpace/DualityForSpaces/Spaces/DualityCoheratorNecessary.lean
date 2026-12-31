/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityCoheratorNecessary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleRingedSiteEssentiallySmall
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentTensorProduct
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.ProductStructureSheafNotQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Sites.Cohomology.InternalHom.SmallModelDerivedSheafHomFree
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.ModulesOnSites.Sheaf.UliftSectionsSelf
public import Preliminaries.SheavesOfModules.Topologies.CoherentInternalHomOnSite
import Preliminaries.Tags.StacksAttribute

/-!
# The coherator in the trace comparison on algebraic spaces

Let `a` be the right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. The map
`Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` becomes an isomorphism after applying the coherator of `Y`,
but is not one in general. Here `Y` is an affine scheme `S`, `X` the affine line over it, `L = 𝒪_X`
and `K = 𝒪_Y`. The left side has quasi-coherent cohomology. The right side has `∏_{n ≥ 0} 𝒪_Y` in
degree zero, which is not quasi-coherent if some function `t` on `S` satisfies no equation `t^j =
t^{j+1} b`, as `t = 2` on `Spec ℤ`.

## Main results

* `AlgebraicGeometry.Space.UncoheratedTrace.traceSource_mem`: the left side is in `D_QCoh(𝒪_Y)`.
* `AlgebraicGeometry.Space.UncoheratedTrace.nonempty_homology_traceTarget_iso`: the cohomology of
  the right side in degree zero is `∏_{n ≥ 0} 𝒪_Y`.
* `AlgebraicGeometry.Space.UncoheratedTrace.isEmpty_iso`: the two sides are not isomorphic.

## Implementation notes

`Rf_*` is any total right derived functor `(Rf, α)` of the direct image. The result is stated for
every object of `D_QCoh(𝒪_X)` in place of `a(𝒪_Y)`, so it does not depend on the choice of `a`.

## References

* [Stacks Project, Tag 0GG3](https://stacks.math.columbia.edu/tag/0GG3)
* [Stacks Project, Tag 0E58](https://stacks.math.columbia.edu/tag/0E58)
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 0GEU](https://stacks.math.columbia.edu/tag/0GEU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space.UncoheratedTrace

attribute [local instance] spaceModulesHasDerivedCategory
attribute [local instance] enoughInjectives_modules_ringUniverse
attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The derived internal Hom of the modules on an algebraic space `Z`. -/
abbrev derivedSheafHom (Z : AlgebraicSpaces B S hS) :
    (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))ᵒᵖ ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) :=
  RingedSite.smallModelDerivedSheafHom (smallEtaleRingedSite B S hS Z.1 Z.2)

/-- The structure sheaf of an algebraic space `Z` in degree zero. -/
abbrev structureSheafDerived (Z : AlgebraicSpaces B S hS) :
    DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Z.1 Z.2).O))

variable [IsAffine S]

/-- The direct image of modules along the structure morphism of the affine line is additive, for the
abelian structure on modules used here. -/
instance modulePushforward_affineLineMap_additive :
    (modulePushforward B S hS (affineLineMap B S hS)).Additive :=
  modulePushforward_additive B S hS _

variable
  (Rf : DerivedCategory (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
    (affineLineAlgebraicSpace B S hS).2) ⥤
    DerivedCategory (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2))
  (α : (modulePushforward B S hS (affineLineMap B S hS)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
  [Rf.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2) (ComplexShape.up ℤ))]

/-- The complex `Rf_* RHom(𝒪_X, M)`, for `M` in `D(𝒪_X)`. -/
abbrev traceSource (M : DerivedCategory
    (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2)) :
    DerivedCategory (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2) :=
  Rf.obj (((derivedSheafHom B S hS (affineLineAlgebraicSpace B S hS)).obj
    (op (structureSheafDerived B S hS (affineLineAlgebraicSpace B S hS)))).obj M)

/-- The complex `RHom(Rf_* 𝒪_X, 𝒪_Y)`. -/
abbrev traceTarget : DerivedCategory
    (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2) :=
  ((derivedSheafHom B S hS (affineBaseSpace B S hS)).obj
    (op (Rf.obj (structureSheafDerived B S hS (affineLineAlgebraicSpace B S hS))))).obj
    (structureSheafDerived B S hS (affineBaseSpace B S hS))

include α in
/-- The derived direct image along the structure morphism of the affine line preserves complexes
with quasi-coherent cohomology. -/
theorem preservesQuasicoherentDerived : PreservesQuasicoherentDerived Rf := fun K i =>
  isQuasicoherentOnSite_homologyFunctor_derivedPushforward_of_isAffineHom B S hS
    (affineLineMap B S hS) Rf α
    (isAffineHom_affineLineMap B S hS) K.obj K.2 i

include α in
/-- If `M` has quasi-coherent cohomology, then so has `Rf_* RHom(𝒪_X, M)`. -/
theorem traceSource_mem (M : DerivedCategory
    (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1 (affineLineAlgebraicSpace B S hS).2))
    (hM : quasicoherentDerivedProperty (affineLineAlgebraicSpace B S hS) M) :
    quasicoherentDerivedProperty (affineBaseSpace B S hS) (traceSource B S hS Rf M) :=
  (quasicoherentDerivedProperty _).prop_of_iso
    (Rf.mapIso
      (RingedSite.smallModelDerivedSheafHomStructureSheafIso
        (smallEtaleRingedSite B S hS (affineLineAlgebraicSpace B S hS).1
          (affineLineAlgebraicSpace B S hS).2) M)).symm
    (preservesQuasicoherentDerived B S hS Rf α ⟨M, hM⟩)

include α in
/-- The derived direct image of a quasi-coherent module on the affine line is its direct image, in
degree zero. -/
def derivedPushforwardSingleIso
    (M : Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2)
    (hM : M.IsQuasicoherentOnSite) :
    Rf.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((modulePushforward B S hS (affineLineMap B S hS)).obj M) :=
  let K := (CochainComplex.singleFunctor
    (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1 (affineLineAlgebraicSpace B S hS).2)
    0).obj M
  have := isIso_derivedModulePushforwardUnit_app_of_isQuasicoherentOnSite B S hS
    (affineLineMap B S hS)
    (isAffineHom_affineLineMap B S hS) Rf α K
    (isQuasicoherentOnSite_singleFunctor_obj_X B S hS 0 M hM)
  Rf.mapIso (((DerivedCategory.singleFunctorIsoCompQ _ 0).app M) ≪≫
      ((DerivedCategory.quotientCompQhIso _).app K).symm) ≪≫
    (asIso (α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))).symm ≪≫
    (DerivedCategory.quotientCompQhIso _).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePushforward B S hS (affineLineMap B S hS)) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ
      (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2) 0).app
      ((modulePushforward B S hS (affineLineMap B S hS)).obj M)).symm

include α in
/-- The derived direct image `Rf_* 𝒪_X` is the free module `𝒪_Y^{⊕ ℕ}` in degree zero. -/
theorem nonempty_derivedPushforward_structureSheaf_iso :
    Nonempty (Rf.obj (structureSheafDerived B S hS (affineLineAlgebraicSpace B S hS)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.free
        (R := DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2).O)
            (ULift.{u} ℕ))) := by
  obtain ⟨e⟩ := nonempty_affineLineDirectImageFreeIso B S hS
  exact ⟨derivedPushforwardSingleIso B S hS Rf α _ (SheafOfModules.isQuasicoherentOnSite_unit _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e⟩

include α in
/-- The cohomology of `RHom(Rf_* 𝒪_X, 𝒪_Y)` in degree zero is `∏_{n ≥ 0} 𝒪_Y`. -/
theorem nonempty_homology_traceTarget_iso :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj (traceTarget B S hS Rf) ≅
      piUnit (affineBaseSpace B S hS).2) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_structureSheaf_iso B S hS Rf α
  exact ⟨(DerivedCategory.homologyFunctor _ 0).mapIso
      (((derivedSheafHom B S hS (affineBaseSpace B S hS)).mapIso e.op).app _).symm ≪≫
    RingedSite.smallModelDerivedSheafHomFreeHomologyIso
      (smallEtaleRingedSite B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2)
        (ULift.{u} ℕ)⟩

/-- Let `t` be a function on `S` that satisfies no equation `t^j = t^{j+1} b`. Then `∏_{n ≥ 0} 𝒪_Y`
is not quasi-coherent. -/
theorem not_isQuasicoherentOnSite_piUnit_affineBase (t : Γ(S, ⊤))
    (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b) :
    ¬ (piUnit (affineBaseSpace B S hS).2).IsQuasicoherentOnSite :=
  not_isQuasicoherentOnSite_piUnit (affineBaseSpace B S hS).2 (affineBaseChart B S hS)
    (isAffineChart_affineBaseChart B S hS) t ht

include α in
/-- Let `t` be a function on `S` that satisfies no equation `t^j = t^{j+1} b`. Then the cohomology
of `RHom(Rf_* 𝒪_X, 𝒪_Y)` is not quasi-coherent. -/
theorem traceTarget_not_mem (t : Γ(S, ⊤))
    (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b) :
    ¬ quasicoherentDerivedProperty (affineBaseSpace B S hS) (traceTarget B S hS Rf) := fun h => by
  obtain ⟨e⟩ := nonempty_homology_traceTarget_iso B S hS Rf α
  exact not_isQuasicoherentOnSite_piUnit_affineBase B S hS t ht
    ((SheafOfModules.isQuasicoherentOnSite _).prop_of_iso e (h 0))

include α in
/-- Let `t` be a function on `S` that satisfies no equation `t^j = t^{j+1} b`, and `M` a complex on
the affine line with quasi-coherent cohomology. Then `Rf_* RHom(𝒪_X, M)` and `RHom(Rf_* 𝒪_X, 𝒪_Y)`
are not isomorphic. -/
theorem isEmpty_iso (t : Γ(S, ⊤)) (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b)
    (M : DerivedCategory (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2))
    (hM : quasicoherentDerivedProperty (affineLineAlgebraicSpace B S hS) M) :
    IsEmpty (traceSource B S hS Rf M ≅ traceTarget B S hS Rf) :=
  ⟨fun e => traceTarget_not_mem B S hS Rf α t ht
    ((quasicoherentDerivedProperty _).prop_of_iso e (traceSource_mem B S hS Rf α M hM))⟩

end AlgebraicGeometry.Space.UncoheratedTrace

end
