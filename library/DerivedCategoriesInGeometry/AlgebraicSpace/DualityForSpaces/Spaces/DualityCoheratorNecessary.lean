/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityCoheratorNecessary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardQuasicoherentCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.ProductStructureSheafNotQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentInternalHom
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Sites.Cohomology.InternalHom.SmallModelDerivedSheafHomFree
import Preliminaries.Tags.StacksAttribute

/-!
# The coherator cannot be dropped from the trace comparison on algebraic spaces

Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated algebraic spaces and `a` the
right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. [Stacks, Tag 0E58] asserts that for
`L ∈ D_QCoh(𝒪_X)` and `K ∈ D_QCoh(𝒪_Y)` the map of [Stacks, Tag 0E57]

`Rf_*R𝓗om_{𝒪_X}(L, a(K)) ⟶ R𝓗om_{𝒪_Y}(Rf_*L, K)`

becomes an isomorphism after applying the coherator `DQ_Y`. [Stacks, Tag 0GG3] says that it is
not an isomorphism without `DQ_Y`, referring to the counterexample of [Stacks, Tag 0GEU]: this
file is that counterexample on algebraic spaces.

Take an affine scheme `S` of the big fppf site, `Y = h_S`, `X = h_{𝔸¹_S}`, `f` the structure
morphism, `L = 𝒪_X` and `K = 𝒪_Y`. Then:

1. `X` and `Y` are quasi-compact and quasi-separated, and `Rf_*` preserves `D_QCoh`
   (`f` is affine), so the right adjoint `a` of the restriction makes sense;
2. the left hand side `Rf_*R𝓗om_{𝒪_X}(𝒪_X, M)` lies in `D_QCoh(𝒪_Y)` for every
   `M ∈ D_QCoh(𝒪_X)`, in particular for `M = a(𝒪_Y)`;
3. the zeroth cohomology sheaf of the right hand side `R𝓗om_{𝒪_Y}(Rf_*𝒪_X, 𝒪_Y)` is
   `∏_{n ≥ 0} 𝒪_Y`, because `Rf_*𝒪_X = f_*𝒪_X = 𝒪_Y^{⊕ ℕ}`;
4. when some `t ∈ Γ(S, 𝒪_S)` satisfies no equation `t^j = t^{j+1} b` — for instance `S = Spec ℤ`
   and `t = 2` — the product `∏_{n ≥ 0} 𝒪_Y` is not quasi-coherent, so the right hand side is
   not in `D_QCoh(𝒪_Y)`, and no morphism from the left hand side to the right hand side, the map
   of [Stacks, Tag 0E57] in particular, is an isomorphism, whatever the right adjoint `a`.

## Main results

* `traceSource_mem`: item (2).
* `nonempty_homology_traceTarget_iso`: item (3).

## Implementation notes

`Rf_*` is an arbitrary total right derived functor `(Rf, α)` of the direct image of `𝒪`-modules
on the small étale sites, and `R𝓗om` is the derived internal Hom of the small étale ringed site,
`AlgebraicGeometry.RingedSite.smallModelDerivedSheafHom`. The statement quantifies over every
right adjoint `a` of the restriction `AlgebraicGeometry.Space.liftQuasicoherentDerived` of `Rf_*`
and over every morphism between the two sides, so it covers the map of [Stacks, Tag 0E57] for
whichever `a` [Stacks, Tag 0E55] provides. The product `∏_{n ≥ 0} 𝒪_Y` is quasi-coherent when
`S` is the spectrum of a field, so the example needs an element `t` with no equation
`t^j = t^{j+1} b`.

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

/-- **The derived internal Hom `R𝓗om_{𝒪_Z}(-, -)` of an algebraic space `Z`**, on its small étale
ringed site. -/
abbrev derivedSheafHom (Z : AlgebraicSpaces B S hS) :
    (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))ᵒᵖ ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) :=
  RingedSite.smallModelDerivedSheafHom (smallEtaleRingedSite B S hS Z.1 Z.2)

/-- The structure sheaf `𝒪_Z` of an algebraic space, placed in degree zero. -/
abbrev structureSheafDerived (Z : AlgebraicSpaces B S hS) :
    DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Z.1 Z.2).O))

variable [IsAffine S]

/-- The direct image of modules along the structure morphism of the affine line is additive,
for the abelian structure on modules used in this file. -/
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

/-- The left hand side `Rf_*R𝓗om_{𝒪_X}(𝒪_X, M)` of the trace map, at an object `M` of `D(𝒪_X)` in
place of `a(𝒪_Y)`. -/
abbrev traceSource (M : DerivedCategory
    (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2)) :
    DerivedCategory (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2) :=
  Rf.obj (((derivedSheafHom B S hS (affineLineAlgebraicSpace B S hS)).obj
    (op (structureSheafDerived B S hS (affineLineAlgebraicSpace B S hS)))).obj M)

/-- The right hand side `R𝓗om_{𝒪_Y}(Rf_*𝒪_X, 𝒪_Y)` of the trace map. -/
abbrev traceTarget : DerivedCategory
    (Modules.{u, u} B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2) :=
  ((derivedSheafHom B S hS (affineBaseSpace B S hS)).obj
    (op (Rf.obj (structureSheafDerived B S hS (affineLineAlgebraicSpace B S hS))))).obj
    (structureSheafDerived B S hS (affineBaseSpace B S hS))

include α in
/-- **`Rf_*` preserves `D_QCoh`** along the structure morphism of the affine line, which is
affine. -/
theorem preservesQuasicoherentDerived : PreservesQuasicoherentDerived Rf := fun K i =>
  isQuasicoherentOnSite_homologyFunctor_derivedPushforward_of_isAffineHom B S hS
    (affineLineMap B S hS) Rf α
    (isAffineHom_affineLineMap B S hS) K.obj K.2 i

include α in
/-- **The left hand side lies in `D_QCoh(𝒪_Y)`.** For every `M` in `D_QCoh(𝒪_X)` — in particular
for `M = a(𝒪_Y)`, whatever the right adjoint `a` — the object `Rf_*R𝓗om_{𝒪_X}(𝒪_X, M)` lies in
`D_QCoh(𝒪_Y)`. -/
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
/-- On a quasi-coherent `𝒪_X`-module placed in degree zero, `Rf_*` is the direct image placed in
degree zero, `f` being affine. -/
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
/-- **`Rf_*𝒪_X ≅ 𝒪_Y^{⊕ ℕ}`**, placed in degree zero. -/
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
/-- **The right hand side: `H⁰(R𝓗om_{𝒪_Y}(Rf_*𝒪_X, 𝒪_Y)) ≅ ∏_{n ≥ 0} 𝒪_Y`.** -/
theorem nonempty_homology_traceTarget_iso :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj (traceTarget B S hS Rf) ≅
      piUnit (affineBaseSpace B S hS).2) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_structureSheaf_iso B S hS Rf α
  exact ⟨(DerivedCategory.homologyFunctor _ 0).mapIso
      (((derivedSheafHom B S hS (affineBaseSpace B S hS)).mapIso e.op).app _).symm ≪≫
    RingedSite.smallModelDerivedSheafHomFreeHomologyIso
      (smallEtaleRingedSite B S hS (affineBaseSpace B S hS).1 (affineBaseSpace B S hS).2)
        (ULift.{u} ℕ)⟩

/-- **`∏_{n ≥ 0} 𝒪_Y` is not quasi-coherent** when some `t ∈ Γ(S, 𝒪_S)` satisfies no equation
`t^j = t^{j+1} b`. -/
theorem not_isQuasicoherentOnSite_piUnit_affineBase (t : Γ(S, ⊤))
    (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b) :
    ¬ (piUnit (affineBaseSpace B S hS).2).IsQuasicoherentOnSite :=
  not_isQuasicoherentOnSite_piUnit (affineBaseSpace B S hS).2 (affineBaseChart B S hS)
    (isAffineChart_affineBaseChart B S hS) t ht

include α in
/-- **The right hand side is not in `D_QCoh(𝒪_Y)`** under the condition on `S`. -/
theorem traceTarget_not_mem (t : Γ(S, ⊤))
    (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b) :
    ¬ quasicoherentDerivedProperty (affineBaseSpace B S hS) (traceTarget B S hS Rf) := fun h => by
  obtain ⟨e⟩ := nonempty_homology_traceTarget_iso B S hS Rf α
  exact not_isQuasicoherentOnSite_piUnit_affineBase B S hS t ht
    ((SheafOfModules.isQuasicoherentOnSite _).prop_of_iso e (h 0))

include α in
/-- **No isomorphism between the two sides.** Under the condition on `S`, for no `M` in
`D_QCoh(𝒪_X)` is `Rf_*R𝓗om_{𝒪_X}(𝒪_X, M)` isomorphic to `R𝓗om_{𝒪_Y}(Rf_*𝒪_X, 𝒪_Y)`. -/
theorem isEmpty_iso (t : Γ(S, ⊤)) (ht : ∀ (j : ℕ) (b : Γ(S, ⊤)), t ^ j ≠ t ^ (j + 1) * b)
    (M : DerivedCategory (Modules.{u, u} B S hS (affineLineAlgebraicSpace B S hS).1
      (affineLineAlgebraicSpace B S hS).2))
    (hM : quasicoherentDerivedProperty (affineLineAlgebraicSpace B S hS) M) :
    IsEmpty (traceSource B S hS Rf M ≅ traceTarget B S hS Rf) :=
  ⟨fun e => traceTarget_not_mem B S hS Rf α t ht
    ((quasicoherentDerivedProperty _).prop_of_iso e (traceSource_mem B S hS Rf α M hM))⟩

end AlgebraicGeometry.Space.UncoheratedTrace

end
