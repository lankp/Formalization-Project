/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TildeStalkKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.ModulesOnSites.FlatTensorShortExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.SheavesOfModules.StalkKFlat
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange

/-!
# The stalks of `M̃`, and K-flatness of `M̃^•`

Let `R` be a commutative ring and `x` a point of `Spec R`. The stalk at `x` of the sheaf `M̃`
associated to an `R`-module `M` is `𝒪_{Spec R,x} ⊗_R M`, naturally in `M`: both sides are left
adjoint to restriction of scalars along `R ⟶ 𝒪_{Spec R,x}`, since the global sections of a
skyscraper sheaf at `x` are its value. Therefore `M ↦ M̃` carries K-flat complexes of `R`-modules to
K-flat complexes of `𝒪_{Spec R}`-modules.

## Main definitions

* `DCAG.TildeStalk.specStalkFunctor`: the stalk functor at `x` on `(Spec R).Modules`.
* `DCAG.TildeStalk.specStalkRingHom`: the germ map `R ⟶ 𝒪_{Spec R,x}`.
* `DCAG.TildeStalk.tildeStalkBaseChange`: the functor `M ↦ 𝒪_{Spec R,x} ⊗_R M`.
* `DCAG.TildeStalk.specSkyscraperSectionsIso`: the global sections of a skyscraper at `x` are
  restriction of scalars along `specStalkRingHom`.
* `DCAG.TildeStalk.tildeStalkFunctorIso`, `DCAG.TildeStalk.tildeStalkComplexIso`: the stalk of `M̃`
  is `𝒪_{Spec R,x} ⊗_R M`, for modules and for complexes.

## Main results

* `DCAG.TildeStalk.kFlatComplex_tilde`: the complex of sheaves associated to a K-flat complex of
  modules is K-flat.

## References

* [Stacks Project, Tag 01HR](https://stacks.math.columbia.edu/tag/01HR)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open AlgebraicGeometry.SheafOfModules
open DCAG.RingedSpace

universe u

noncomputable section

namespace DCAG.TildeStalk

variable (R : CommRingCat.{u}) (x : (Spec R).carrier)

/-! ### The stalk functor -/

/-- The stalk functor at `x` on `(Spec R).Modules`. It is
`AlgebraicGeometry.SheafOfModules.stalkFunctor` with the source written as the target of
`AlgebraicGeometry.tilde.functor`. -/
def specStalkFunctor :
    (Spec R).Modules ⥤ ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing (Spec R).toRingedSpace).obj x) :=
  stalkFunctor (structureSheafRing (Spec R).toRingedSpace) x

/-- The stalk functor on `(Spec R).Modules` is additive. -/
instance specStalkFunctor_additive : (specStalkFunctor R x).Additive :=
  stalkFunctor_additive (structureSheafRing (Spec R).toRingedSpace) x

/-! ### Base change along the germ map -/

/-- The germ map `R ⟶ 𝒪_{Spec R,x}`: the inverse of the isomorphism `Γ(Spec R, 𝒪) ≅ R` of
[Stacks, Tag 01HR] followed by the germ at `x`. -/
def specStalkRingHom :
    R →+* ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing (Spec R).toRingedSpace).obj x) :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing (Spec R).toRingedSpace).obj
      ⊤ x trivial).hom.comp (Scheme.ΓSpecIso R).inv.hom

/-- Base change along the germ map, `M ↦ 𝒪_{Spec R,x} ⊗_R M`. -/
def tildeStalkBaseChange :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing (Spec R).toRingedSpace).obj x) :=
  letI := structureStalkCommRing (Spec R).toRingedSpace x
  ModuleCat.extendScalars.{u, u, u} (specStalkRingHom R x)

/-- Base change along the germ map is left adjoint to restriction of scalars along it. -/
def tildeStalkBaseChangeAdjunction :
    tildeStalkBaseChange R x ⊣ ModuleCat.restrictScalars.{u, u, u} (specStalkRingHom R x) :=
  letI := structureStalkCommRing (Spec R).toRingedSpace x
  ModuleCat.extendRestrictScalarsAdj.{u, u, u} (specStalkRingHom R x)

/-- Base change along the germ map is additive. -/
instance tildeStalkBaseChange_additive : (tildeStalkBaseChange R x).Additive :=
  haveI : PreservesColimits (tildeStalkBaseChange R x) :=
    (tildeStalkBaseChangeAdjunction R x).leftAdjoint_preservesColimits
  haveI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tildeStalkBaseChange R x)
  Functor.additive_of_preservesBinaryBiproducts _

/-! ### Global sections of a skyscraper on `Spec R` -/

section Skyscraper

attribute [local instance] AlgebraicGeometry.SheafOfModules.skyscraperModule

/-- The global sections of the skyscraper sheaf at `x` with value `N` are `N`, with scalars
restricted along the germ map. -/
def specSkyscraperSectionsObjIso
    (N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing (Spec R).toRingedSpace).obj x)) :
    moduleSpecΓFunctor.obj (skyscraperObj (structureSheafRing (Spec R).toRingedSpace) x N) ≅
      (ModuleCat.restrictScalars.{u, u, u} (specStalkRingHom R x)).obj N where
  hom := ModuleCat.ofHom
    (X := moduleSpecΓFunctor.obj (skyscraperObj (structureSheafRing (Spec R).toRingedSpace) x N))
    (Y := (ModuleCat.restrictScalars.{u, u, u} (specStalkRingHom R x)).obj N)
    { toFun := fun s ↦ s ⟨trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  inv := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{u, u, u} (specStalkRingHom R x)).obj N)
    (Y := moduleSpecΓFunctor.obj (skyscraperObj (structureSheafRing (Spec R).toRingedSpace) x N))
    { toFun := fun n ↦ fun _ ↦ n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  hom_inv_id := by ext s; funext h; rfl
  inv_hom_id := by ext n; rfl

/-- The global sections of skyscraper sheaves at `x` are restriction of scalars along the germ map,
naturally in the value. -/
def specSkyscraperSectionsIso :
    skyscraperFunctor (structureSheafRing (Spec R).toRingedSpace) x ⋙ moduleSpecΓFunctor ≅
      ModuleCat.restrictScalars.{u, u, u} (specStalkRingHom R x) :=
  NatIso.ofComponents (fun N ↦ specSkyscraperSectionsObjIso R x N) (fun _ ↦ by ext; rfl)

end Skyscraper

/-! ### The stalk of an associated sheaf -/

/-- The functor `M ↦ (M̃)_x` is left adjoint to the global sections of the skyscraper at `x`. -/
def tildeStalkAdjunction :
    tilde.functor R ⋙ specStalkFunctor R x ⊣
      skyscraperFunctor (structureSheafRing (Spec R).toRingedSpace) x ⋙ moduleSpecΓFunctor :=
  (tilde.adjunction (R := R)).comp
    (stalkSkyscraperAdjunction (structureSheafRing (Spec R).toRingedSpace) x)

/-- The stalk of `M̃` at `x` is `𝒪_{Spec R,x} ⊗_R M`, naturally in the module `M`
([Stacks, Tag 01HV]). -/
def tildeStalkFunctorIso :
    tilde.functor R ⋙ specStalkFunctor R x ≅ tildeStalkBaseChange R x :=
  ((tildeStalkAdjunction R x).ofNatIsoRight (specSkyscraperSectionsIso R x)).leftAdjointUniq
    (tildeStalkBaseChangeAdjunction R x)

/-- The stalk complex of `M̃^•` at `x` is the base change of `M^•` along the germ map. -/
def tildeStalkComplexIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    AlgebraicGeometry.SheafOfModules.stalkComplex (Spec R).sheaf x
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((tildeStalkBaseChange R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  (NatIso.mapHomologicalComplex (tildeStalkFunctorIso R x) (ComplexShape.up ℤ)).app K

/-! ### K-flatness -/

/-- For a K-flat complex `M^•` of `R`-modules, the stalk complex of `M̃^•` at every point of `Spec
R` is K-flat. -/
theorem kFlatStalkwise_tilde (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : CochainComplex.KFlat.{u, u} K) :
    AlgebraicGeometry.SheafOfModules.KFlatStalkwise (Spec R).sheaf
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  intro y
  let _ := structureStalkCommRing (Spec R).toRingedSpace y
  exact DCAG.SheafOfModules.KFlatPullback.kFlat_of_stalkIso (Spec R).sheaf y (tildeStalkComplexIso
    R y K).symm
    (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u}
      (specStalkRingHom R y) K hK)

/-- For a K-flat complex `M^•` of `R`-modules, the complex `M̃^•` of `𝒪_{Spec R}`-modules is
K-flat. -/
theorem kFlatComplex_tilde (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : CochainComplex.KFlat.{u, u} K) :
    DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex (Spec R).toRingedSpace
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise (Spec R).toRingedSpace.sheaf _).2
    (kFlatStalkwise_tilde R K hK)

end DCAG.TildeStalk

end

end
