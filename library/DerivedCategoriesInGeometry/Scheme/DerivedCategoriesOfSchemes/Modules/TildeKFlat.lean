/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TildeKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildePseudoCoherent

/-!
# K-flatness of the sheaf attached to a complex of modules

Let `K` be a K-flat complex of `A`-modules. Then the complex `K̃` of `𝒪_{Spec A}`-modules is K-flat
[Stacks, Tag 08DV]. K-flatness is detected on stalks, and the stalk of `K̃` at `x` is the base
change of `K` to `𝒪_{Spec A, x}`.

## Main definitions

* `AlgebraicGeometry.specCommRingSheaf`: the structure sheaf of `Spec A` as a sheaf on the site of
  opens.
* `AlgebraicGeometry.toSpecStructureStalk`: the ring map `A → 𝒪_{Spec A, x}`.
* `AlgebraicGeometry.tildeStalkIso`, `AlgebraicGeometry.tildeStalkComplexIso`: the stalk of `M̃` at
  `x` is `𝒪_{Spec A, x} ⊗_A M`, for modules and complexes.

## Main results

* `AlgebraicGeometry.isLocalization_specStructureStalk`: `𝒪_{Spec A, x}` is the localization of `A`
  at `x`.
* `AlgebraicGeometry.isBaseChange_tilde_toStalk`: the stalk of `M̃` at `x` is a base change of `M`.
* `AlgebraicGeometry.kFlat_tilde`: `K̃` is K-flat if `K` is.

## Implementation notes

The stalks of sheaves of modules are modules over the stalk in `RingCat`, which is a commutative
ring only through `commRingSpecStructureStalk`. The ring, algebra and module structures on stalks
are local instances, since Mathlib has other forms of them.

## References

* [Stacks Project, Tag 08DV](https://stacks.math.columbia.edu/tag/08DV)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct ChangeOfRings

universe u

noncomputable section

namespace AlgebraicGeometry

/-- The structure sheaf of `Spec A` as a sheaf of commutative rings on the site of opens. -/
def specCommRingSheaf (A : CommRingCat.{u}) :
    CategoryTheory.Sheaf.{u, u, u, u + 1}
      (Opens.grothendieckTopology (Spec.topObj A)) CommRingCat.{u} :=
  (Spec A).sheaf

/-- The category of `𝒪_{Spec A}`-modules, as modules over `specCommRingSheaf A`. It is reducible,
for the instances of `SheafOfModules`. -/
abbrev SpecModules (A : CommRingCat.{u}) :=
  SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (specCommRingSheaf A))

variable {A : CommRingCat.{u}} (x : PrimeSpectrum (A : Type u))

/-- The stalk of the structure sheaf of `Spec A` at `x`, as a stalk in `RingCat`. It is reducible,
for the instances of a stalk. -/
abbrev specStructureStalk : RingCat.{u} :=
  TopCat.Presheaf.stalk (C := RingCat.{u})
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (specCommRingSheaf A)).obj x

/-- The stalk at `x` of `𝒪_{Spec A}`-modules. It is reducible, for the instances of `stalkFunctor`.
-/
abbrev specStalkFunctor :
    SpecModules A ⥤ ModuleCat.{u} (↑(specStructureStalk x) : Type u) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (specCommRingSheaf A)) x

/-- The sheaf `M̃` as an object of `SpecModules A`. It is reducible, for the lemmas on `tilde`. -/
abbrev tildeMod (M : ModuleCat.{u} A) : SpecModules A := AlgebraicGeometry.tilde M

/-- The ring map `A → 𝒪_{Spec A, x}` to the stalk in `RingCat`. -/
def toSpecStructureStalk : (A : Type u) →+* (↑(specStructureStalk x) : Type u) :=
  (SemilinearStalk.commStalkRingEquiv
      (Spec.structureSheaf (A : Type u)).obj x).symm.toRingHom.comp
    (StructureSheaf.toStalk (A : Type u) x).hom

/-- The stalk of the structure sheaf in `RingCat` is a commutative ring. -/
@[instance_reducible]
def commRingSpecStructureStalk : CommRing (↑(specStructureStalk x) : Type u) :=
  DCAG.StalkTensor.commRingStalkRingSheaf (specCommRingSheaf A) x

attribute [local instance] commRingSpecStructureStalk

/-- The stalk `𝒪_{Spec A, x}` is an `A`-algebra by `toSpecStructureStalk`. -/
@[instance_reducible]
def algebraSpecStructureStalk : Algebra (A : Type u) (↑(specStructureStalk x) : Type u) :=
  (toSpecStructureStalk x).toAlgebra

attribute [local instance] algebraSpecStructureStalk

/-- The stalk of `M̃` at `x` is a module over the stalk of the structure sheaf in `RingCat`. -/
@[instance_reducible]
def moduleSpecStructureStalkTildeStalk (M : ModuleCat.{u} A) :
    Module (↑(specStructureStalk x) : Type u)
      ((AlgebraicGeometry.tilde M).presheaf.stalk x : Type u) :=
  (AlgebraicGeometry.SheafOfModules.stalkObj
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (specCommRingSheaf A)) x
    (tildeMod M)).isModule

attribute [local instance] moduleSpecStructureStalkTildeStalk

/-- The value of the stalk functor at `M̃` is a module over the stalk of the structure sheaf in
`RingCat`. -/
@[instance_reducible]
def moduleSpecStructureStalkStalkObj (M : ModuleCat.{u} A) :
    Module (↑(specStructureStalk x) : Type u)
      (((specStalkFunctor x).obj (tildeMod M)) : Type u) :=
  ((specStalkFunctor x).obj (tildeMod M)).isModule

attribute [local instance] moduleSpecStructureStalkStalkObj

/-- The stalk of the structure sheaf in `CommRingCat` is an `A`-algebra. -/
@[instance_reducible]
def algebraCommStructureStalk : Algebra (A : Type u)
    (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
      (Spec.structureSheaf (A : Type u)).obj x)) :=
  StructureSheaf.stalkAlgebra (A : Type u) x

attribute [local instance] algebraCommStructureStalk

/-- The stalk of `M̃` at `x` is a module over the stalk of the structure sheaf in `CommRingCat`. -/
@[instance_reducible]
def moduleCommStructureStalkTildeStalk (M : ModuleCat.{u} A) :
    Module (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
        (Spec.structureSheaf (A : Type u)).obj x))
      ((AlgebraicGeometry.tilde M).presheaf.stalk x : Type u) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (id (AlgebraicGeometry.tilde M).val : PresheafOfModules.{u}
      ((Spec.structureSheaf (A : Type u)).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})) x

attribute [local instance] moduleCommStructureStalkTildeStalk

/-- An element `r : A` acts on the stalk of `M̃` as its image in the stalk ring. -/
theorem toSpecStructureStalk_smul (M : ModuleCat.{u} A) (r : (A : Type u))
    (m : ((AlgebraicGeometry.tilde M).presheaf.stalk x : Type u)) :
    toSpecStructureStalk x r • m = r • m :=
  have h1 : (SemilinearStalk.commStalkRingEquiv (Spec.structureSheaf (A : Type u)).obj x)
      (toSpecStructureStalk x r) • m = toSpecStructureStalk x r • m :=
    SemilinearStalk.comm_smul_eq
      (Spec.structureSheaf (A : Type u)).obj x (AlgebraicGeometry.tilde M).val
      (toSpecStructureStalk x r) m
  have h2 : (SemilinearStalk.commStalkRingEquiv (Spec.structureSheaf (A : Type u)).obj x)
      (toSpecStructureStalk x r) = (StructureSheaf.toStalk (A : Type u) x).hom r :=
    RingEquiv.apply_symm_apply _ _
  h1.symm.trans ((congrArg (fun s ↦ s • m) h2).trans rfl)

/-- The unit of the stalk ring acts as the identity on the stalk of `M̃`. -/
theorem one_smul_tildeStalk (M : ModuleCat.{u} A)
    (y : ((AlgebraicGeometry.tilde M).presheaf.stalk x : Type u)) :
    (1 : (↑(specStructureStalk x) : Type u)) • y = y :=
  (congrArg (fun s ↦ s • y) (toSpecStructureStalk x).map_one.symm).trans
    ((toSpecStructureStalk_smul x M 1 y).trans (one_smul _ _))

/-- The action of `A` on the stalk of `M̃` is the restriction of the action of the stalk ring. -/
instance isScalarTower_specStructureStalk (M : ModuleCat.{u} A) :
    IsScalarTower (A : Type u) (↑(specStructureStalk x) : Type u)
      ((AlgebraicGeometry.tilde M).presheaf.stalk x : Type u) :=
  IsScalarTower.of_algebraMap_smul (fun r m ↦ toSpecStructureStalk_smul x M r m)

/-- The stalks of the structure sheaf in `RingCat` and in `CommRingCat` are isomorphic `A`-algebras.
-/
def specStalkAlgEquiv : (↑(specStructureStalk x) : Type u) ≃ₐ[(A : Type u)]
    ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
      (Spec.structureSheaf (A : Type u)).obj x) :=
  { SemilinearStalk.commStalkRingEquiv (Spec.structureSheaf (A : Type u)).obj x with
    commutes' := fun _ ↦ RingEquiv.apply_symm_apply _ _ }

/-- The stalk of the structure sheaf at `x` in `RingCat` is the localization of `A` at `x`. -/
instance isLocalization_specStructureStalk :
    IsLocalization.AtPrime (↑(specStructureStalk x) : Type u) x.asIdeal :=
  have : IsLocalization.AtPrime (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
      (Spec.structureSheaf (A : Type u)).obj x)) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (A : Type u) x
  IsLocalization.isLocalization_of_algEquiv _ (specStalkAlgEquiv x).symm

/-- The stalk of `M̃` at `x` is the base change of `M` along `A → 𝒪_{Spec A, x}`. -/
theorem isBaseChange_tilde_toStalk (M : ModuleCat.{u} A) :
    IsBaseChange (↑(specStructureStalk x) : Type u)
      (AlgebraicGeometry.tilde.toStalk M x).hom :=
  IsLocalizedModule.isBaseChange x.asIdeal.primeCompl (↑(specStructureStalk x) : Type u)
    (AlgebraicGeometry.tilde.toStalk M x).hom

/-- The stalk of `M̃` at `x` is `𝒪_{Spec A, x} ⊗_A M`. -/
def tildeStalkIso (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars.{u, u, u} (toSpecStructureStalk x)).obj M ≅
      (specStalkFunctor x).obj (tildeMod M) :=
  (isBaseChange_tilde_toStalk x M).equiv.toModuleIso

/-- The isomorphism `tildeStalkIso` is the equivalence of `isBaseChange_tilde_toStalk`. -/
theorem tildeStalkIso_hom_apply (M : ModuleCat.{u} A)
    (y : ((ModuleCat.extendScalars.{u, u, u} (toSpecStructureStalk x)).obj M : Type u)) :
    ((tildeStalkIso x M).hom).hom y = (isBaseChange_tilde_toStalk x M).equiv y :=
  rfl

/-- The isomorphism `tildeStalkIso` is natural in `M`. -/
theorem tildeStalkIso_naturality {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (ModuleCat.extendScalars.{u, u, u} (toSpecStructureStalk x)).map g ≫
        (tildeStalkIso x N).hom =
      (tildeStalkIso x M).hom ≫
        (specStalkFunctor x).map ((AlgebraicGeometry.tilde.functor A).map g) := by
  have key (P : ModuleCat.{u} A) (m : P) :
      (tildeStalkIso x P).hom.hom ((1 : specStructureStalk x) ⊗ₜ[A] m) =
        (AlgebraicGeometry.tilde.toStalk P x).hom m :=
    ((tildeStalkIso_hom_apply x P _).trans
      ((isBaseChange_tilde_toStalk x P).equiv_tmul 1 m)).trans (one_smul_tildeStalk x P _)
  refine ModuleCat.ExtendScalars.hom_ext (fun m ↦ (key N (g.hom m)).trans ?_)
  exact ((AlgebraicGeometry.tilde.toStalk_map g x
      ((AlgebraicGeometry.tilde.toStalk M x).hom m)).trans
    (IsLocalizedModule.map_apply x.asIdeal.primeCompl (AlgebraicGeometry.tilde.toStalk M x).hom
      (AlgebraicGeometry.tilde.toStalk N x).hom g.hom m)).symm.trans
    (congrArg (fun y ↦ (ConcreteCategory.hom ((specStalkFunctor x).map
      ((AlgebraicGeometry.tilde.functor A).map g))) y) (key M m).symm)

/-- The tensor product of `𝒪_{Spec A}`-modules is additive in the first variable. -/
instance specSheafTensor_additive (A : CommRingCat.{u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u} (specCommRingSheaf A)

/-- The tensor product of `𝒪_{Spec A}`-modules is additive in the second variable. -/
instance specSheafTensor_obj_additive (A : CommRingCat.{u}) (M : SpecModules A) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).obj
      M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u} (specCommRingSheaf A) M

/-- Two complexes of `𝒪_{Spec A}`-modules have a total tensor product. -/
instance hasMapBifunctor_specSheafTensor (A : CommRingCat.{u})
    (K₁ K₂ : CochainComplex (SpecModules A) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (specCommRingSheaf A))
      (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u, u, u} (specCommRingSheaf A) K₁ K₂

/-- The complex `K̃` as a complex in `SpecModules A`. It is reducible, for the lemmas on
`DCAG.AffineTilde.tildeComplex`. -/
abbrev tildeComplexMod (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (SpecModules A) ℤ :=
  DCAG.AffineTilde.tildeComplex K

/-- The stalk of the complex `K̃` at `x` is the base change of `K` along `A → 𝒪_{Spec A, x}`. -/
def tildeStalkComplexIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (CochainComplex.extendScalarsLarge.{u, u, u} (toSpecStructureStalk x)).obj K ≅
      AlgebraicGeometry.SheafOfModules.stalkComplex (specCommRingSheaf A) x
        (tildeComplexMod K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ tildeStalkIso x (K.X n))
    (fun i j _ ↦ (tildeStalkIso_naturality x (K.d i j)).symm)

/-- If `K` is a K-flat complex of `A`-modules, then `K̃` is a K-flat complex of
`𝒪_{Spec A}`-modules. -/
@[stacks 08DV]
theorem kFlat_tilde (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (hK : CochainComplex.KFlat.{u, u} K) :
    DCAG.SheafOfModules.IsKFlat (specCommRingSheaf A) (tildeComplexMod K) := by
  refine (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise
    (specCommRingSheaf A) (tildeComplexMod K)).2 fun y ↦ ?_
  exact CochainComplex.KFlat.of_iso (tildeStalkComplexIso y K)
    (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars (toSpecStructureStalk y) K hK)

end AlgebraicGeometry

end

end
