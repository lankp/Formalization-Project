/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExtensionByZeroTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.MapBifunctorNatIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import Preliminaries.Tags.StacksAttribute


/-!
# Extension by zero and the derived tensor product

Let `(C, O)` be a ringed site, `U` an object of `C` and `j_! : Mod(O_U) ⥤ Mod(O)` extension by
zero from the localized site `C/U`, the left adjoint of restriction. For `L` in `D(O_U)` and `K`
in `D(O)`,

`j_!L ⊗^L_O K = j_!(L ⊗^L_{O_U} K|_U)`.

To see this, represent `L` by a complex of `O_U`-modules and `K` by a K-flat complex of `O`-modules,
and use the isomorphism `j_!G ⊗_O F ≅ j_!(G ⊗_{O_U} F|_U)` of modules in each bidegree.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.kFlatModel` is a K-flat complex representing a given object
  of `D(O)`, with `kFlatModelIso` the isomorphism and `kFlatModel_kFlat` its K-flatness.
* `DCAG.DerivedTensor.ExtensionByZero.tensorOfExtension` and `extensionOfTensor` are the two
  bifunctors `Mod(O_U) ⥤ Mod(O) ⥤ Mod(O)` sending `(G, F)` to `j_!G ⊗_O F` and to
  `j_!(G ⊗_{O_U} F|_U)`.

## Main results

* `DCAG.DerivedTensor.ExtensionByZero.tensorOfExtensionIso` is the isomorphism of these bifunctors.
* `DCAG.DerivedTensor.ExtensionByZero.tensorComplexExtensionIso` is the same identification
  for total tensor complexes, `Tot(j_!P ⊗_O Q) ≅ j_!(Tot(P ⊗_{O_U} Q|_U))`.
* `DCAG.DerivedTensor.ExtensionByZero.kFlat_restrictionComplex`: the restriction `K|_U` of a K-flat
  complex `K` of `O`-modules is a K-flat complex of `O_U`-modules.
* `DCAG.DerivedTensor.ExtensionByZero.derivedTensorOfKFlatModels` is the isomorphism of the derived
  categories for objects presented by a K-flat complex on each side.
* `DCAG.DerivedTensor.ExtensionByZero.derivedTensorExtensionIso` is the isomorphism in general.

## Implementation notes

The isomorphism `F ⊗_O j_!G ≅ j_!(F|_U ⊗_{O_U} G)` of the library has the extension by zero on the
right. It is moved to the left by the symmetry of the tensor product of sheaves of modules, before
any total complex is formed, so that no signs occur.

`K|_U` is K-flat since, for an acyclic complex `G` of `O_U`-modules, `j_!` of the total complex of
`G` and `K|_U` is that of `j_!G` and `K`, which is acyclic, and `j_!` reflects exactness.

The sheaf of rings of the localized site is written as `DCAG.SheafOfModules.Tensor.ringSheaf
(X.O.over U)`, as in the derived tensor product. `extension` and `restriction` state the two
functors in this form.

## References

* [Stacks Project, Tag 0GL1](https://stacks.math.columbia.edu/tag/0GL1)
* [Stacks Project, Tag 0E8K](https://stacks.math.columbia.edu/tag/0E8K), K-flatness of the
  restriction.
* [Stacks Project, Tag 0E8I](https://stacks.math.columbia.edu/tag/0E8I), extension by zero and
  the underived tensor product.
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ), exactness of extension
  by zero.
* [Stacks Project, Tag 0E8G](https://stacks.math.columbia.edu/tag/0E8G), extension by zero
  reflects exactness.
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS), existence of K-flat
  resolutions.
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU), the derived tensor
  product.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.ExtensionByZero
open DCAG.SheafOfModules.Tensor (sheafTensor tensorComplex sheafTensorBraiding)
open DCAG.DerivedTensor.RingedSite (Modules)

universe d u

namespace DCAG.DerivedTensor.RingedSite

/-! ### K-flat representatives of objects of the derived category -/

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{_, _, _, u, u} R).Additive] [∀ M, ((sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor R) (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d} (Modules R)]

/-- A K-flat complex of `O`-modules representing a given object of `D(O)`: a K-flat resolution
([Stacks, Tag 06YS]) of any complex representing it. -/
def kFlatModel (M : DerivedCategory (Modules R)) : CochainComplex (Modules R) ℤ :=
  (exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage M)).choose

/-- The quasi-isomorphism from `kFlatModel R M` to the chosen representative of `M`. -/
def kFlatModelHom (M : DerivedCategory (Modules R)) :
    kFlatModel R M ⟶ DerivedCategory.Q.objPreimage M :=
  (exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage M)).choose_spec.choose

/-- `kFlatModel R M` is K-flat. -/
theorem kFlatModel_kFlat (M : DerivedCategory (Modules R)) :
    DCAG.SheafOfModules.KFlat R (kFlatModel R M) :=
  (exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage M)).choose_spec.choose_spec.1

/-- `kFlatModelHom R M` is a quasi-isomorphism. -/
instance quasiIso_kFlatModelHom (M : DerivedCategory (Modules R)) :
    QuasiIso (kFlatModelHom R M) :=
  (exists_kFlat_quasiIso R (DerivedCategory.Q.objPreimage M)).choose_spec.choose_spec.2

/-- `kFlatModel R M` represents `M`: a K-flat resolution is a quasi-isomorphism, hence an
isomorphism in `D(O)`. -/
def kFlatModelIso (M : DerivedCategory (Modules R)) :
    DerivedCategory.Q.obj (kFlatModel R M) ≅ M :=
  asIso (DerivedCategory.Q.map (kFlatModelHom R M)) ≪≫ DerivedCategory.Q.objObjPreimageIso M

end DCAG.DerivedTensor.RingedSite

namespace DCAG.DerivedTensor.ExtensionByZero

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### Extension by zero and restriction, at the spelling the derived tensor product uses -/

/-- Restriction `F ↦ F|_U` of sheaves of modules to the localized site `C/U`. -/
abbrev restriction : Modules X.O ⥤ Modules (X.O.over U) :=
  SheafOfModules.overFunctor (SheafOfModules.Tensor.ringSheaf X.O) U

/-- Restriction to `C/U` is additive. -/
instance additive_restriction : (restriction X U).Additive where map_add := rfl

/-- Extension by zero `j_!` from the localized site `C/U`, the left adjoint of restriction. -/
abbrev extension : Modules (X.O.over U) ⥤ Modules X.O := extensionByZeroFunctor X U

/-- Extension by zero from `C/U` is additive. -/
instance additive_extension : (extension X U).Additive :=
  letI : (SheafOfModules.overFunctor (SheafOfModules.Tensor.ringSheaf X.O) U).Additive := ⟨rfl⟩
  (extensionByZeroAdjunction X U).left_adjoint_additive

/-- Extension by zero preserves all colimits, being a left adjoint. This is what makes it
commute with the coproducts a total complex is assembled from. -/
instance preservesColimits_extension : PreservesColimitsOfSize.{0, 0} (extension X U) :=
  (extensionByZeroAdjunction X U).leftAdjoint_preservesColimits

/-- Restriction to `C/U` preserves finite limits. -/
instance preservesFiniteLimits_restriction : PreservesFiniteLimits (restriction X U) :=
  inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U))

/-- Restriction to `C/U` preserves finite colimits. -/
instance preservesFiniteColimits_restriction : PreservesFiniteColimits (restriction X U) :=
  inferInstanceAs (PreservesFiniteColimits
    (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U))

/-- Extension by zero is left exact; it is in fact exact ([Stacks, Tag 03DJ]). -/
instance preservesFiniteLimits_extension : PreservesFiniteLimits (extension X U) :=
  letI := DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))))

/-! ### Extension by zero and the tensor product of modules -/

/-- `G ↦ (F ↦ j_!G ⊗_O F)`: extension by zero from `C/U`, followed by tensoring on the left
with it. -/
abbrev tensorOfExtension : Modules (X.O.over U) ⥤ Modules X.O ⥤ Modules X.O :=
  extension X U ⋙ sheafTensor X.O

/-- `G ↦ (F ↦ j_!(G ⊗_{O_U} F|_U))`: tensoring on the left with `G` over the localized site,
applied to the restriction of the second variable, followed by extension by zero. -/
abbrev extensionOfTensor : Modules (X.O.over U) ⥤ Modules X.O ⥤ Modules X.O :=
  sheafTensor (X.O.over U) ⋙
    (Functor.whiskeringLeft _ _ _).obj (restriction X U) ⋙
      (Functor.whiskeringRight _ _ _).obj (extension X U)

/-- **Extension by zero and the tensor product of modules** ([Stacks, Tag 0E8I]):
`j_!G ⊗_O F ≅ j_!(G ⊗_{O_U} F|_U)`, naturally in `G` and in `F`. It is composed of the symmetry of
`⊗_O`, the isomorphism `F ⊗_O j_!G ≅ j_!(F|_U ⊗_{O_U} G)` and the symmetry of `⊗_{O_U}`. -/
def tensorOfExtensionIso : tensorOfExtension X U ≅ extensionOfTensor X U :=
  Functor.isoWhiskerLeft (extensionByZeroFunctor X U) (sheafTensorBraiding X.O) ≪≫
    (flipFunctor _ _ _).mapIso (extensionTensorBifunctorIso X U) ≪≫
    (flipFunctor _ _ _).mapIso (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (restriction X U) (sheafTensorBraiding (X.O.over U)))
      ((Functor.whiskeringRight _ _ _).obj (extensionByZeroFunctor X U)))

/-! ### The identification of total tensor complexes -/

variable
  [(sheafTensor X.O).Additive]
  [∀ M, ((sheafTensor X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]
  [(sheafTensor (X.O.over U)).Additive]
  [∀ M, ((sheafTensor (X.O.over U)).obj M).Additive]
  [∀ (K L : CochainComplex (Modules (X.O.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor (X.O.over U)) (ComplexShape.up ℤ)]

/-- For each `G`, the functor `F ↦ j_!G ⊗_O F` is additive. -/
instance additive_tensorOfExtension_obj (M : Modules (X.O.over U)) :
    ((tensorOfExtension X U).obj M).Additive :=
  inferInstanceAs ((sheafTensor X.O).obj ((extension X U).obj M)).Additive

/-- For each `G`, the functor `F ↦ j_!(G ⊗_{O_U} F|_U)` is additive. -/
instance additive_extensionOfTensor_obj (M : Modules (X.O.over U)) :
    ((extensionOfTensor X U).obj M).Additive :=
  inferInstanceAs
    (restriction X U ⋙ (sheafTensor (X.O.over U)).obj M ⋙ extension X U).Additive

/-- `j_!` on cochain complexes of `O_U`-modules. -/
abbrev extensionComplex := (extension X U).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Restriction to `C/U` on cochain complexes of `O`-modules. -/
abbrev restrictionComplex := (restriction X U).mapHomologicalComplex (ComplexShape.up ℤ)

/-- **Extension by zero and total tensor complexes:** `Tot(j_!P ⊗_O Q) ≅ j_!(Tot(P ⊗_{O_U} Q|_U))`.
The two bicomplexes are identified termwise by `tensorOfExtensionIso`, and extension by zero
commutes with the coproducts forming the total complex because it is a left adjoint. -/
def tensorComplexExtensionIso (P : CochainComplex (Modules (X.O.over U)) ℤ)
    (Q : CochainComplex (Modules X.O) ℤ) :
    ((tensorComplex X.O).obj ((extensionComplex X U).obj P)).obj Q ≅
      (extensionComplex X U).obj
        (((tensorComplex (X.O.over U)).obj P).obj ((restrictionComplex X U).obj Q)) :=
  HomologicalComplex.mapBifunctorNatIso P Q (ComplexShape.up ℤ) (tensorOfExtensionIso X U) ≪≫
    HomologicalComplex₂.TotalMap.totalIso (c₁₂ := ComplexShape.up ℤ) (extension X U)
      ((((sheafTensor (X.O.over U)).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj P).obj ((restrictionComplex X U).obj Q))

/-! ### K-flatness of the restriction -/

/-- **The restriction of a K-flat complex is K-flat.** Let `(C, O)` be a ringed site and let `U` be
an object of `C`. If `K` is a K-flat complex of `O`-modules, then `K|_U` is a K-flat complex of
`O_U`-modules.

Let `G` be an acyclic complex of `O_U`-modules. Extension by zero is exact, so `j_!G` is acyclic,
and the K-flatness of `K` then makes `Tot(j_!G ⊗_O K)` acyclic. That complex is
`j_!(Tot(G ⊗_{O_U} K|_U))` by `tensorComplexExtensionIso`, and extension by zero reflects exactness,
so `Tot(G ⊗_{O_U} K|_U)` is acyclic as well. -/
@[stacks 0E8K]
theorem kFlat_restrictionComplex (Q : CochainComplex (Modules X.O) ℤ)
    (hQ : DCAG.SheafOfModules.KFlat X.O Q) :
    DCAG.SheafOfModules.KFlat (X.O.over U) ((restrictionComplex X U).obj Q) := by
  intro P hP
  have hext : ((extensionComplex X U).obj
      (((tensorComplex (X.O.over U)).obj P).obj ((restrictionComplex X U).obj Q))).Acyclic :=
    fun n => (hQ _ (HomologicalComplex.Acyclic.map (extension X U) hP) n).of_iso
      (tensorComplexExtensionIso X U P Q)
  intro n
  rw [HomologicalComplex.exactAt_iff]
  refine (DCAG.Sites.ExtensionByZero.extensionByZero_exact_iff X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U _).mp ?_
  exact (HomologicalComplex.exactAt_iff _ n).mp (hext n)

/-! ### The derived statement -/

variable [HasDerivedCategory.{d} (Modules X.O)]
  [HasDerivedCategory.{d} (Modules (X.O.over U))]

/-- The canonical derived tensor product of `O`-modules ([Stacks, Tag 06YU]). -/
abbrev baseDerivedTensor := RingedSite.canonicalDerivedTensorProduct X.O

/-- The canonical derived tensor product of `O_U`-modules. -/
abbrev sliceDerivedTensor := RingedSite.canonicalDerivedTensorProduct (X.O.over U)

/-- **Extension by zero and the derived tensor product of K-flat complexes:** for `P` a K-flat
complex of `O_U`-modules and `Q` a K-flat complex of `O`-modules,
`j_!P ⊗^L_O Q = j_!(P ⊗^L_{O_U} Q|_U)`. A K-flat right factor computes the derived tensor product on
`C`, a K-flat left factor computes it on `C/U`, and the two ordinary total complexes are identified
by `tensorComplexExtensionIso`. -/
def derivedTensorOfKFlat (P : CochainComplex (Modules (X.O.over U)) ℤ)
    (Q : CochainComplex (Modules X.O) ℤ)
    (hP : DCAG.SheafOfModules.KFlat (X.O.over U) P)
    (hQ : DCAG.SheafOfModules.KFlat X.O Q) :
    ((baseDerivedTensor X).tensor.obj
          (DerivedCategory.Q.obj ((extensionComplex X U).obj P))).obj
        (DerivedCategory.Q.obj Q) ≅
      (extension X U).mapDerivedCategory.obj
        (((sliceDerivedTensor X U).tensor.obj (DerivedCategory.Q.obj P)).obj
          (DerivedCategory.Q.obj ((restrictionComplex X U).obj Q))) :=
  (baseDerivedTensor X).comparisonRight ((extensionComplex X U).obj P) Q hQ ≪≫
    DerivedCategory.Q.mapIso (tensorComplexExtensionIso X U P Q) ≪≫
    ((extension X U).mapDerivedCategoryFactors.app
      (((tensorComplex (X.O.over U)).obj P).obj ((restrictionComplex X U).obj Q))).symm ≪≫
    (extension X U).mapDerivedCategory.mapIso
      ((sliceDerivedTensor X U).comparisonLeft P ((restrictionComplex X U).obj Q) hP).symm

/-- The isomorphism `j_!L ⊗^L_O K = j_!(L ⊗^L_{O_U} K|_U)` for objects `L` and `K` that are
represented by K-flat complexes: `derivedTensorOfKFlat` transported along the two representations.
-/
def derivedTensorOfKFlatModels
    (P : CochainComplex (Modules (X.O.over U)) ℤ) (Q : CochainComplex (Modules X.O) ℤ)
    (hP : DCAG.SheafOfModules.KFlat (X.O.over U) P)
    (hQ : DCAG.SheafOfModules.KFlat X.O Q)
    {L : DerivedCategory (Modules (X.O.over U))} (eL : DerivedCategory.Q.obj P ≅ L)
    {K : DerivedCategory (Modules X.O)} (eK : DerivedCategory.Q.obj Q ≅ K) :
    ((baseDerivedTensor X).tensor.obj ((extension X U).mapDerivedCategory.obj L)).obj K ≅
      (extension X U).mapDerivedCategory.obj
        (((sliceDerivedTensor X U).tensor.obj L).obj
          ((restriction X U).mapDerivedCategory.obj K)) :=
  ((baseDerivedTensor X).tensor.obj
      ((extension X U).mapDerivedCategory.obj L)).mapIso eK.symm ≪≫
    ((baseDerivedTensor X).tensor.mapIso
      ((extension X U).mapDerivedCategory.mapIso eL.symm ≪≫
        (extension X U).mapDerivedCategoryFactors.app P)).app (DerivedCategory.Q.obj Q) ≪≫
    derivedTensorOfKFlat X U P Q hP hQ ≪≫
    (extension X U).mapDerivedCategory.mapIso
      (((sliceDerivedTensor X U).tensor.obj (DerivedCategory.Q.obj P)).mapIso
          (((restriction X U).mapDerivedCategoryFactors.app Q).symm ≪≫
            (restriction X U).mapDerivedCategory.mapIso eK) ≪≫
        ((sliceDerivedTensor X U).tensor.mapIso eL).app
          ((restriction X U).mapDerivedCategory.obj K))

/-- **Extension by zero and the derived tensor product.** Let `(C, O)` be a ringed site, `U` an
object of `C` and `j_!` extension by zero from the localized site `C/U`. For `L` in `D(O_U)` and `K`
in `D(O)`,

`j_!L ⊗^L_O K = j_!(L ⊗^L_{O_U} K|_U)`. -/
@[stacks 0GL1]
def derivedTensorExtensionIso (L : DerivedCategory (Modules (X.O.over U)))
    (K : DerivedCategory (Modules X.O)) :
    ((baseDerivedTensor X).tensor.obj ((extension X U).mapDerivedCategory.obj L)).obj K ≅
      (extension X U).mapDerivedCategory.obj
        (((sliceDerivedTensor X U).tensor.obj L).obj
          ((restriction X U).mapDerivedCategory.obj K)) :=
  derivedTensorOfKFlatModels X U
    (RingedSite.kFlatModel (X.O.over U) L) (RingedSite.kFlatModel X.O K)
    (RingedSite.kFlatModel_kFlat (X.O.over U) L) (RingedSite.kFlatModel_kFlat X.O K)
    (RingedSite.kFlatModelIso (X.O.over U) L) (RingedSite.kFlatModelIso X.O K)

end DCAG.DerivedTensor.ExtensionByZero

end
