/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.LocallyBijectiveUniqueness
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorSheaf
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfPresheaves
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes

/-!
# The restriction of a tensor product to a slice site

Let `(C, O)` be a ringed site and let `U` be an object of `C`. The restriction of `O`-modules to the
site `C/U` commutes with tensor products of modules and with total tensor products of complexes:
`(M ⊗_O N)|_U ≅ M|_U ⊗_{O|_U} N|_U` and `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)`.

## Main definitions

* `HomologicalComplex₂.TotalMap.mapTotalIsoOfIso`: the isomorphism `G(Tot(K)) ≅ Tot(L)` induced by
  an isomorphism `G(K) ≅ L` of double complexes.
* `AlgebraicGeometry.RingedSite.overSheafificationUnit`: the restriction `P|_U ⟶ (P^#)|_U` of the
  unit of sheafification.
* `AlgebraicGeometry.RingedSite.overTensorUnit`: the unit of sheafification of the presheaf tensor
  product of `M|_U` and `N|_U`.
* `AlgebraicGeometry.RingedSite.sheafTensorOverIso`: the isomorphism for two modules.
* `AlgebraicGeometry.RingedSite.sheafTensorBicomplex`,
  `AlgebraicGeometry.RingedSite.overSheafTensorBicomplex`: the double complexes of the modules
  `A^p ⊗_O B^q` and of the modules `A^p|_U ⊗_{O|_U} B^q|_U`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverIso`: the isomorphism for two complexes.

## Main results

* `AlgebraicGeometry.RingedSite.sheafTensorOverIso_naturality_left`,
  `AlgebraicGeometry.RingedSite.sheafTensorOverIso_naturality_right`: the isomorphism for modules is
  natural in each variable.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules DCAG.SheafOfModules.Tensor DCAG.SheafOfModules.TensorLocalProperties

universe u v w

namespace HomologicalComplex₂.TotalMap

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] (G : C ⥤ D) [G.Additive]
  [∀ n : I₁₂, PreservesColimitsOfShape (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G]
  (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c₁₂]
  {L : HomologicalComplex₂ D c₁ c₂} (hL : L.HasTotal c₁₂) (e : mapBicomplex G K ≅ L)

/-- Let `G` be an additive functor that preserves coproducts. An isomorphism `G(K) ≅ L` of double
complexes induces an isomorphism `G(Tot(K)) ≅ Tot(L)`. -/
def mapTotalIsoOfIso : (G.mapHomologicalComplex c₁₂).obj (K.total c₁₂) ≅ L.total c₁₂ :=
  have : (mapBicomplex G K).HasTotal c₁₂ := hasTotal_of_iso e.symm _
  (totalIso G K).symm ≪≫ total.mapIso e c₁₂

/-- On the summand `L^(i₁, i₂)` the inverse of `mapTotalIsoOfIso` is the composite of
`L^(i₁, i₂) ≅ G(K^(i₁, i₂))` and `G` of the inclusion. -/
lemma ι_mapTotalIsoOfIso_inv (i₁ : I₁) (i₂ : I₂) (n : I₁₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    L.ιTotal c₁₂ i₁ i₂ n h ≫ (mapTotalIsoOfIso G K hL e).inv.f n =
      (e.inv.f i₁).f i₂ ≫ G.map (K.ιTotal c₁₂ i₁ i₂ n h) := by
  have : (mapBicomplex G K).HasTotal c₁₂ := hasTotal_of_iso e.symm _
  change _ ≫ (total.map e.inv c₁₂).f n ≫ totalMapf G K n = _
  rw [← Category.assoc, ιTotal_map, Category.assoc, ι_totalMapf]

end HomologicalComplex₂.TotalMap

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-! ### The unit of sheafification -/

/-- The restriction `P|_U ⟶ (P^#)|_U` to `C/U` of the unit of sheafification. -/
def overSheafificationUnit (P : PresheafOfModules.{w} (ringSheaf X.O).obj) :
    overPresheaf X U P ⟶ (((sheafification X.O).obj P).over U).val :=
  overPresheafMap X U ((sheafificationForgetAdjunction X.O).unit.app P)

/-- The morphism `P|_U ⟶ (P^#)|_U` is locally injective. -/
instance isLocallyInjective_overSheafificationUnit
    (P : PresheafOfModules.{w} (ringSheaf X.O).obj) :
    PresheafOfModules.IsLocallyInjective (X.J.over U) (overSheafificationUnit X U P) :=
  have := UliftTensor.isLocallyInjective_sheafificationForgetAdjunction_unit_app X.O P
  Presheaf.isLocallyInjective_whisker (X.J.over U) X.J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map ((sheafificationForgetAdjunction X.O).unit.app P))

/-- The morphism `P|_U ⟶ (P^#)|_U` is locally surjective. -/
instance isLocallySurjective_overSheafificationUnit
    (P : PresheafOfModules.{w} (ringSheaf X.O).obj) :
    PresheafOfModules.IsLocallySurjective (X.J.over U) (overSheafificationUnit X U P) :=
  have := UliftTensor.isLocallySurjective_sheafificationForgetAdjunction_unit_app X.O P
  Presheaf.isLocallySurjective_whisker (X.J.over U) X.J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map ((sheafificationForgetAdjunction X.O).unit.app P))

/-- The morphism `P|_U ⟶ (P^#)|_U` is natural in `P`. -/
lemma overSheafificationUnit_naturality {P P' : PresheafOfModules.{w} (ringSheaf X.O).obj}
    (p : P ⟶ P') :
    overSheafificationUnit X U P ≫ (((sheafification X.O).map p).over U).val =
      overPresheafMap X U p ≫ overSheafificationUnit X U P' :=
  ((PresheafOfModules.pushforward _).map_comp _ _).symm.trans
    ((congrArg (PresheafOfModules.pushforward _).map
      ((sheafificationForgetAdjunction X.O).unit.naturality p).symm).trans
      ((PresheafOfModules.pushforward _).map_comp _ _))

/-! ### The tensor product of two modules -/

section Tensor

attribute [local implicit_reducible] PresheafOfModules.tensorBifunctor PresheafOfModules.tensorObj

variable [HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The presheaf tensor product `M ⊗ N` of two `O`-modules. -/
abbrev globalTensorPresheaf (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    PresheafOfModules.{w} (ringSheaf X.O).obj :=
  ((PresheafOfModules.tensorBifunctor X.O.obj).obj M.val).obj N.val

/-- The presheaf tensor product `M|_U ⊗ N|_U` on `C/U` of the restrictions of two `O`-modules. -/
abbrev overTensorPresheaf (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    PresheafOfModules.{w} ((ringSheaf X.O).over U).obj :=
  ((PresheafOfModules.tensorBifunctor (X.O.over U).obj).obj (M.over U).val).obj (N.over U).val

/-- The isomorphism `(M ⊗ N)|_U ≅ M|_U ⊗ N|_U` of presheaf tensor products. -/
def overPresheafTensorIso (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    overPresheaf X U (globalTensorPresheaf X M N) ≅ overTensorPresheaf X U M N :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _)

/-- The unit of sheafification `M|_U ⊗ N|_U ⟶ M|_U ⊗_{O|_U} N|_U` on `C/U`. -/
def overTensorUnit (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    overTensorPresheaf X U M N ⟶ SheafOfModules.val (R := (ringSheaf X.O).over U)
      (((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).obj (M.over U)).obj (N.over U)) :=
  (sheafificationForgetAdjunction (X.O.over U)).unit.app (overTensorPresheaf X U M N)

/-- The morphism `overTensorUnit` is locally injective. -/
instance isLocallyInjective_overTensorUnit (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    PresheafOfModules.IsLocallyInjective (X.J.over U) (overTensorUnit X U M N) :=
  UliftTensor.isLocallyInjective_sheafificationForgetAdjunction_unit_app (X.O.over U) _

/-- The morphism `overTensorUnit` is locally surjective. -/
instance isLocallySurjective_overTensorUnit (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    PresheafOfModules.IsLocallySurjective (X.J.over U) (overTensorUnit X U M N) :=
  UliftTensor.isLocallySurjective_sheafificationForgetAdjunction_unit_app (X.O.over U) _

omit [HasWeakSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The morphism `overTensorUnit` is natural. -/
lemma overTensorUnit_naturality {M N M' N' : SheafOfModules.{w} (ringSheaf X.O)}
    (q : overTensorPresheaf X U M N ⟶ overTensorPresheaf X U M' N') :
    overTensorUnit X U M N ≫ ((sheafification (X.O.over U)).map q).val =
      q ≫ overTensorUnit X U M' N' :=
  ((sheafificationForgetAdjunction (X.O.over U)).unit.naturality q).symm

/-- The isomorphism `(M ⊗_O N)|_U ≅ M|_U ⊗_{O|_U} N|_U`. -/
def sheafTensorOverIso (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    (((sheafTensor.{u, v, w, w, w} X.O).obj M).obj N).over U ≅
      ((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).obj (M.over U)).obj (N.over U) :=
  isoOfIsLocallyBijective (R := (ringSheaf X.O).over U)
    (M := ((sheafification X.O).obj (globalTensorPresheaf X M N)).over U)
    (overSheafificationUnit X U (globalTensorPresheaf X M N))
    (overTensorUnit X U M N) (overPresheafTensorIso X U M N)

/-- On presheaf tensor products the inverse of `sheafTensorOverIso` is the inverse of
`overPresheafTensorIso`. -/
lemma overTensorUnit_comp_sheafTensorOverIso_inv (M N : SheafOfModules.{w} (ringSheaf X.O)) :
    overTensorUnit X U M N ≫ (sheafTensorOverIso X U M N).inv.val =
      (overPresheafTensorIso X U M N).inv ≫
        overSheafificationUnit X U (globalTensorPresheaf X M N) :=
  isoOfIsLocallyBijective_hom (R := (ringSheaf X.O).over U)
    (N := ((sheafification X.O).obj (globalTensorPresheaf X M N)).over U) (overTensorUnit X U M N)
    (overSheafificationUnit X U (globalTensorPresheaf X M N)) (overPresheafTensorIso X U M N).symm

/-- The isomorphism `sheafTensorOverIso` is natural for the morphisms induced by two morphisms `p`
and `q` of presheaf tensor products that correspond to each other. -/
private theorem sheafTensorOverIso_naturality_aux
    {M N M' N' : SheafOfModules.{w} (ringSheaf X.O)}
    (p : globalTensorPresheaf X M N ⟶ globalTensorPresheaf X M' N')
    (q : overTensorPresheaf X U M N ⟶ overTensorPresheaf X U M' N')
    (hpq : overPresheafMap X U p ≫ (overPresheafTensorIso X U M' N').hom =
      (overPresheafTensorIso X U M N).hom ≫ q) :
    ((sheafification X.O).map p).over U ≫ (sheafTensorOverIso X U M' N').hom =
      (sheafTensorOverIso X U M N).hom ≫ (sheafification (X.O.over U)).map q :=
  isoOfIsLocallyBijective_naturality (R := (ringSheaf X.O).over U)
    (overSheafificationUnit X U (globalTensorPresheaf X M N)) (overTensorUnit X U M N)
    (overSheafificationUnit X U (globalTensorPresheaf X M' N')) (overTensorUnit X U M' N')
    (overPresheafTensorIso X U M N) (overPresheafTensorIso X U M' N')
    (overSheafificationUnit_naturality X U p) (overTensorUnit_naturality X U q) hpq

attribute [local instance] ringSheafOverSectionsCommRing

/-- The isomorphism `sheafTensorOverIso` is natural in the first variable. -/
lemma sheafTensorOverIso_naturality_left
    {M M' : SheafOfModules.{w} (ringSheaf X.O)} (f : M ⟶ M')
    (N : SheafOfModules.{w} (ringSheaf X.O)) :
    (((sheafTensor.{u, v, w, w, w} X.O).map f).app N).over U ≫ (sheafTensorOverIso X U M' N).hom =
      (sheafTensorOverIso X U M N).hom ≫
        ((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).map (f.over U)).app (N.over U) :=
  sheafTensorOverIso_naturality_aux X U
    (((PresheafOfModules.tensorBifunctor X.O.obj).map f.val).app N.val)
    (((PresheafOfModules.tensorBifunctor (X.O.over U).obj).map (f.over U).val).app
      (N.over U).val)
    (PresheafOfModules.hom_ext fun _ ↦ ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

/-- The isomorphism `sheafTensorOverIso` is natural in the second variable. -/
lemma sheafTensorOverIso_naturality_right
    (M : SheafOfModules.{w} (ringSheaf X.O))
    {N N' : SheafOfModules.{w} (ringSheaf X.O)} (g : N ⟶ N') :
    (((sheafTensor.{u, v, w, w, w} X.O).obj M).map g).over U ≫ (sheafTensorOverIso X U M N').hom =
      (sheafTensorOverIso X U M N).hom ≫
        ((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).obj (M.over U)).map (g.over U) :=
  sheafTensorOverIso_naturality_aux X U
    (((PresheafOfModules.tensorBifunctor X.O.obj).obj M.val).map g.val)
    (((PresheafOfModules.tensorBifunctor (X.O.over U).obj).obj (M.over U).val).map
      (g.over U).val)
    (PresheafOfModules.hom_ext fun _ ↦ ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

end Tensor

/-! ### The total tensor product of two complexes -/

section TensorComplex

attribute [local implicit_reducible] PresheafOfModules.tensorBifunctor PresheafOfModules.tensorObj

variable [HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restriction of `O`-modules to `C/U` preserves coproducts. -/
instance preservesColimitsOfShape_discrete_overFunctor (T : Type) :
    PreservesColimitsOfShape (Discrete T) (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) :=
  have : PreservesColimitsOfSize.{w, w} (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) :=
    pushforward_preservesColimits (J := X.J.over U) (K := X.J)
      (Over.forget U) (𝟙 ((ringSheaf X.O).over U))
  (preservesColimitsOfSize_shrink.{0, w, 0, w}
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U)).preservesColimitsOfShape

variable [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]

/-- The double complex of the modules `A^p ⊗_O B^q`. -/
abbrev sheafTensorBicomplex (A B : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) :
    HomologicalComplex₂ (SheafOfModules.{w} (ringSheaf X.O))
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((sheafTensor.{u, v, w, w, w} X.O).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj A).obj B

variable [(sheafTensor.{max u v, v, w, w, w} (X.O.over U)).Additive]
  [∀ M, ((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).obj M).Additive]
  (A B : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ)

/-- The double complex of the modules `A^p|_U ⊗_{O|_U} B^q|_U` on `C/U`. -/
abbrev overSheafTensorBicomplex :
    HomologicalComplex₂ (SheafOfModules.{w} ((ringSheaf X.O).over U))
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((sheafTensor.{max u v, v, w, w, w} (X.O.over U)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (restrictComplex X A U)).obj
      (restrictComplex X B U)

/-- The isomorphism of double complexes given by the isomorphisms
`(A^p ⊗_O B^q)|_U ≅ A^p|_U ⊗_{O|_U} B^q|_U`. -/
def overSheafTensorBicomplexIso :
    HomologicalComplex₂.TotalMap.mapBicomplex
        (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) (sheafTensorBicomplex X A B) ≅
      overSheafTensorBicomplex X U A B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ sheafTensorOverIso X U (A.X p) (B.X q))
      (fun i j _ ↦ (sheafTensorOverIso_naturality_right X U (A.X p) (B.d i j)).symm))
    (fun i j _ ↦ by
      ext q : 1
      exact (sheafTensorOverIso_naturality_left X U (A.d i j) (B.X q)).symm)

variable [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor.{u, v, w, w, w} X.O) (ComplexShape.up ℤ)]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (ringSheaf (X.O.over U))) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (sheafTensor.{max u v, v, w, w, w} (X.O.over U)) (ComplexShape.up ℤ)]

/-- The isomorphism `Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗_{O|_U} B|_U)`. -/
def tensorComplexOverIso :
    restrictComplex X (((tensorComplex X.O).obj A).obj B) U ≅
      ((tensorComplex (X.O.over U)).obj (restrictComplex X A U)).obj
        (restrictComplex X B U) :=
  letI hL : (overSheafTensorBicomplex X U A B).HasTotal (ComplexShape.up ℤ) :=
    ‹∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (ringSheaf (X.O.over U))) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂
        (sheafTensor.{max u v, v, w, w, w} (X.O.over U)) (ComplexShape.up ℤ)› _ _
  letI e := HomologicalComplex₂.TotalMap.mapTotalIsoOfIso (c₁₂ := ComplexShape.up ℤ)
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) (sheafTensorBicomplex X A B) hL
    (overSheafTensorBicomplexIso X U A B)
  e

end TensorComplex

end AlgebraicGeometry.RingedSite

end
