/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/
CanonicalDerivedTensorComparisonGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/ComparisonWithTheDerivedTensorProduct.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorConstraintsGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/
InterfaceDerivedTensorComparisonGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/
KFlatComplexesInTheDerivedCategoryGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on K-flat complexes
of six files, once for sites with objects in any universe; the monoidal functor on K-flat complexes
is that of the general construction; shorter proofs and docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatDerivedBifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided

/-!
# K-flat complexes and the derived tensor product of a ringed site

Let `(C, O)` be a ringed site.  The derived category `D(O)` is the localization of the K-flat
complexes at the quasi-isomorphisms.  So a bifunctor on `D(O)` with natural isomorphisms
`T(K, L) ≅ Tot(K ⊗_O L)` for K-flat complexes is the derived tensor product.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.kFlatComplexQMonoidal`,
  `DCAG.SheafOfModules.DerivedMonoidal.kFlatComplexQLaxBraided`: the functor from the K-flat
  complexes to `D(O)` is monoidal and commutes with the braidings.
* `DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorIsoOfComparison`: a bifunctor with such
  isomorphisms is the derived tensor product.
* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorBifunctorIso`: the tensor product of `D(O)` is
  the derived functor of `- ⊗_O -`.

## Main results

* `DCAG.SheafOfModules.DerivedMonoidal.kFlatComplexQ_isLocalization`: the localization.
* `DCAG.SheafOfModules.DerivedMonoidal.kFlatComparison_associator`,
  `DCAG.SheafOfModules.DerivedMonoidal.kFlatComparison_braiding`: on K-flat complexes the associator
  and the braiding of `D(O)` are those of complexes.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d c u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

attribute [local instance] monoidalCategoryMod symmetricCategoryMod monoidalPreadditiveMod
  monoidalComplexes

/-! ### The localization of the K-flat complexes -/

/-- `D(O)` is the localization of the K-flat objects of `K(O)` at the quasi-isomorphisms. -/
theorem kFlatQ_isLocalization :
    (kFlatQ (curriedTensor (Mod R))).IsLocalization (kFlatQuasiIso (curriedTensor (Mod R))) :=
  CochainComplex.KFlatBifunctor.kFlatQ_isLocalization _ (exists_kFlat_resolution R)

/-- `D(O)` is the localization at the quasi-isomorphisms of the objects of `K(O)` that are K-flat as
left factors. -/
theorem kFlatQLeft_isLocalization :
    (kFlatQLeft (curriedTensor (Mod R))).IsLocalization
      (kFlatQuasiIsoLeft (curriedTensor (Mod R))) :=
  CochainComplex.KFlatBifunctor.kFlatQLeft_isLocalization _
    (CochainComplex.KFlatMonoidal.exists_kFlatLeft_quasiIso (Mod R) (exists_kFlat_resolution R))

attribute [local instance] kFlatQ_isLocalization kFlatQLeft_isLocalization

/-- The K-flat complexes of `O`-modules. -/
abbrev KFlatComplexes : ObjectProperty (Complexes R) :=
  kFlatComplexes (curriedTensor (Mod R))

/-- The functor from the K-flat complexes of `O`-modules to `D(O)`. -/
abbrev kFlatComplexQ : (KFlatComplexes R).FullSubcategory ⥤ DerivedModules R :=
  CochainComplex.KFlatBifunctor.kFlatComplexQ (curriedTensor (Mod R))

/-- The quasi-isomorphisms of K-flat complexes of `O`-modules. -/
abbrev kFlatComplexQuasiIso : MorphismProperty (KFlatComplexes R).FullSubcategory :=
  CochainComplex.KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor (Mod R))

/-- `D(O)` is the localization of the K-flat complexes of `O`-modules at the quasi-isomorphisms. -/
instance kFlatComplexQ_isLocalization :
    (kFlatComplexQ R).IsLocalization (kFlatComplexQuasiIso R) :=
  inferInstance

/-! ### The monoidal functor from the K-flat complexes -/

attribute [local instance] derivedMonoidal derivedSymmetric

/-- The functor from the K-flat complexes of `O`-modules to `D(O)` is monoidal. -/
@[instance_reducible]
def kFlatComplexQMonoidal : (kFlatComplexQ R).Monoidal :=
  CochainComplex.KFlatMonoidal.kFlatQRestrictionMonoidal (Mod R) (exists_kFlat_resolution R)

attribute [local instance] kFlatComplexQMonoidal

/-- The functor from the K-flat complexes of `O`-modules to `D(O)` commutes with the braidings. -/
@[instance_reducible]
def kFlatComplexQLaxBraided : (kFlatComplexQ R).LaxBraided :=
  CochainComplex.KFlatMonoidal.kFlatQRestrictionLaxBraided (Mod R) (exists_kFlat_resolution R)

attribute [local instance] kFlatComplexQLaxBraided

/-- For K-flat complexes the tensor product of `D(O)` is the total complex of `- ⊗_O -`. -/
abbrev kFlatComparison {K L : Complexes R} (hK : KFlat R K) (hL : KFlat R L) :
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (K ⊗ L) :=
  Functor.Monoidal.μIso (kFlatComplexQ R) ⟨K, hK⟩ ⟨L, hL⟩

/-- On K-flat complexes the braiding of `D(O)` is the symmetry of complexes, with the Koszul
signs. -/
theorem kFlatComparison_braiding {K L : Complexes R} (hK : KFlat R K) (hL : KFlat R L) :
    (β_ (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)).hom ≫ (kFlatComparison R hL hK).hom =
      (kFlatComparison R hK hL).hom ≫ DerivedCategory.Q.map (β_ K L).hom :=
  (Functor.LaxBraided.braided (F := kFlatComplexQ R) ⟨K, hK⟩ ⟨L, hL⟩).symm

/-- On K-flat complexes the associator of `D(O)` is the associator of complexes. -/
theorem kFlatComparison_associator {K L M : Complexes R} (hK : KFlat R K) (hL : KFlat R L)
    (hM : KFlat R M) :
    (kFlatComparison R hK hL).hom ▷ DerivedCategory.Q.obj M ≫
        (kFlatComparison R (CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hK hL) hM).hom ≫
        DerivedCategory.Q.map (α_ K L M).hom =
      (α_ (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M)).hom ≫
        DerivedCategory.Q.obj K ◁ (kFlatComparison R hL hM).hom ≫
        (kFlatComparison R hK (CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hL hM)).hom :=
  Functor.LaxMonoidal.associativity (kFlatComplexQ R) ⟨K, hK⟩ ⟨L, hL⟩ ⟨M, hM⟩

/-! ### Bifunctors that agree with the tensor product on K-flat complexes -/

/-- The bifunctor `(K, L) ↦ Tot(K ⊗_O L)` from the K-flat complexes of `O`-modules to `D(O)`. -/
abbrev kFlatTensorSource :
    (KFlatComplexes R).FullSubcategory ⥤ (KFlatComplexes R).FullSubcategory ⥤ DerivedModules R :=
  (((Functor.whiskeringLeft₂ (DerivedModules R)).obj (KFlatComplexes R).ι).obj
      (KFlatComplexes R).ι).obj
    (curriedTensor (Complexes R) ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)

/-- The derived functor of `- ⊗_O -` extends `(K, L) ↦ Tot(K ⊗_O L)` from the K-flat complexes to
`D(O)`. -/
@[instance_reducible]
def derivedBifunctorLifting :
    Localization.Lifting₂ (kFlatComplexQ R) (kFlatComplexQ R) (kFlatComplexQuasiIso R)
      (kFlatComplexQuasiIso R) (kFlatTensorSource R)
      (derivedBifunctor (curriedTensor (Mod R))) where
  iso := NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun Y ↦ comparisonRight (curriedTensor (Mod R)) X.1 Y.1 Y.2)
      (fun g ↦ comparisonRight_naturality_right (curriedTensor (Mod R)) _ g.hom _ _))
    (fun f ↦ by ext Y; exact comparisonRight_naturality_left (curriedTensor (Mod R)) f.hom _ _)

section

variable (T : DerivedModules R ⥤ DerivedModules R ⥤ DerivedModules R)
  (e : ∀ K L : Complexes R, KFlat R K → KFlat R L →
    ((T.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L)))
  (he : ∀ {K K' L L' : Complexes R} (f : K ⟶ K') (g : L ⟶ L') (hK : KFlat R K) (hK' : KFlat R K')
    (hL : KFlat R L) (hL' : KFlat R L'),
    (T.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        (T.obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫ (e K' L' hK' hL').hom =
      (e K L hK hL).hom ≫ DerivedCategory.Q.map (f ⊗ₘ g))

/-- A bifunctor on `D(O)` with natural isomorphisms `T(K, L) ≅ Tot(K ⊗_O L)` for K-flat complexes
extends `(K, L) ↦ Tot(K ⊗_O L)` from the K-flat complexes to `D(O)`. -/
@[instance_reducible]
def liftingOfComparison :
    Localization.Lifting₂ (kFlatComplexQ R) (kFlatComplexQ R) (kFlatComplexQuasiIso R)
      (kFlatComplexQuasiIso R) (kFlatTensorSource R) T where
  iso := NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun Y ↦ e X.1 Y.1 X.2 Y.2) fun g ↦ by
      have h := he (𝟙 X.1) g.hom X.2 X.2 (ObjectProperty.FullSubcategory.property _)
        (ObjectProperty.FullSubcategory.property _)
      rwa [DerivedCategory.Q.map_id, T.map_id, NatTrans.id_app, Category.id_comp] at h)
    fun f ↦ by
      ext Y
      have h := he f.hom (𝟙 Y.1) (ObjectProperty.FullSubcategory.property _)
        (ObjectProperty.FullSubcategory.property _) Y.2 Y.2
      rwa [DerivedCategory.Q.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

attribute [local instance] derivedBifunctorLifting

/-- A bifunctor on `D(O)` with natural isomorphisms `T(K, L) ≅ Tot(K ⊗_O L)` for K-flat complexes is
the derived functor of `- ⊗_O -`. -/
def derivedBifunctorIsoOfComparison : derivedBifunctor (curriedTensor (Mod R)) ≅ T :=
  letI := liftingOfComparison R T e he
  Localization.lift₂NatIso (kFlatComplexQ R) (kFlatComplexQ R) (kFlatComplexQuasiIso R)
    (kFlatComplexQuasiIso R) (kFlatTensorSource R) (kFlatTensorSource R)
    (derivedBifunctor (curriedTensor (Mod R))) T (Iso.refl _)

/-- The isomorphism `derivedBifunctorIsoOfComparison` on K-flat complexes. -/
theorem derivedBifunctorIsoOfComparison_hom_app_app (K L : Complexes R) (hK : KFlat R K)
    (hL : KFlat R L) :
    ((derivedBifunctorIsoOfComparison R T e he).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      (comparisonRight (curriedTensor (Mod R)) K L hL).hom ≫ (e K L hK hL).inv := by
  let := liftingOfComparison R T e he
  refine (Localization.lift₂NatTrans_app_app (kFlatComplexQ R) (kFlatComplexQ R)
    (kFlatComplexQuasiIso R) (kFlatComplexQuasiIso R) (kFlatTensorSource R) (kFlatTensorSource R)
    (derivedBifunctor (curriedTensor (Mod R))) T (Iso.refl _).hom
    (⟨K, hK⟩ : (KFlatComplexes R).FullSubcategory)
    (⟨L, hL⟩ : (KFlatComplexes R).FullSubcategory)).trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact rfl

end

/-- The tensor product of the monoidal category `D(O)` is the derived functor of `- ⊗_O -`. -/
def derivedTensorBifunctorIso :
    @curriedTensor (DerivedModules R) _ (derivedMonoidal R) ≅
      derivedBifunctor (curriedTensor (Mod R)) :=
  CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso (Mod R) (exists_kFlat_resolution R)

/-! ### A derived tensor product on a ringed site -/

section

variable (X : AlgebraicGeometry.RingedSite.{c, u, u}) [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasDerivedCategory.{d} (Mod X.O)]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u, d} X)

/-- A derived tensor product on a ringed site extends `(K, L) ↦ Tot(K ⊗_O L)` from the K-flat
complexes to `D(O)`. -/
@[instance_reducible]
def interfaceTensorLifting :
    Localization.Lifting₂ (kFlatComplexQ X.O) (kFlatComplexQ X.O) (kFlatComplexQuasiIso X.O)
      (kFlatComplexQuasiIso X.O) (kFlatTensorSource X.O) T.tensor :=
  liftingOfComparison X.O T.tensor T.comparison T.comparison_naturality

/-- The bifunctor of a derived tensor product on a ringed site is the derived functor of
`- ⊗_O -`. -/
def interfaceDerivedBifunctorTensorIso :
    derivedBifunctor (curriedTensor (Mod X.O)) ≅ T.tensor :=
  derivedBifunctorIsoOfComparison X.O T.tensor T.comparison T.comparison_naturality

end

end DCAG.SheafOfModules.DerivedMonoidal

end
