/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
public import Preliminaries.MoreOnAlgebra.KFlat.Closure
public import Preliminaries.MoreOnAlgebra.Tor.ModuleKFlatResolutions
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift

/-!
# The derived tensor product

For a commutative ring `R`, the derived tensor product `K ⊗ᴸ L` on `D(R)` is the derived bifunctor
of the tensor product of modules, `CochainComplex.KFlatBifunctor.derivedBifunctor`.  It is
characterized by its comparison with the total tensor product `K ⊗ L` of K-flat complexes.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedTensorProduct`: a derived tensor product on `D(R)`: an exact
  bifunctor with its comparison on K-flat complexes, its commutation with the shifts and its unit.
* `CochainComplex.DerivedTensor.DerivedTensorProductGeneral`: the same for modules in a larger
  universe, without the unit.
* `CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct`,
  `CochainComplex.DerivedTensor.canonicalDerivedTensorProduct`: the derived tensor product of
  `D(R)`, with its symmetry.
* `CochainComplex.DerivedTensor.derivedAssociatorIso`: the associator of a derived tensor product.

## Main results

* `CochainComplex.DerivedTensor.derivedAssociatorIso_comparison`: on K-flat complexes the associator
  is that of the total tensor product.
* `CochainComplex.DerivedTensor.derivedTensorProduct_associator`: the derived tensor product is
  associative, functorially in all three complexes.

## References

* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks Project, Tag 0BYJ](https://stacks.math.columbia.edu/tag/0BYJ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Functor
open CochainComplex.Tor (moduleTensorBifunctor)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u v w

namespace CochainComplex.DerivedTensor

variable {R : Type u} [CommRing R]

/-- A derived tensor product on `D(R)`: an exact bifunctor with a comparison with the total tensor
product of K-flat complexes, a commutation with the shifts that agrees with the comparison, and the
unit `R[0]`. -/
structure DerivedTensorProduct (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] where
  /-- The bifunctor `- ⊗_R^L -` on the derived category. -/
  tensor : DerivedCat R ⥤ (DerivedCat R ⥤ DerivedCat R)
  /-- The derived tensor product of K-flat complexes is their total tensor product. -/
  comparison (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) :
    (tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L)
  /-- The comparison is natural in both variables. -/
  comparison_naturality {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ}
      (f : K ⟶ K') (g : L ⟶ L')
      (hK : K.KFlat) (hK' : K'.KFlat) (hL : L.KFlat) (hL' : L'.KFlat) :
    (tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
          (tensor.obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
          (comparison K' L' hK' hL').hom =
        (comparison K L hK hL).hom ≫
          DerivedCategory.Q.map (HomologicalComplex.tensorHom f g)
  /-- The derived tensor product commutes with the shifts in both variables, and the two
  commutations agree up to the sign `(-1) ^ (p * q)`. -/
  commShift₂ : tensor.CommShift₂Int
  /-- Tensoring in the first variable is exact. -/
  exact_left : ∀ L, letI := commShift₂.commShiftFlipObj L; (tensor.flip.obj L).IsTriangulated
  /-- Tensoring in the second variable is exact. -/
  exact_right : ∀ K, letI := commShift₂.commShiftObj K; (tensor.obj K).IsTriangulated
  /-- The comparison commutes with the shift in the first variable. -/
  comparison_commShift_left (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
      (hL : L.KFlat) (n : ℤ) :
    letI := commShift₂.commShiftFlipObj (DerivedCategory.Q.obj L)
    (tensor.map ((DerivedCategory.Q.commShiftIso n).inv.app K)).app (DerivedCategory.Q.obj L) ≫
        (comparison (K⟦n⟧) L (CochainComplex.KFlat.kFlat_shift.{u, u} K hK n) hL).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.flip.obj L).commShiftIso
            n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((tensor.flip.obj (DerivedCategory.Q.obj L)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj K) ≫
        (comparison K L hK hL).hom⟦n⟧'
  /-- The comparison commutes with the shift in the second variable. -/
  comparison_commShift_right (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
      (hL : L.KFlat) (n : ℤ) :
    letI := commShift₂.commShiftObj (DerivedCategory.Q.obj K)
    (tensor.obj (DerivedCategory.Q.obj K)).map ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        (comparison K (L⟦n⟧) hK (CochainComplex.KFlat.kFlat_shift.{u, u} L hL n)).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).commShiftIso
            n).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((tensor.obj (DerivedCategory.Q.obj K)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj L) ≫
        (comparison K L hK hL).hom⟦n⟧'
  /-- The complex `R[0]` is a right unit. -/
  rightUnitor :
    tensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      𝟭 (DerivedCat R)
  /-- On K-flat complexes the right unitor is that of the total tensor product. -/
  rightUnitor_comparison (K : CochainComplex (ModuleCat.{u} R) ℤ)
      (hK : K.KFlat)
      (hUnit : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).KFlat) :
    (comparison K (𝟙_ _) hK hUnit).hom ≫
        DerivedCategory.Q.map (MonoidalCategory.rightUnitor K).hom =
      rightUnitor.hom.app (DerivedCategory.Q.obj K)

attribute [instance] DerivedTensorProduct.commShift₂ DerivedTensorProduct.exact_left
  DerivedTensorProduct.exact_right

/-- The commutation of `- ⊗ᴸ L` with the shift.  It is an abbreviation because the type of
`exact_left` is stated with the field `commShift₂`. -/
abbrev DerivedTensorProduct.commShift_left [HasDerivedCategory (ModuleCat.{u} R)]
    (T : DerivedTensorProduct R) (L : DerivedCat R) : (T.tensor.flip.obj L).CommShift ℤ :=
  T.commShift₂.commShiftFlipObj L

/-- The commutation of `K ⊗ᴸ -` with the shift.  It is an abbreviation because the type of
`exact_right` is stated with the field `commShift₂`. -/
abbrev DerivedTensorProduct.commShift_right [HasDerivedCategory (ModuleCat.{u} R)]
    (T : DerivedTensorProduct R) (K : DerivedCat R) : (T.tensor.obj K).CommShift ℤ :=
  T.commShift₂.commShiftObj K

/-- The tensor product is additive in the first variable. -/
instance (R : Type u) [CommRing R] : (moduleTensorBifunctor.{u, v} R).Additive where
  map_add {_ _ f g} := NatTrans.ext <| funext fun L ↦
    ModuleCat.hom_ext (LinearMap.rTensor_add L f.hom g.hom)

/-- The total tensor product of complexes of modules in a universe that contains that of `R`.  It is
an abbreviation, so that the lemmas on `HomologicalComplex.mapBifunctor` apply. -/
@[sga "4 XVII 1.1.10"]
abbrev tensorComplex
    (K L : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    CochainComplex (ModuleCat.{max u v} R) ℤ :=
  HomologicalComplex.mapBifunctor K L (moduleTensorBifunctor R) (ComplexShape.up ℤ)

/-- An abbreviation of `CochainComplex.KFlat`, for the statements on `tensorComplex`. -/
abbrev IsKFlat (K : CochainComplex (ModuleCat.{max u v} R) ℤ) : Prop := K.KFlat

/-- A derived tensor product on the derived category of modules in a universe that contains that of
`R`: a bifunctor, exact in both variables, with a comparison with the total tensor product of K-flat
complexes. -/
structure DerivedTensorProductGeneral (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{max u v} R)] where
  /-- The derived tensor bifunctor. -/
  tensor : DerivedCategory (ModuleCat.{max u v} R) ⥤
    DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R)
  /-- The derived tensor product of K-flat complexes is their total tensor product. -/
  comparison (K L : CochainComplex (ModuleCat.{max u v} R) ℤ)
      (hK : K.KFlat) (hL : L.KFlat) :
    (tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (tensorComplex K L)
  /-- The comparison is natural in both variables. -/
  comparison_naturality {K K' L L' : CochainComplex (ModuleCat.{max u v} R) ℤ}
      (f : K ⟶ K') (g : L ⟶ L')
      (hK : K.KFlat) (hK' : K'.KFlat) (hL : L.KFlat) (hL' : L'.KFlat) :
    (tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
          (tensor.obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
          (comparison K' L' hK' hL').hom =
        (comparison K L hK hL).hom ≫
          DerivedCategory.Q.map
            (HomologicalComplex.mapBifunctorMap f g (moduleTensorBifunctor R) (ComplexShape.up ℤ))
  /-- Tensoring in the first variable commutes with shifts. -/
  commShift_left : ∀ L, (tensor.flip.obj L).CommShift ℤ
  /-- Tensoring in the second variable commutes with shifts. -/
  commShift_right : ∀ K, (tensor.obj K).CommShift ℤ
  /-- Tensoring in the first variable is exact. -/
  exact_left : ∀ L, letI := commShift_left L; (tensor.flip.obj L).IsTriangulated
  /-- Tensoring in the second variable is exact. -/
  exact_right : ∀ K, letI := commShift_right K; (tensor.obj K).IsTriangulated

attribute [instance] DerivedTensorProductGeneral.commShift_left
  DerivedTensorProductGeneral.commShift_right DerivedTensorProductGeneral.exact_left
  DerivedTensorProductGeneral.exact_right

/-- A derived tensor product on `D(R)` as one in the form for all universes. -/
def DerivedTensorProduct.toGeneral [HasDerivedCategory (ModuleCat.{u} R)]
    (T : DerivedTensorProduct R) :
    DerivedTensorProductGeneral.{u, u} R where
  tensor := T.tensor
  comparison := T.comparison
  comparison_naturality := T.comparison_naturality
  commShift_left := T.commShift_left
  commShift_right := T.commShift_right
  exact_left := T.exact_left
  exact_right := T.exact_right

/-- A morphism `K ⊗ L ⟶ L ⊗ K` is the Koszul swap if on `K^p ⊗ L^q` it is the symmetry of modules
times `(-1) ^ (p * q)`. -/
def IsKoszulSwap (K L : CochainComplex (ModuleCat.{u} R) ℤ) (f : K ⊗ L ⟶ L ⊗ K) :
    Prop :=
  ∀ (p q n : ℤ) (h : p + q = n),
    HomologicalComplex.ιTensorObj K L p q n h ≫ f.f n =
      (p * q).negOnePow •
        ((β_ (K.X p) (L.X q)).hom ≫
          HomologicalComplex.ιTensorObj L K q p n (by simpa [add_comm] using h))

/-- A symmetry of a derived tensor product that is the Koszul swap on K-flat complexes. -/
structure KoszulBraiding [HasDerivedCategory (ModuleCat.{u} R)]
    (T : DerivedTensorProduct R) where
  /-- The symmetry. -/
  iso : T.tensor ≅ T.tensor.flip
  /-- On K-flat complexes the symmetry is the Koszul swap. -/
  isKoszul (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) :
    ∃ f : K ⊗ L ⟶ L ⊗ K, IsKoszulSwap K L f ∧
      DerivedCategory.Q.map f =
        (T.comparison K L hK hL).inv ≫
          (iso.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          (T.comparison L K hL hK).hom

/-- A derived tensor product with its symmetry. -/
structure SymmetricDerivedTensorProduct (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] where
  /-- The derived tensor product. -/
  tensorProduct : DerivedTensorProduct R
  /-- The symmetry. -/
  braiding : KoszulBraiding tensorProduct

/-! ### The derived category as a localization of the K-flat complexes -/

/-- The K-flat objects of the homotopy category. -/
abbrev kFlatHomotopyObjects (R : Type u) [CommRing R] :
    ObjectProperty (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  fun K ↦ CochainComplex.KFlat K.as

/-- The quasi-isomorphisms between K-flat objects of the homotopy category. -/
abbrev kFlatHomotopyQuasiIso (R : Type u) [CommRing R] :
    MorphismProperty (kFlatHomotopyObjects R).FullSubcategory :=
  (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage
    (kFlatHomotopyObjects R).ι

/-- The functor from the K-flat objects of the homotopy category to the derived category. -/
abbrev kFlatHomotopyQ (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (kFlatHomotopyObjects R).FullSubcategory ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (kFlatHomotopyObjects R).ι ⋙ DerivedCategory.Qh

/-- The derived category is the localization of the K-flat objects of the homotopy category at the
quasi-isomorphisms. -/
theorem kFlatHomotopyQ_isLocalization (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (kFlatHomotopyQ.{u, w} R).IsLocalization (kFlatHomotopyQuasiIso R) :=
  inferInstanceAs ((KFlatBifunctor.kFlatQ (curriedTensor (ModuleCat.{u} R))).IsLocalization
    (KFlatBifunctor.kFlatQuasiIso (curriedTensor (ModuleCat.{u} R))))

/-! ### The derived bifunctor of the tensor product -/

/-- The total tensor product of K-flat complexes, in the derived category. -/
abbrev kFlatTensorSource (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)] :
    (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).FullSubcategory ⥤
      (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).FullSubcategory ⥤
        DerivedCategory (ModuleCat.{u} R) :=
  (((whiskeringLeft₂ (DerivedCategory (ModuleCat.{u} R))).obj
      (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι).obj
      (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι).obj
    (curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙
      (whiskeringRight _ _ _).obj DerivedCategory.Q)

/-- `CochainComplex.KFlatBifunctor.comparisonRight` is natural in the first complex. -/
theorem derivedComparison_naturality_left (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] {K K' L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ K') (hL : CochainComplex.KFlat.{u, u} L) :
    ((KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).map
          (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K' L hL).hom =
      (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL).hom ≫
        DerivedCategory.Q.map (f ▷ L) :=
  KFlatBifunctor.comparisonRight_naturality_left (curriedTensor (ModuleCat.{u} R)) f L hL

/-- `CochainComplex.KFlatBifunctor.comparisonRight` is natural in the second complex. -/
theorem derivedComparison_naturality_right (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (g : L ⟶ L')
    (hL : CochainComplex.KFlat.{u, u} L) (hL' : CochainComplex.KFlat.{u, u} L') :
    ((KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).obj
          (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map g) ≫
        (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L' hL').hom =
      (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL).hom ≫
        DerivedCategory.Q.map (K ◁ g) :=
  KFlatBifunctor.comparisonRight_naturality_right (curriedTensor (ModuleCat.{u} R)) K g hL hL'

/-- The derived bifunctor is induced by the total tensor product of K-flat complexes. -/
@[instance_reducible]
def derivedBifunctorLifting (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] :
    Localization.Lifting₂
      (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)))
      (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)))
      (KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor (ModuleCat.{u} R)))
      (KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor (ModuleCat.{u} R)))
      (kFlatTensorSource R)
      (KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))) where
  iso := NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun Y ↦ KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) X.1 Y.1 Y.2)
      (fun g ↦ derivedComparison_naturality_right R _ g.hom _ _))
    (fun f ↦ by ext Y; exact derivedComparison_naturality_left R f.hom _)

attribute [local instance] derivedBifunctorLifting

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived bifunctor of the tensor product of modules. -/
private abbrev derivedTensor (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCat R ⥤ DerivedCat R ⥤ DerivedCat R :=
  KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))

/-- The comparison of the derived bifunctor with the total tensor product. -/
private abbrev comparison (K L : CochainComplex (ModuleCat.{u} R) ℤ) (_ : K.KFlat) (hL : L.KFlat) :
    ((derivedTensor R).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L) :=
  KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL

variable {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ}

private lemma comparison_naturality (f : K ⟶ K') (g : L ⟶ L') (hK : K.KFlat) (hK' : K'.KFlat)
    (hL : L.KFlat) (hL' : L'.KFlat) :
    ((derivedTensor R).map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        ((derivedTensor R).obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
        (comparison K' L' hK' hL').hom =
      (comparison K L hK hL).hom ≫ DerivedCategory.Q.map (HomologicalComplex.tensorHom f g) :=
  (KFlatBifunctor.comparisonRight_naturality (curriedTensor (ModuleCat.{u} R)) f g hL hL').trans
    (congrArg (fun t ↦ _ ≫ DerivedCategory.Q.map t) (tensorHom_def f g).symm)

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma kFlat_unit : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).KFlat := fun _ hM ↦
  .of_iso (ρ_ _).symm hM

/-- The derived right unitor, given by the unitor of complexes. -/
private def rightUnitor (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (derivedTensor R).flip.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))) ≅
      𝟭 (DerivedCat R) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (derivedTensor R).flip.obj (DerivedCategory.Q.obj (𝟙_ _)))
    (DerivedCategory.Q ⋙ 𝟭 (DerivedCat R)) _ _
    (NatIso.ofComponents (fun K ↦
      KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K _ kFlat_unit ≪≫
        DerivedCategory.Q.mapIso (ρ_ K)) fun {K K'} f ↦ by
      have h : DerivedCategory.Q.map (f ▷ 𝟙_ _) ≫ DerivedCategory.Q.map (ρ_ K').hom =
          DerivedCategory.Q.map (ρ_ K).hom ≫ DerivedCategory.Q.map f := by
        rw [← Functor.map_comp, ← Functor.map_comp, rightUnitor_naturality]
      exact ((CommSq.mk (derivedComparison_naturality_left R f kFlat_unit).symm).horiz_comp
        ⟨h.symm⟩).w.symm)

private lemma comparison_rightUnitor (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (hU : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).KFlat) :
    (comparison K _ hK hU).hom ≫ DerivedCategory.Q.map (ρ_ K).hom =
      (rightUnitor R).hom.app (DerivedCategory.Q.obj K) := by
  refine ((Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (derivedTensor R).flip.obj (DerivedCategory.Q.obj (𝟙_ _)))
    (DerivedCategory.Q ⋙ 𝟭 (DerivedCat R)) ((derivedTensor R).flip.obj _) (𝟭 _) _ K).trans ?_).symm
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The functor from K-flat complexes to the derived category. -/
private abbrev kFlatQ (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :=
  KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R))

/-- The quasi-isomorphisms of K-flat complexes. -/
private abbrev kFlatW (R : Type u) [CommRing R] :=
  KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor (ModuleCat.{u} R))

/-- The derived symmetry, given by the Koszul symmetry of complexes. -/
private def braiding (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    derivedTensor R ≅ (derivedTensor R).flip :=
  letI := Koszul.koszulSymmetric R
  letI : Localization.Lifting₂ (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R)
      (kFlatTensorSource R).flip (derivedTensor R).flip :=
    .flip _ _ _ _ (kFlatTensorSource R) (derivedTensor R)
  Localization.lift₂NatIso (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R)
    (kFlatTensorSource R) (kFlatTensorSource R).flip _ _ <|
      (((whiskeringLeft₂ (DerivedCat R)).obj (KFlatBifunctor.kFlatComplexes _).ι).obj
        (KFlatBifunctor.kFlatComplexes _).ι).mapIso <|
          isoWhiskerRight (BraidedCategory.curriedBraidingNatIso _)
            ((whiskeringRight _ _ _).obj DerivedCategory.Q)

private lemma braiding_comparison (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (hL : L.KFlat) :
    ((braiding R).hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      (comparison K L hK hL).hom ≫
        DerivedCategory.Q.map ((Koszul.koszulSymmetric R).braiding K L).hom ≫
          (comparison L K hL hK).inv :=
  letI := Koszul.koszulSymmetric R
  letI : Localization.Lifting₂ (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R)
      (kFlatTensorSource R).flip (derivedTensor R).flip :=
    .flip _ _ _ _ (kFlatTensorSource R) (derivedTensor R)
  Localization.lift₂NatTrans_app_app (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R)
    (kFlatTensorSource R) (kFlatTensorSource R).flip _ _ _ ⟨K, hK⟩ ⟨L, hL⟩

/-- The commutation with the shift transported along the identity is the given one. -/
private lemma commShift_ofIso_refl {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (F : C ⥤ D) [h : F.CommShift ℤ] : h = CommShift.ofIso (Iso.refl F) ℤ := by
  have e (n : ℤ) : h.commShiftIso n = (CommShift.ofIso (Iso.refl F) ℤ).commShiftIso n := by
    ext X
    simp [CommShift.ofIso_commShiftIso_hom_app]
  generalize CommShift.ofIso (Iso.refl F) ℤ = h' at e ⊢
  cases h
  cases h'
  congr
  exact funext e

/-- The derived bifunctor of the tensor product, as a derived tensor product. -/
private def tensorProduct (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedTensorProduct R where
  tensor := derivedTensor R
  comparison := comparison
  comparison_naturality := comparison_naturality
  commShift₂ := inferInstance
  exact_left := fun _ ↦ inferInstance
  exact_right := fun _ ↦ inferInstance
  comparison_commShift_left := fun K L hK hL n ↦
    KFlatBifunctor.comparisonRight_commShift_left (curriedTensor (ModuleCat.{u} R)) K L
      (KFlat.kFlatLeft_of_kFlat.{u, u} hK) hL n
  comparison_commShift_right := fun K L hK hL n ↦
    KFlatBifunctor.comparisonRight_commShift_right (curriedTensor (ModuleCat.{u} R)) K L
      (KFlat.kFlatLeft_of_kFlat.{u, u} hK) hL
      n (KFlat.kFlat_shift.{u, u} L hL n)
  rightUnitor := rightUnitor R
  rightUnitor_comparison := comparison_rightUnitor

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma isKoszulSwap_braiding (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsKoszulSwap K L ((Koszul.koszulSymmetric R).braiding K L).hom :=
  Koszul.koszulSymmetric_braiding_ιTensorObj R K L

private lemma map_braiding (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (hL : L.KFlat) :
    DerivedCategory.Q.map ((Koszul.koszulSymmetric R).braiding K L).hom =
      (comparison K L hK hL).inv ≫
        ((braiding R).hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          (comparison L K hL hK).hom := by
  rw [Iso.eq_inv_comp, ← Iso.comp_inv_eq, Category.assoc]
  exact (braiding_comparison K L hK hL).symm

-- The body names private declarations.
/-- **Stacks 0BYI.** The derived tensor product, with its symmetry: functorial in both complexes,
and on `K^p ⊗ L^q` for K-flat `K` and `L` the symmetry of modules times `(-1) ^ (p * q)`. -/
@[stacks 0BYI, no_expose]
def canonicalSymmetricDerivedTensorProduct (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] : SymmetricDerivedTensorProduct R where
  tensorProduct := tensorProduct R
  braiding :=
    { iso := braiding R
      isKoszul := fun K L hK hL ↦ ⟨_, isKoszulSwap_braiding K L, map_braiding K L hK hL⟩ }

/-- The derived tensor product of `D(R)`. -/
abbrev canonicalDerivedTensorProduct
    (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)] : DerivedTensorProduct R :=
  (canonicalSymmetricDerivedTensorProduct R).tensorProduct

-- The body depends on that of `canonicalSymmetricDerivedTensorProduct`.
/-- The derived tensor product is the derived bifunctor of the tensor product of modules. -/
@[no_expose]
def derivedBifunctorCanonicalTensorIso (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] :
    KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R)) ≅
      (canonicalDerivedTensorProduct R).tensor := by
  exact Iso.refl _

/-- Through `derivedBifunctorCanonicalTensorIso`, the comparison of K-flat complexes is that of the
derived bifunctor. -/
theorem derivedBifunctorCanonicalTensorIso_comparison
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) :
    ((derivedBifunctorCanonicalTensorIso R).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) ≫ ((canonicalDerivedTensorProduct R).comparison K L hK hL).hom =
      (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL).hom := by
  exact Category.id_comp _

/-- The commutation of `- ⊗ᴸ L` with the shift is that of the derived bifunctor. -/
theorem canonicalDerivedTensorProduct_commShift_left (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] (L : DerivedCat R) :
    (canonicalDerivedTensorProduct R).commShift_left L =
      Functor.CommShift.ofIso
        (F := (KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).flip.obj L)
        (((flipFunctor _ _ _).mapIso (derivedBifunctorCanonicalTensorIso R)).app L) ℤ := by
  exact commShift_ofIso_refl _

/-- The commutation of `K ⊗ᴸ -` with the shift is that of the derived bifunctor. -/
theorem canonicalDerivedTensorProduct_commShift_right (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] (K : DerivedCat R) :
    (canonicalDerivedTensorProduct R).commShift_right K =
      Functor.CommShift.ofIso ((derivedBifunctorCanonicalTensorIso R).app K) ℤ := by
  exact commShift_ofIso_refl _

/-- The symmetry of the derived tensor product. -/
def derivedTensorProductKoszulBraiding
    (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)] :
    KoszulBraiding (canonicalDerivedTensorProduct R) :=
  (canonicalSymmetricDerivedTensorProduct R).braiding

/-- The derived tensor product, as a bifunctor. -/
abbrev canonicalDerivedTensorProductFunctor (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] :
    DerivedCat R ⥤ (DerivedCat R ⥤ DerivedCat R) :=
  (canonicalDerivedTensorProduct R).tensor

/-- The right unitor `K ⊗ᴸ R[0] ≅ K`. -/
def derivedTensorProductRightUnitorIso
    [HasDerivedCategory (ModuleCat.{u} R)] (K : DerivedCat R) :
    ((canonicalDerivedTensorProductFunctor R).obj K).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅ K :=
  (canonicalDerivedTensorProduct R).rightUnitor.app K


/-- The canonical isomorphism `K ⊗ᴸ L ≅ L ⊗ᴸ K`, functorial in both derived
complexes. Its K-flat representatives are the signed swaps specified by
`canonicalSymmetricDerivedTensorProduct.braiding.isKoszul`. -/
@[ega "III 6.3.5" "Remark 6.3.5(i)", ega "III 6.7.13" "special case"]
public noncomputable def derivedTensorProductCommIso
    [HasDerivedCategory (ModuleCat.{u} R)] (K L : DerivedCat R) :
    ((canonicalDerivedTensorProductFunctor R).obj K).obj L ≅
      ((canonicalDerivedTensorProductFunctor R).obj L).obj K :=
  ((derivedTensorProductKoszulBraiding R).iso.app K).app L

/-! ### Associativity -/

/-- The K-flat complexes. -/
private abbrev KFlatCat (R : Type u) [CommRing R] :=
  (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).FullSubcategory

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private instance kFlatComplexes_isMonoidal :
    (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).IsMonoidal where
  prop_unit := kFlat_unit
  prop_tensor := KFlat.tensor R

/-- A derived tensor product is induced by the tensor product of K-flat complexes. -/
@[instance_reducible]
private def tensorLifting (T : DerivedTensorProduct R) :
    Localization.Lifting₂ (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R)
      (curriedTensor (KFlatCat R) ⋙ (whiskeringRight _ _ _).obj (kFlatQ R)) T.tensor where
  iso := NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun L ↦ T.comparison K.obj L.obj K.property L.property)
      fun {L L'} g ↦ by
        change _ ≫ _ = _ ≫ DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 K.obj) g.hom)
        simpa using T.comparison_naturality (𝟙 K.obj) g.hom K.property K.property L.property
          L'.property)
    fun {K K'} f ↦ by
      ext L
      change _ ≫ _ = _ ≫ DerivedCategory.Q.map (HomologicalComplex.tensorHom f.hom (𝟙 L.obj))
      simpa using T.comparison_naturality f.hom (𝟙 L.obj) K.property K'.property L.property
        L.property

attribute [local instance] tensorLifting

-- The body names private declarations.
/-- The associator of a derived tensor product, as an isomorphism of functors of three variables:
the one that the associator of K-flat complexes induces.  `derivedAssociatorIso_comparison`
determines it. -/
@[no_expose]
def derivedAssociator (T : DerivedTensorProduct R) :
    uncurry₃.obj (bifunctorComp₁₂ T.tensor T.tensor) ≅
      uncurry₃.obj (bifunctorComp₂₃ T.tensor T.tensor) :=
  uncurry₃.mapIso <|
    Localization.associator (kFlatQ R) (kFlatQ R) (kFlatQ R) (kFlatQ R) (kFlatQ R) (kFlatQ R)
      (kFlatW R) (kFlatW R) (kFlatW R) (kFlatW R) (kFlatW R) (curriedAssociatorNatIso _)
      T.tensor T.tensor T.tensor T.tensor

private lemma uncurry₃_obj_map
    {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
    (F : A ⥤ B ⥤ C ⥤ E) {X X' : A} {Y Y' : B} {Z Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (uncurry₃.obj F).map ((f, g, h) : (X, Y, Z) ⟶ (X', Y', Z')) =
      (((F.map f).app Y).app Z ≫ ((F.obj X').map g).app Z) ≫
        ((F.obj X').obj Y').map h := rfl

/-- The associator `(X ⊗ᴸ Y) ⊗ᴸ Z ≅ X ⊗ᴸ (Y ⊗ᴸ Z)` of a derived tensor product.
`derivedAssociatorIso_comparison` gives its value on K-flat complexes. -/
abbrev derivedAssociatorIso (T : DerivedTensorProduct R)
    (X Y Z : DerivedCategory (ModuleCat.{u} R)) :
    (T.tensor.obj ((T.tensor.obj X).obj Y)).obj Z ≅ (T.tensor.obj X).obj ((T.tensor.obj Y).obj Z) :=
  (derivedAssociator T).app (X, Y, Z)

/-- On K-flat complexes `derivedAssociatorIso` is the associator of the total tensor product. -/
theorem derivedAssociatorIso_comparison (T : DerivedTensorProduct R)
    (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) (hM : M.KFlat) :
    (derivedAssociatorIso T (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj M)).hom ≫
        (T.tensor.obj (DerivedCategory.Q.obj K)).map (T.comparison L M hL hM).hom ≫
        (T.comparison K (L ⊗ M) hK (KFlat.tensor R L M hL hM)).hom =
      (T.tensor.map (T.comparison K L hK hL).hom).app (DerivedCategory.Q.obj M) ≫
        (T.comparison (K ⊗ L) M (KFlat.tensor R K L hK hL) hM).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.associator K L M).hom := by
  have h : (derivedAssociatorIso T (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
      (DerivedCategory.Q.obj M)).hom =
        (T.tensor.map (T.comparison K L hK hL).hom).app (DerivedCategory.Q.obj M) ≫
          (T.comparison (K ⊗ L) M (KFlat.tensor R K L hK hL) hM).hom ≫
          DerivedCategory.Q.map (HomologicalComplex.associator K L M).hom ≫
          (T.comparison K (L ⊗ M) hK (KFlat.tensor R L M hL hM)).inv ≫
          (T.tensor.obj (DerivedCategory.Q.obj K)).map (T.comparison L M hL hM).inv :=
    Localization.associator_hom_app_app_app (kFlatQ R) (kFlatQ R) (kFlatQ R) (kFlatQ R)
      (kFlatQ R) (kFlatQ R) (kFlatW R) (kFlatW R) (kFlatW R) (kFlatW R) (kFlatW R)
      (curriedAssociatorNatIso (KFlatCat R)) T.tensor T.tensor T.tensor T.tensor
      ⟨K, hK⟩ ⟨L, hL⟩ ⟨M, hM⟩
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `derivedAssociatorIso` is natural in all three variables. -/
theorem derivedAssociatorIso_naturality (T : DerivedTensorProduct R) {K K' L L' M M' : DerivedCat R}
    (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    (T.tensor.map ((T.tensor.map f).app L ≫ (T.tensor.obj K').map g)).app M ≫
          (T.tensor.obj ((T.tensor.obj K').obj L')).map h ≫
          (derivedAssociatorIso T K' L' M').hom =
      (derivedAssociatorIso T K L M).hom ≫
        (T.tensor.map f).app ((T.tensor.obj L).obj M) ≫
        (T.tensor.obj K').map ((T.tensor.map g).app M ≫ (T.tensor.obj L').map h) := by
  have hn := (derivedAssociator T).hom.naturality
    ((f, g, h) : (K, L, M) ⟶ (K', L', M'))
  rw [uncurry₃_obj_map, uncurry₃_obj_map] at hn
  refine Eq.trans ?_ (Eq.trans hn ?_)
  · rw [Functor.map_comp, NatTrans.comp_app]
    exact (Category.assoc _ _ _).symm
  · rw [Functor.map_comp]
    exact congrArg (fun z ↦ _ ≫ z) (Category.assoc _ _ _)

/-- **Stacks 0BYJ.** The derived tensor product is associative, functorially in all three complexes.
On K-flat complexes the associator is that of the total tensor product. -/
@[stacks 0BYJ]
theorem derivedTensorProduct_associator
    (R : Type u) [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)] :
    let D := DerivedCategory (ModuleCat.{u} R)
    let C := CochainComplex (ModuleCat.{u} R) ℤ
    let Q := DerivedCategory.Q (C := ModuleCat.{u} R)
    let T := canonicalDerivedTensorProduct R
    ∃ associator : ∀ K L M : D,
          (T.tensor.obj ((T.tensor.obj K).obj L)).obj M ≅
            (T.tensor.obj K).obj ((T.tensor.obj L).obj M),
        (∀ {K K' L L' M M' : D} (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M'),
          (T.tensor.map ((T.tensor.map f).app L ≫ (T.tensor.obj K').map g)).app M ≫
                (T.tensor.obj ((T.tensor.obj K').obj L')).map h ≫
                (associator K' L' M').hom =
            (associator K L M).hom ≫
              (T.tensor.map f).app ((T.tensor.obj L).obj M) ≫
              (T.tensor.obj K').map
                ((T.tensor.map g).app M ≫ (T.tensor.obj L').map h)) ∧
        ∀ (K L M : C) (hK : K.KFlat) (hL : L.KFlat) (hM : M.KFlat),
          let hKL := CochainComplex.KFlat.tensor R K L hK hL
          let hLM := CochainComplex.KFlat.tensor R L M hL hM
          (associator (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫
                (T.tensor.obj (Q.obj K)).map (T.comparison L M hL hM).hom ≫
                (T.comparison K (L ⊗ M) hK hLM).hom =
            (T.tensor.map (T.comparison K L hK hL).hom).app (Q.obj M) ≫
              (T.comparison (K ⊗ L) M hKL hM).hom ≫
              Q.map (HomologicalComplex.associator K L M).hom := by
  dsimp only
  let T := canonicalDerivedTensorProduct R
  refine ⟨fun K L M ↦ (derivedAssociator T).app (K, L, M), ?_, ?_⟩
  · intro K K' L L' M M' f g h
    exact derivedAssociatorIso_naturality T f g h
  · intro K L M hK hL hM
    exact derivedAssociatorIso_comparison T K L M hK hL hM


end CochainComplex.DerivedTensor

end
