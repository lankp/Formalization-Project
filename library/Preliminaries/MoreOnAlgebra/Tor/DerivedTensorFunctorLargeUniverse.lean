/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean
StacksFrontier/Homology/Tor/DerivedTensorUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.ModulesOnSites.Monoidal.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived tensor product in an independent module universe

For a commutative ring `R` in `Type u` and modules in `Type (max u v)`, the derived tensor product
is the derived bifunctor of the tensor product of modules, computed by K-flat complexes.

## Main definitions

* `CochainComplex.DerivedTensor.canonicalDerivedTensorProductGeneral`: the derived tensor product
  as a bifunctor.
* `CochainComplex.DerivedTensor.derivedTensorProduct`: the derived tensor product with a fixed
  object, an exact functor.

## Main results

* `CochainComplex.DerivedTensor.exists_kFlat_quasiIso`: every complex has a K-flat resolution.
* `CochainComplex.DerivedTensor.derivedTensorProduct_iso_lift_of_kFlat_resolution`: every K-flat
  resolution computes the derived tensor product with a fixed object.

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.Tor (moduleTensorBifunctor)

universe u v w

namespace CochainComplex.DerivedTensor

variable {R : Type u} [CommRing R]

/-- `CochainComplex.DerivedTensor.IsKFlat` is K-flatness for the monoidal structure of
`ModuleCat.liftedModuleMonoidal`. -/
theorem isKFlat_iff_kFlat (K : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    IsKFlat.{u, v} K ↔ K.KFlat :=
  Iff.rfl

variable (R) in
/-- Every complex of modules has a K-flat resolution. -/
theorem exists_kFlat_quasiIso (G : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (f : P ⟶ G),
      KFlatBifunctor.KFlat (moduleTensorBifunctor.{u, v} R) P ∧ QuasiIso f :=
  have ⟨P, f, hP, _, hf, _⟩ := KFlat.exists_kFlat_resolution G
  ⟨P, f, hP, hf⟩

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

variable (R) in
/-- The derived category is the localization of the K-flat complexes. -/
instance kFlatQ_moduleTensor_isLocalization :
    (KFlatBifunctor.kFlatQ (moduleTensorBifunctor.{u, v} R)).IsLocalization
      (KFlatBifunctor.kFlatQuasiIso (moduleTensorBifunctor.{u, v} R)) :=
  KFlatBifunctor.kFlatQ_isLocalization _ (exists_kFlat_quasiIso R)

variable (R) in
/-- The derived category is the localization of the complexes that are K-flat on the left. -/
instance kFlatQLeft_moduleTensor_isLocalization :
    (KFlatBifunctor.kFlatQLeft (moduleTensorBifunctor.{u, v} R)).IsLocalization
      (KFlatBifunctor.kFlatQuasiIsoLeft (moduleTensorBifunctor.{u, v} R)) :=
  KFlatBifunctor.kFlatQLeft_isLocalization _ fun G ↦
    have ⟨P, f, hP, hf⟩ := exists_kFlat_quasiIso R G
    ⟨P, f, KFlat.kFlatLeft_of_kFlat.{u, v} hP, hf⟩

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct ModuleCat.liftedModuleMonoidal
  ModuleCat.liftedModuleMonoidalPreadditive

attribute [local instance] ModuleCat.liftedModuleMonoidalClosed in
/-- The comparison of the derived tensor product with the total tensor product is natural in both
complexes. -/
theorem comparisonRight_moduleTensor_naturality
    {K K' L L' : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') (hL : L.KFlat) (hL' : L'.KFlat) :
    ((KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).map
        (DerivedCategory.Q.map f)).app
          (DerivedCategory.Q.obj L) ≫
        ((KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).obj
          (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
        (KFlatBifunctor.comparisonRight (moduleTensorBifunctor.{u, v} R) K' L' hL').hom =
      (KFlatBifunctor.comparisonRight (moduleTensorBifunctor.{u, v} R) K L hL).hom ≫
        DerivedCategory.Q.map
          (HomologicalComplex.mapBifunctorMap f g (moduleTensorBifunctor.{u, v} R) (.up ℤ)) :=
  (KFlatBifunctor.comparisonRight_naturality (moduleTensorBifunctor.{u, v} R) f g hL hL').trans
    (congrArg (fun t ↦ _ ≫ DerivedCategory.Q.map t) (tensorHom_def f g).symm)

section

attribute [local instance] HasDerivedCategory.standard

/-- The derived tensor product as a bifunctor.  A K-flat second complex computes it. -/
def canonicalDerivedTensorProductGeneral (A : Type u) [CommRing A] :
    DerivedTensorProductGeneral.{u, v} A where
  tensor := KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} A)
  comparison K L _ hL := KFlatBifunctor.comparisonRight (moduleTensorBifunctor.{u, v} A) K L hL
  comparison_naturality f g _ _ hL hL' := comparisonRight_moduleTensor_naturality f g hL hL'
  commShift_left _ := inferInstance
  commShift_right _ := inferInstance
  exact_left _ := inferInstance
  exact_right _ := inferInstance

end

/-- The derived tensor product with a fixed object `M`. -/
@[stacks 064M, sga "4 XVII 4.1.7" "(i), modules over ring"]
def derivedTensorProduct (M : DerivedCategory (ModuleCat.{max u v} R)) :
    DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R) :=
  (KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).flip.obj M

/-- The derived tensor product with a fixed object commutes with the shifts. -/
@[stacks 064M]
instance derivedTensorProduct_commShift (M : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedTensorProduct M).CommShift ℤ :=
  inferInstanceAs
    (((KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).flip.obj M).CommShift ℤ)

/-- The derived tensor product with a fixed object is an exact functor. -/
@[stacks 064M]
instance derivedTensorProduct_isTriangulated (M : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedTensorProduct M).IsTriangulated :=
  inferInstanceAs
    ((KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).flip.obj M).IsTriangulated

/-- The map of the functors `- ⊗ K` and `- ⊗ K'` on the homotopy category that a map `K ⟶ K'`
induces. -/
def trightMap {K K' : CochainComplex (ModuleCat.{max u v} R) ℤ} (a : K ⟶ K') :
    CochainComplex.tright K ⟶ CochainComplex.tright K' where
  app X := (HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ)).map
    (((curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.flip.map a).app X.as)
  naturality X Y f := by
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ)).map_surjective f
    exact (HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ)).congr_map
      (((curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.flip.map a).naturality f)

/-- A K-flat complex computes the derived tensor product with it, on complexes. -/
def derivedTensorProductQIso (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) :
    DerivedCategory.Q ⋙ derivedTensorProduct (DerivedCategory.Q.obj K) ≅
      CochainComplex.trightCochain K ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun P ↦ KFlatBifunctor.comparisonRight (moduleTensorBifunctor.{u, v} R) P K hK)
    fun f ↦ KFlatBifunctor.comparisonRight_naturality_left (moduleTensorBifunctor.{u, v} R) f K hK

/-- A K-flat complex computes the derived tensor product with it, on the homotopy category. -/
def derivedTensorProductQhIso (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) :
    DerivedCategory.Qh ⋙ derivedTensorProduct (DerivedCategory.Q.obj K) ≅
      CochainComplex.tright K ⋙ DerivedCategory.Qh :=
  (Localization.fullyFaithfulWhiskeringLeft (HomotopyCategory.quotient _ (.up ℤ))
    (HomologicalComplex.homotopyEquivalences _ (.up ℤ)) _).preimageIso <|
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{max u v} R)) _ ≪≫
        derivedTensorProductQIso K hK ≪≫
        Functor.isoWhiskerLeft (CochainComplex.trightCochain K)
          (DerivedCategory.quotientCompQhIso (ModuleCat.{max u v} R)).symm

/-- Every K-flat resolution `K ⟶ P` of a complex that represents `M` computes the derived tensor
product with `M`.  An isomorphism with the functor on the homotopy category that `- ⊗ K` defines
descends uniquely to the derived category. -/
@[stacks 064M]
theorem derivedTensorProduct_iso_lift_of_kFlat_resolution
    (M : DerivedCategory (ModuleCat.{max u v} R))
    (P K : CochainComplex (ModuleCat.{max u v} R) ℤ) (f : K ⟶ P) [QuasiIso f]
    (hK : K.KFlat)
    (eP : (DerivedCategory.Qh (C := ModuleCat.{max u v} R)).obj
      ((HomotopyCategory.quotient (ModuleCat.{max u v} R) (ComplexShape.up ℤ)).obj P) ≅ M) :
    let W := HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)
    let F := CochainComplex.tright K ⋙ DerivedCategory.Qh
    let hF : W.IsInvertedBy F := fun _ _ g hg ↦
      Localization.inverts DerivedCategory.Qh W _
        (CochainComplex.KFlat.kFlat_tright_preserves_quasiIso K hK g hg)
    let F' := Localization.lift F hF DerivedCategory.Qh
    Nonempty (DerivedCategory.Qh ⋙ derivedTensorProduct M ≅ F) ∧
      ∀ α : DerivedCategory.Qh ⋙ derivedTensorProduct M ≅ F,
        ∃! e : derivedTensorProduct M ≅ F',
          Functor.isoWhiskerLeft DerivedCategory.Qh e =
            α ≪≫ (Localization.fac F hF DerivedCategory.Qh).symm := by
  intro W F hF F'
  let i : M ≅ DerivedCategory.Q.obj K :=
    eP.symm ≪≫ (DerivedCategory.quotientCompQhIso _).app P ≪≫ (asIso (DerivedCategory.Q.map f)).symm
  refine ⟨⟨Functor.isoWhiskerLeft DerivedCategory.Qh
    ((KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).flip.mapIso i) ≪≫
      derivedTensorProductQhIso K hK⟩, fun α ↦ ?_⟩
  let h := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Qh (C := ModuleCat.{max u v} R)) W (DerivedCategory (ModuleCat.{max u v} R))
  exact ⟨h.preimageIso (α ≪≫ (Localization.fac F hF DerivedCategory.Qh).symm),
    Iso.ext (h.map_preimage _), fun e he ↦ Iso.ext (h.map_injective
      ((congrArg Iso.hom he).trans (h.map_preimage _).symm))⟩

end CochainComplex.DerivedTensor

end
