/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/TorDimensionCanonicalCertificate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCertificate
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.TotalSingleRowNaturality
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# Derived tensoring with a module as a left derived functor

Let `ℱ` be a module on a ringed site or a ringed space. The functor `- ⊗ᴸ ℱ[0]` is the total left
derived functor of the termwise tensor product with `ℱ`. So the derived tensor product gives a value
of `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring`, by which Tor amplitude is
defined.

## Main definitions

* `CochainComplex.KFlatBifunctor.totalSingleNatIso`
* `DCAG.DerivedTensor.RingedSite.sheafTensorComparison`
* `AlgebraicGeometry.RingedSpace.canonicalCertifiedDerivedSheafTensoring`

## Main results

* `DCAG.DerivedTensor.RingedSite.isLeftDerivedFunctor_sheafTensorComparison`

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect AlgebraicGeometry

universe d u

/-! ### A bifunctor against a second factor in degree zero, naturally in the first -/

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
  (M : B)

/-- The isomorphism of the complex `F(K, M)` with the total complex of `F(K, M[0])`, natural in `K`.
-/
def totalSingleNatIso :
    (F.flip.obj M).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj ((CochainComplex.singleFunctor B 0).obj M) :=
  (NatIso.ofComponents (fun K ↦ totalSingleIso F K M)
    fun f ↦ totalSingleIso_hom_naturality F f M).symm

/-- The inverse of `totalSingleNatIso` is natural in the complex. -/
lemma totalSingleNatIso_inv_naturality {K K' : CochainComplex A ℤ} (f : K ⟶ K') :
    HomologicalComplex.mapBifunctorMap f (𝟙 ((CochainComplex.singleFunctor B 0).obj M)) F
        (ComplexShape.up ℤ) ≫ (totalSingleNatIso F M).inv.app K' =
      (totalSingleNatIso F M).inv.app K ≫
        ((F.flip.obj M).mapHomologicalComplex (ComplexShape.up ℤ)).map f :=
  (totalSingleNatIso F M).inv.naturality f

end CochainComplex.KFlatBifunctor

namespace DCAG.DerivedTensor.RingedSite

/-! ### From the homotopy category to the category of complexes -/

section Transfer

open CategoryTheory.Functor CategoryTheory.LeftDerivedByResolutions

universe w

/-- Let `α` be a natural transformation from a functor on the derived category to a functor on the
homotopy category. If `α` is invertible at `X` and `Y`, the second functor maps every
quasi-isomorphism `X ⟶ Y` to an isomorphism. -/
private lemma isIso_map_of_isIso_app {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]
    {H : Type*} [Category H] {Uh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H}
    {G : DerivedCategory C ⥤ H} (α : DerivedCategory.Qh ⋙ G ⟶ Uh)
    {X Y : HomotopyCategory C (ComplexShape.up ℤ)} (s : X ⟶ Y)
    (hs : HomotopyCategory.quasiIso C (ComplexShape.up ℤ) s) [IsIso (α.app X)] [IsIso (α.app Y)] :
    IsIso (Uh.map s) := by
  have : IsIso (DerivedCategory.Qh.map s) := (DerivedCategory.isIso_Qh_map_iff s).2 hs
  rw [← isIso_comp_left_iff (α.app X), ← α.naturality s]
  dsimp only [Functor.comp_map]
  infer_instance

/-- Let `β : Q ⋙ G ⟶ U` be a natural transformation, where `U` factors through the homotopy
category. If `β` is an isomorphism on a class of complexes that resolve all complexes, then `G` is
the total left derived functor of `U` ([Stacks, Tag 06Y6]). -/
private lemma isLeftDerivedFunctor_of_isIso_on_resolutions_Q
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty (CochainComplex C ℤ))
    (hP : ∀ K : CochainComplex C ℤ, ∃ (L : CochainComplex C ℤ) (_ : P L) (s : L ⟶ K),
      QuasiIso s)
    {H : Type*} [Category H]
    (U : CochainComplex C ℤ ⥤ H)
    (Uh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
    (e : HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ Uh ≅ U)
    (G : DerivedCategory C ⥤ H)
    (β : DerivedCategory.Q ⋙ G ⟶ U)
    (hβ : ∀ K : CochainComplex C ℤ, P K → IsIso (β.app K)) :
    G.IsLeftDerivedFunctor β (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  let Qu := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let q := DerivedCategory.quotientCompQhIso C
  let T := (whiskeringLeft _ _ H).obj Qu
  have : T.Full := inferInstanceAs
    ((whiskeringLeft _ _ H).obj (Quotient.functor (_root_.homotopic C (.up ℤ)))).Full
  let α₀ : Qu ⋙ (DerivedCategory.Qh ⋙ G) ⟶ Qu ⋙ Uh :=
    whiskerRight q.hom G ≫ β ≫ e.inv
  let α : DerivedCategory.Qh ⋙ G ⟶ Uh := T.preimage α₀
  have hα₀ : whiskerLeft Qu α = α₀ := T.map_preimage α₀
  have hres : ∀ X : HomotopyCategory C (ComplexShape.up ℤ),
      ∃ (Y : HomotopyCategory C (ComplexShape.up ℤ)) (_ : P Y.as) (s : Y ⟶ X),
        HomotopyCategory.quasiIso C (ComplexShape.up ℤ) s := fun X ↦
    let ⟨L, hL, s, hs⟩ := hP X.as
    ⟨Qu.obj L, hL, Qu.map s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  have hα : ∀ X : HomotopyCategory C (ComplexShape.up ℤ), P X.as → IsIso (α.app X) := by
    intro X hX
    rw [show α.app X = α₀.app X.as from NatTrans.congr_app hα₀ X.as]
    dsimp [α₀]
    have h : IsIso (e.inv.app X.as) := inferInstance
    exact IsIso.comp_isIso' (G.mapIso (q.app X.as)).isIso_hom (IsIso.comp_isIso' (hβ X.as hX) h)
  have hUh : ∀ {X Y} (s : X ⟶ Y), HomotopyCategory.quasiIso C (ComplexShape.up ℤ) s →
      P X.as → P Y.as → IsIso (Uh.map s) := fun {X Y} s hs hX hY ↦
    have := hα X hX
    have := hα Y hY
    isIso_map_of_isIso_app α s hs
  have := isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (fun X ↦ P X.as) hres Uh hUh DerivedCategory.Qh G α hα
  exact DCAG.TorAmplitude.isLeftDerivedFunctor_of_homotopyCategory U Uh e G α β hα₀

end Transfer

/-! ### The universal property on a ringed site -/

section RingedSite

open DCAG.SheafOfModules.Tensor CochainComplex.KFlatBifunctor

universe uc

variable {Cs : Type uc} [SmallCategory.{uc} Cs] {J : GrothendieckTopology Cs}
  (R : Sheaf J CommRingCat.{uc})
  [HasSheafify J AddCommGrpCat.{uc}] [J.WEqualsLocallyBijective AddCommGrpCat.{uc}]
  [HasDerivedCategory.{d} (Modules R)]
  [(sheafTensor.{_, _, _, uc, uc} R).Additive]
  [∀ M, ((sheafTensor.{_, _, _, uc, uc} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor R) (ComplexShape.up ℤ)]

/-- The termwise tensor product with `ℱ`, from the homotopy category to the derived category. -/
private def termwiseSheafTensorHomotopy (F : Modules R) :
    HomotopyCategory (Modules R) (ComplexShape.up ℤ) ⥤ DerivedCategory (Modules R) :=
  ((sheafTensor R).flip.obj F).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- On complexes, `termwiseSheafTensorHomotopy` is the termwise tensor product with `ℱ`. -/
private def quotientCompTermwiseSheafTensorIso (F : Modules R) :
    HomotopyCategory.quotient (Modules R) (ComplexShape.up ℤ) ⋙
        termwiseSheafTensorHomotopy R F ≅
      ((sheafTensor R).flip.obj F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Functor.isoWhiskerRight
      (((sheafTensor R).flip.obj F).mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft
      (((sheafTensor R).flip.obj F).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso (Modules R))

variable (T : DerivedTensorProduct.{d, uc} R)

/-- The morphism `K ⊗ᴸ ℱ[0] ⟶ K ⊗ ℱ` is natural in the complex `K`. -/
lemma sheafTensorComparison_naturality (F : Modules R)
    {K K' : CochainComplex (Modules R) ℤ} (f : K ⟶ K') :
    (T.tensor.map (DerivedCategory.Q.map f)).app
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (Modules R) 0).obj F)) ≫
        T.toTensor K' ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫
          DerivedCategory.Q.map ((totalSingleNatIso (sheafTensor R) F).inv.app K') =
      (T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫
          DerivedCategory.Q.map ((totalSingleNatIso (sheafTensor R) F).inv.app K)) ≫
        DerivedCategory.Q.map
          ((((sheafTensor R).flip.obj F).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have h := T.toTensor_naturality f (𝟙 ((CochainComplex.singleFunctor (Modules R) 0).obj F))
  have hν := totalSingleNatIso_inv_naturality (sheafTensor R) F f
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [h]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (fun z ↦
    T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫ z)
    (DerivedCategory.Q.map_comp _ _).symm) ?_
  refine Eq.trans (congrArg (fun z ↦
    T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫
      DerivedCategory.Q.map z) hν) ?_
  exact congrArg (fun z ↦
    T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫ z)
    (DerivedCategory.Q.map_comp _ _)

/-- The canonical morphism `K ⊗ᴸ ℱ[0] ⟶ K ⊗ ℱ` to the termwise tensor product, natural in the
complex `K`. -/
def sheafTensorComparison (F : Modules R) :
    DerivedCategory.Q ⋙ T.tensor.flip.obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (Modules R) 0).obj F)) ⟶
      ((sheafTensor R).flip.obj F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q where
  app K := T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F) ≫
    DerivedCategory.Q.map ((totalSingleNatIso (sheafTensor R) F).inv.app K)
  naturality _ _ f := sheafTensorComparison_naturality R T F f

/-- The functor `- ⊗ᴸ ℱ[0]` is the total left derived functor of the termwise tensor product with
`ℱ`. -/
theorem isLeftDerivedFunctor_sheafTensorComparison (F : Modules R) :
    (T.tensor.flip.obj
        (DerivedCategory.Q.obj
          ((CochainComplex.singleFunctor (Modules R) 0).obj F))).IsLeftDerivedFunctor
      (sheafTensorComparison R T F)
      (HomologicalComplex.quasiIso (Modules R) (ComplexShape.up ℤ)) :=
  isLeftDerivedFunctor_of_isIso_on_resolutions_Q
    (fun K ↦ DCAG.SheafOfModules.IsKFlat R K)
    (fun K ↦ by
      obtain ⟨P, p, hP, hp⟩ := exists_kFlat_quasiIso R K
      exact ⟨P, hP, p, hp⟩)
    _ (termwiseSheafTensorHomotopy R F) (quotientCompTermwiseSheafTensorIso R F) _
    (sheafTensorComparison R T F)
    (fun K hK ↦ by
      have h1 : IsIso (T.toTensor K ((CochainComplex.singleFunctor (Modules R) 0).obj F)) := by
        rw [T.toTensor_eq_comparisonLeft K _ hK]
        infer_instance
      have h2 : IsIso (DerivedCategory.Q.map
        ((totalSingleNatIso (sheafTensor R) F).inv.app K)) := inferInstance
      exact IsIso.comp_isIso' h1 h2)

end RingedSite

end DCAG.DerivedTensor.RingedSite

/-! ### The derived tensor product on a ringed space -/

namespace AlgebraicGeometry.RingedSpace

open DCAG.Cohomology.TorAmplitude DCAG.SheafOfModules.Tensor
open DCAG.DerivedTensor.RingedSite

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- The derived category of `𝒪_X`-modules, for the category of modules over the sheaf of commutative
rings. -/
local instance hasDerivedCategoryModules : HasDerivedCategory.{d} (Modules X.sheaf) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u, u} X))

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

/-- The total complexes of the tensor products of complexes of `𝒪_X`-modules exist. -/
local instance hasMapBifunctorSheafTensor :
    ∀ K₁ K₂ : CochainComplex (Modules X.sheaf) ℤ,
      HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.sheaf) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := Opens.grothendieckTopology X.carrier) X.sheaf

/-- The tensor product and the derived tensor product of `𝒪_X`-modules, with the second as the left
derived functor of the first. -/
def canonicalCertifiedDerivedSheafTensoring :
    CertifiedDerivedSheafTensoring.{d, u} X where
  tensor := sheafTensor X.sheaf
  additive F := Functor.flip_obj_additive (sheafTensor X.sheaf) F
  derivedTensor := (derTensor X).tensor
  comparison F := sheafTensorComparison X.sheaf (derTensor X) F
  isLeftDerived F := isLeftDerivedFunctor_sheafTensorComparison X.sheaf (derTensor X) F

/-- The derived tensor products on the open subspaces of a ringed space. -/
def canonicalCertifiedDerivedSheafTensoringFamily (Y : RingedSpace.{u, u})
    [∀ U : Opens Y.carrier,
      HasDerivedCategory.{d} (OXMod.{u, u} (Y.restrict U.isOpenEmbedding))] :
    ∀ U : Opens Y.carrier,
      CertifiedDerivedSheafTensoring.{d, u} (Y.restrict U.isOpenEmbedding) :=
  fun U ↦ canonicalCertifiedDerivedSheafTensoring (Y.restrict U.isOpenEmbedding)

end AlgebraicGeometry.RingedSpace

end
