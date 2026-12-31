/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness

/-!
# Right derived functors by injective resolutions and on derived categories

Let `F` be an additive functor between abelian categories, the source with enough injectives. The
cohomology of its total right derived functor on objects agrees with its right derived functors
defined by injective resolutions, and both commute with exact functors.

## Main definitions

* `rightDerivedPostcomposeIso`: an exact functor commutes with right derived functors.
* `derivedPlusToStandard`: the two definitions of `RⁿF` agree, naturally.
* `postcomposeHomologyIso`: an exact functor commutes with the cohomology of a total right derived
  functor on bounded below complexes.
* `resolutionDerivedIso`: an object in degree zero is isomorphic in the bounded below derived
  category to every injective resolution of it.

## References

* [The Stacks Project, Tag 05U4](https://stacks.math.columbia.edu/tag/05U4)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Cohomology.HigherDirectImagePresheaf

/-- An exact functor commutes with the ordinary right derived functors. -/
@[no_expose] noncomputable def rightDerivedPostcomposeIso
    {A B E : Type*} [Category A] [Category B] [Category E]
    [Abelian A] [Abelian B] [Abelian E] [HasInjectiveResolutions A]
    {F : A ⥤ B} [F.Additive] (G : B ⥤ E) [G.Additive] [G.PreservesHomology]
    (n : ℕ) : F.rightDerived n ⋙ G ≅ (F ⋙ G).rightDerived n := by
  refine NatIso.ofComponents (fun X ↦ ?_) ?_
  · unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
      HomotopyCategory.homologyFunctor
    exact (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((injectiveResolutions A).obj X).as).sc n).mapHomologyIso G |>.symm
  · intro X Y f
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℕ)).map_surjective
      ((injectiveResolutions A).map f)
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    simp only [Functor.comp_map]
    rw [← hg]
    unfold HomotopyCategory.homologyFunctor
    dsimp [Functor.comp_map, Functor.mapHomotopyCategory,
      HomologicalComplex.homologyFunctor]
    exact ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g)) G

/-- The degreewise image of an isomorphism of additive functors, followed by the inclusion into the
homotopy category of all complexes. -/
noncomputable def mapHomotopyCategoryPlusCompιIsoOfIso
    {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι B ≅
      G.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι B := by
  refine NatIso.ofComponents (fun K ↦
    (HomotopyCategory.quotient B (ComplexShape.up ℤ)).mapIso
      ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K.obj.as)) ?_
  intro K L φ
  simp only [Functor.mapIso_hom]
  exact (NatTrans.mapHomotopyCategory e.hom (ComplexShape.up ℤ)).naturality
    ((HomotopyCategory.Plus.ι A).map φ)

/-- An isomorphism of additive functors induces one on bounded below homotopy categories. It differs
from `CategoryTheory.Functor.mapHomotopyCategoryPlusNatIso` in its construction. -/
@[no_expose] noncomputable def mapHomotopyCategoryPlusIsoOfIso
    {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapHomotopyCategoryPlus ≅ G.mapHomotopyCategoryPlus :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι B)
    (mapHomotopyCategoryPlusCompιIsoOfIso e)

/-- An isomorphism of additive functors induces one of total right derived functors, by
`mapHomotopyCategoryPlusIsoOfIso`. -/
@[no_expose] noncomputable def rightDerivedFunctorPlusNatIsoOfIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A)
    (Functor.isoWhiskerRight (mapHomotopyCategoryPlusIsoOfIso e)
      DerivedCategory.Plus.Qh)

/-- An isomorphism of additive functors induces one of their right derived functors on objects. -/
@[no_expose] noncomputable def rightDerivedPlusNatIsoOfIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (i : ℤ) :
    F.rightDerivedPlus i ≅ G.rightDerivedPlus i := by
  let S := DerivedCategory.Plus.singleFunctor A 0
  exact Functor.isoWhiskerLeft S
    (Functor.isoWhiskerRight (rightDerivedFunctorPlusNatIsoOfIso e)
      (DerivedCategory.Plus.homologyFunctor B i))

/-- The terms of the comparison between applying a functor and extending a complex by zero. -/
noncomputable def derivedMapExtendXIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type*} {c : ComplexShape ι} (F : A ⥤ B) [F.Additive]
    (K : HomologicalComplex A c) :
    ∀ o : Option ι, F.obj (HomologicalComplex.extend.X K o) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) o
  | some _ => Iso.refl _
  | none => (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).iso
      (HomologicalComplex.extend.isZero_X _ rfl)

/-- `derivedMapExtendXIso` is compatible with the differentials of the extended complexes. -/
private theorem derivedMapExtendXIso_d
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type*} {c : ComplexShape ι} (F : A ⥤ B) [F.Additive]
    (K : HomologicalComplex A c) (a b : Option ι) :
    (derivedMapExtendXIso F K a).hom ≫
        HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K) a b =
      F.map (HomologicalComplex.extend.d K a b) ≫ (derivedMapExtendXIso F K b).hom := by
  cases a <;> cases b
  · exact (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  · exact (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  · exact (HomologicalComplex.extend.isZero_X ((F.mapHomologicalComplex c).obj K)
      (i := none) rfl).eq_of_tgt _ _
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Applying an additive functor commutes with extending a complex by zero. -/
noncomputable def derivedMapExtendIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type*} {c : ComplexShape ι}
    (F : A ⥤ B) [F.Additive] (e : c.Embedding (ComplexShape.up ℤ))
    (K : HomologicalComplex A c) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (fun j ↦ derivedMapExtendXIso F K (e.r j))
    (by intro j k hjk; exact derivedMapExtendXIso_d F K (e.r j) (e.r k))

/-- `derivedMapExtendXIso` is natural in the complex. -/
private theorem derivedMapExtendXIso_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type*} {c : ComplexShape ι} (F : A ⥤ B) [F.Additive]
    {K L : HomologicalComplex A c} (φ : K ⟶ L) (o : Option ι) :
    F.map (HomologicalComplex.extend.mapX φ o) ≫ (derivedMapExtendXIso F L o).hom =
      (derivedMapExtendXIso F K o).hom ≫
        HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map φ) o := by
  cases o with
  | none => exact (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl)).eq_of_src _ _
  | some k =>
    dsimp [derivedMapExtendXIso, HomologicalComplex.extend.mapX, HomologicalComplex.extend.X]
    simp

/-- `derivedMapExtendIso` is natural in the complex. -/
theorem derivedMapExtendIso_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {K L : CochainComplex A ℕ} (φ : K ⟶ L) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) ≫
        (derivedMapExtendIso F ComplexShape.embeddingUpNat L).hom =
      (derivedMapExtendIso F ComplexShape.embeddingUpNat K).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ)
          ComplexShape.embeddingUpNat := by
  ext j
  exact derivedMapExtendXIso_naturality F φ (ComplexShape.embeddingUpNat.r j)

/-- The value of `HomologicalComplex.homologyFunctor` at a complex is its homology. As an explicit
isomorphism it keeps the two forms of the object apart in the comparisons below. -/
noncomputable def homologyFunctorObjIso
    {B : Type*} [Category* B] [Abelian B] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex B c) (i : ι) :
    (HomologicalComplex.homologyFunctor B c i).obj K ≅ K.homology i :=
  Iso.refl _

/-- `homologyFunctorObjIso` is natural in the complex. -/
theorem homologyFunctorObjIso_hom_naturality
    {B : Type*} [Category* B] [Abelian B] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex B c} (f : K ⟶ L) (i : ι) :
    (HomologicalComplex.homologyFunctor B c i).map f ≫ (homologyFunctorObjIso L i).hom =
      (homologyFunctorObjIso K i).hom ≫ HomologicalComplex.homologyMap f i := by
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The homology of the image of the extension by zero of a complex is the homology of the image of
the complex. -/
noncomputable def extendedHomologyTailIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  HomologicalComplex.homologyMapIso
      (derivedMapExtendIso F ComplexShape.embeddingUpNat K) (n : ℤ) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by simp))

/-- `extendedHomologyTailIso` is natural in the complex. -/
private theorem extendedHomologyTailIso_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] {K L : CochainComplex A ℕ} (φ : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        (extendedHomologyTailIso F L n).hom =
      (extendedHomologyTailIso F K n).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ) n := by
  have h := congrArg (fun g ↦ HomologicalComplex.homologyMap g (n : ℤ))
    (derivedMapExtendIso_naturality F φ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  simp only [extendedHomologyTailIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom]
  rw [reassoc_of% h, HomologicalComplex.extendHomologyIso_hom_naturality,
    ← Category.assoc]

/-- The cohomology in the derived category of the image of the extension by zero of a complex is the
homology of the image of the complex. -/
noncomputable def extendedHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℕ) (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient B (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj
            (K.extend ComplexShape.embeddingUpNat)))) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (DerivedCategory.homologyFunctor B (n : ℤ)).mapIso
      ((DerivedCategory.quotientCompQhIso B).app ((F.mapHomologicalComplex _).obj
        (K.extend ComplexShape.embeddingUpNat))) ≪≫
    ((DerivedCategory.homologyFunctorFactors B (n : ℤ)).app
      ((F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat))) ≪≫
    homologyFunctorObjIso
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat))
      (n : ℤ) ≪≫
    extendedHomologyTailIso F K n

/-- `extendedHomologyIso` is natural in the complex. -/
theorem extendedHomologyIso_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).map
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient B (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map
            (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)))) ≫
        (extendedHomologyIso F L n).hom =
      (extendedHomologyIso F K n).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ) n := by
  let ψ := (F.mapHomologicalComplex (.up ℤ)).map
    (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)
  have h₁ := congrArg ((DerivedCategory.homologyFunctor B (n : ℤ)).map)
    ((DerivedCategory.quotientCompQhIso B).hom.naturality ψ)
  have h₂ := (DerivedCategory.homologyFunctorFactors B (n : ℤ)).hom.naturality ψ
  dsimp only [Functor.comp_map] at h₁ h₂
  simp only [Functor.map_comp] at h₁
  simp only [extendedHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  simp only [← Category.assoc]
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% homologyFunctorObjIso_hom_naturality]
  simp only [ψ]
  rw [extendedHomologyTailIso_naturality]

/-- The complex concentrated in degree zero, regarded as a bounded below complex. -/
noncomputable def singleCochainPlusFunctor
    {A : Type*} [Category A] [Abelian A] : A ⥤ CochainComplex.Plus A where
  obj M := ⟨(CochainComplex.singleFunctor A 0).obj M, 0, inferInstance⟩
  map f := ⟨(CochainComplex.singleFunctor A 0).map f⟩
  map_id M := by ext; simp
  map_comp f g := by ext; simp

/-- The two constructions of a single complex in the bounded below homotopy category agree. -/
noncomputable def singlePlusToCochainQuotientIso
    {A : Type*} [Category A] [Abelian A] :
    HomotopyCategory.Plus.singleFunctor A 0 ≅
      singleCochainPlusFunctor (A := A) ⋙ HomotopyCategory.Plus.quotient A := by
  apply Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι A)
  calc
    _ ≅ HomotopyCategory.singleFunctor A 0 :=
      HomotopyCategory.Plus.singleFunctorCompιIso A 0
    _ ≅ CochainComplex.singleFunctor A 0 ⋙
        HomotopyCategory.quotient A (ComplexShape.up ℤ) :=
      HomotopyCategory.singleFunctorPostcompQuotientIso A 0
    _ ≅ singleCochainPlusFunctor (A := A) ⋙
        HomotopyCategory.Plus.quotient A ⋙ HomotopyCategory.Plus.ι A :=
      Functor.isoWhiskerLeft (singleCochainPlusFunctor (A := A))
        (HomotopyCategory.Plus.quotientCompιIso A).symm

/-- An injective resolution of `M`, extended by zero into a bounded below cochain complex. -/
noncomputable def resolutionCochainPlus
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    CochainComplex.Plus A :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

/-- Every term of `resolutionCochainPlus I` is injective. -/
instance resolutionCochainPlus_injective
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) (j : ℤ) :
    Injective ((resolutionCochainPlus I).obj.X j) := by
  dsimp only [resolutionCochainPlus]
  infer_instance

/-- The quasi-isomorphism from `M` in degree zero to the extension by zero of an injective
resolution of `M`. -/
noncomputable def resolutionSingleHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (CochainComplex.singleFunctor A 0).obj M ⟶
      I.cocomplex.extend ComplexShape.embeddingUpNat :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
    HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat

/-- `resolutionSingleHom` is a quasi-isomorphism. -/
instance resolutionSingleHom_quasiIso
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    QuasiIso (resolutionSingleHom I) := by
  dsimp only [resolutionSingleHom]
  infer_instance

/-- `resolutionSingleHom`, read as a morphism of bounded below cochain complexes. -/
noncomputable def resolutionSinglePlusHom
    {A : Type*} [Category* A] [Abelian A] {M : A} (I : InjectiveResolution M) :
    (singleCochainPlusFunctor (A := A)).obj M ⟶ resolutionCochainPlus I :=
  ⟨resolutionSingleHom I⟩

/-- `resolutionSinglePlusHom` becomes invertible in the bounded below derived category. -/
theorem resolutionSinglePlusHom_qh_isIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) :=
  Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff (resolutionSingleHom I)).2
      (inferInstanceAs (QuasiIso (resolutionSingleHom I))))

/-- In the bounded below derived category, `M` in degree zero is isomorphic to every injective
resolution of `M`. -/
noncomputable def resolutionDerivedIso
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M : A}
    (I : InjectiveResolution M) :
    (DerivedCategory.Plus.singleFunctor A 0).obj M ≅
      DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  (Functor.singleFunctorPlusIsoCompQh (A := A) 0).app M ≪≫
    Functor.mapIso DerivedCategory.Plus.Qh
      ((singlePlusToCochainQuotientIso (A := A)).app M) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)))
      (resolutionSinglePlusHom_qh_isIso I)

/-- The value at `M` of the right derived functor on derived categories is the cohomology of the
image of an injective resolution of `M`. -/
noncomputable def derivedPlusResolutionHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    (F.rightDerivedPlus (n : ℤ)).obj M ≅
      (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).obj
        ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
          ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))) :=
  (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).mapIso
    (F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm)

/-- The two definitions of `RⁿF(M)` agree, compared through an injective resolution `I` of `M`. -/
noncomputable def derivedPlusToStandardObjOfResolution
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    (F.rightDerivedPlus (n : ℤ)).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusResolutionHomologyIso F I n ≪≫
    extendedHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm

/-- The two definitions of `RⁿF(M)` agree, compared through the chosen injective resolution. -/
noncomputable def derivedPlusToStandardObj
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (M : A) (n : ℕ) :
    (F.rightDerivedPlus (n : ℤ)).obj M ≅ (F.rightDerived n).obj M :=
  derivedPlusToStandardObjOfResolution F (injectiveResolution M) n

/-- `HomologicalComplex.extendSingleIso` is natural in the object. -/
private theorem extendSingleIso_hom_naturality
    {A : Type*} [Category A] [Abelian A] {M N : A} (f : M ⟶ N) :
    HomologicalComplex.extendMap ((CochainComplex.single₀ A).map f)
        ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat N 0 0
        (by simp)).hom =
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0
      (by simp)).hom ≫
      (CochainComplex.singleFunctor A 0).map f := by
  apply HomologicalComplex.to_single_hom_ext
  simp [HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = 0 by simp),
    HomologicalComplex.extendSingleIso, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.single_map_f_self,
    Category.assoc]
  dsimp [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    CochainComplex.single₀, HomologicalComplex.single,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  simp

/-- The inverse of `HomologicalComplex.extendSingleIso` is natural in the object. -/
private theorem extendSingleIso_inv_naturality
    {A : Type*} [Category A] [Abelian A] {M N : A} (f : M ⟶ N) :
    (CochainComplex.singleFunctor A 0).map f ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat N 0 0 (by simp)).inv =
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
        HomologicalComplex.extendMap ((CochainComplex.single₀ A).map f)
          ComplexShape.embeddingUpNat := by
  apply (cancel_mono
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat N 0 0 (by simp)).hom).1
  calc
    _ = (CochainComplex.singleFunctor A 0).map f := by simp [Category.assoc]
    _ = (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).hom ≫
            (CochainComplex.singleFunctor A 0).map f := by simp
    _ = (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 (by simp)).inv ≫
          (HomologicalComplex.extendMap ((CochainComplex.single₀ A).map f)
            ComplexShape.embeddingUpNat ≫
              (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat N 0 0
                (by simp)).hom) := by
          rw [extendSingleIso_hom_naturality]
    _ = _ := by simp [Category.assoc]

/-- `resolutionSinglePlusHom` is natural along a lift `φ` of `f` to the injective resolutions. -/
private theorem resolutionSinglePlusHom_naturality
    {A : Type*} [Category* A] [Abelian A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι ≫ φ = (CochainComplex.single₀ A).map f ≫ J.ι) :
    resolutionSinglePlusHom I ≫ (⟨HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat⟩ :
        resolutionCochainPlus I ⟶ resolutionCochainPlus J) =
      (singleCochainPlusFunctor (A := A)).map f ≫ resolutionSinglePlusHom J := by
  have hres : resolutionSingleHom I ≫ HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat =
      (CochainComplex.singleFunctor A 0).map f ≫ resolutionSingleHom J := by
    dsimp only [resolutionSingleHom]
    rw [Category.assoc, ← HomologicalComplex.extendMap_comp, comm,
      HomologicalComplex.extendMap_comp, ← Category.assoc, ← Category.assoc,
      extendSingleIso_inv_naturality]
  ext j
  exact HomologicalComplex.congr_hom hres j

/-- `resolutionDerivedIso` is natural along a lift `φ` of `f` to the injective resolutions. -/
private theorem resolutionDerivedIso_hom_naturality
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι ≫ φ = (CochainComplex.single₀ A).map f ≫ J.ι) :
    (DerivedCategory.Plus.singleFunctor A 0).map f ≫ (resolutionDerivedIso J).hom =
      (resolutionDerivedIso I).hom ≫ DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map
          (⟨HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat⟩ :
            resolutionCochainPlus I ⟶ resolutionCochainPlus J)) := by
  have hε := congrArg DerivedCategory.Plus.Qh.map
    ((singlePlusToCochainQuotientIso (A := A)).hom.naturality f)
  have hq := congrArg
    (fun g ↦ DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient A).map g))
    (resolutionSinglePlusHom_naturality f I J φ comm)
  simp only [Functor.map_comp] at hε hq
  simp only [resolutionDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom,
    Category.assoc]
  rw [reassoc_of% (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.naturality f,
    reassoc_of% hε]
  congr 2
  exact hq.symm

/-- `derivedPlusResolutionHomologyIso` is natural along a lift `φ` of `f` to the injective
resolutions. -/
private theorem derivedPlusResolutionHomologyIso_hom_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (n : ℕ) {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι ≫ φ = (CochainComplex.single₀ A).map f ≫ J.ι) :
    (F.rightDerivedPlus (n : ℤ)).map f ≫ (derivedPlusResolutionHomologyIso F J n).hom =
      (derivedPlusResolutionHomologyIso F I n).hom ≫
        (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map
          ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
            ((HomotopyCategory.Plus.quotient A).map
              (⟨HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat⟩ :
                resolutionCochainPlus I ⟶ resolutionCochainPlus J))) := by
  let qφ := (HomotopyCategory.Plus.quotient A).map
    (⟨HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat⟩ :
      resolutionCochainPlus I ⟶ resolutionCochainPlus J)
  let uI := F.rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I))
  let uJ := F.rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus J))
  have hu : F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map qφ) ≫ inv uJ =
      inv uI ≫ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map qφ := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (F.rightDerivedFunctorPlusUnith.naturality qφ).symm
  have h : F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map f) ≫
        (F.rightDerivedFunctorPlus.map (resolutionDerivedIso J).hom ≫ inv uJ) =
      (F.rightDerivedFunctorPlus.map (resolutionDerivedIso I).hom ≫ inv uI) ≫
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map qφ := by
    rw [← Category.assoc, ← Functor.map_comp, resolutionDerivedIso_hom_naturality f I J φ comm,
      Functor.map_comp, Category.assoc, hu, Category.assoc]
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg (DerivedCategory.Plus.homologyFunctor B (n : ℤ)).map h).trans
      (Functor.map_comp _ _ _))

/-- A composite of isomorphisms that ends with an inverse, followed by that isomorphism. -/
private theorem trans_trans_symm_hom_comp {C : Type*} [Category* C] {X Y Z W : C}
    (a : X ≅ Y) (b : Y ≅ Z) (c : W ≅ Z) :
    (a ≪≫ b ≪≫ c.symm).hom ≫ c.hom = a.hom ≫ b.hom := by simp

/-- `derivedPlusToStandardObjOfResolution` is natural, for all injective resolutions. -/
private theorem derivedPlusToStandardObjOfResolution_naturality_aux
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (n : ℕ) {M N : A} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (F.rightDerivedPlus (n : ℤ)).map f ≫ (derivedPlusToStandardObjOfResolution F J n).hom =
      (derivedPlusToStandardObjOfResolution F I n).hom ≫ (F.rightDerived n).map f := by
  let φ := InjectiveResolution.desc f J I
  have comm := InjectiveResolution.desc_commutes f J I
  have hObj {X : A} (R : InjectiveResolution X) :
      (derivedPlusToStandardObjOfResolution F R n).hom ≫ (R.isoRightDerivedObj F n).hom =
        (derivedPlusResolutionHomologyIso F R n).hom ≫ (extendedHomologyIso F R.cocomplex n).hom :=
    trans_trans_symm_hom_comp _ _ _
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero f J I
  rw [← cancel_mono (J.isoRightDerivedObj F n).hom, Category.assoc, Category.assoc,
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ F n, hObj, ← Category.assoc,
    hObj]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (extendedHomologyIso F J.cocomplex n).hom)
      (derivedPlusResolutionHomologyIso_hom_naturality F n f I J φ comm)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      (extendedHomologyIso_naturality F φ n)).trans (Category.assoc _ _ _).symm

/-- `derivedPlusToStandardObj` is natural in the object. -/
private theorem derivedPlusToStandardObj_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (n : ℕ) {M N : A} (f : M ⟶ N) :
    (F.rightDerivedPlus (n : ℤ)).map f ≫ (derivedPlusToStandardObj F N n).hom =
      (derivedPlusToStandardObj F M n).hom ≫ (F.rightDerived n).map f :=
  derivedPlusToStandardObjOfResolution_naturality_aux F n f _ _

/-- The definitions of `RⁿF` by derived categories and by injective resolutions agree, naturally in
the object. -/
noncomputable def derivedPlusToStandard
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (n : ℕ) : F.rightDerivedPlus (n : ℤ) ≅ F.rightDerived n :=
  NatIso.ofComponents (fun M ↦ derivedPlusToStandardObj F M n)
    (by intro M N f; exact derivedPlusToStandardObj_naturality F n f)

/-- Cohomology after applying an additive functor to a bounded below homotopy complex. -/
@[no_expose] noncomputable def homotopyHomology
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] (i : ℤ) : HomotopyCategory.Plus A ⥤ B :=
  HomotopyCategory.Plus.ι A ⋙ F.mapHomotopyCategory (.up ℤ) ⋙
    HomotopyCategory.homologyFunctor B (.up ℤ) i

/-- Cohomology on the homotopy category agrees with cohomology after localization. -/
@[no_expose] noncomputable def homotopyHomologyIso
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) [F.Additive] (i : ℤ) :
    homotopyHomology F i ≅ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙
      DerivedCategory.Plus.homologyFunctor B i := by
  change (HomotopyCategory.Plus.ι A ⋙ F.mapHomotopyCategory (.up ℤ)) ⋙
      HomotopyCategory.homologyFunctor B (.up ℤ) i ≅ _
  exact Functor.isoWhiskerLeft
    (HomotopyCategory.Plus.ι A ⋙ F.mapHomotopyCategory (.up ℤ))
    (DerivedCategory.homologyFunctorFactorsh B i).symm

/-- The comparison from cohomology of a complex to cohomology of its derived image. -/
@[no_expose] noncomputable def homologyDerivedUnit
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (i : ℤ) :
    homotopyHomology F i ⟶ DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B i :=
  (homotopyHomologyIso F i).hom ≫
    Functor.whiskerRight F.rightDerivedFunctorPlusUnith
      (DerivedCategory.Plus.homologyFunctor B i)

/-- After postcomposition with an arbitrary functor `G`, the cohomology of the total right
derived functor of `F` is the right derived functor of `homotopyHomology F i ⋙ G`. -/
private theorem homologyDerivedUnit_isDerived
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] (i : ℤ) (G : B ⥤ E) :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B i ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (homologyDerivedUnit F i) G)
        (HomotopyCategory.Plus.quasiIso A) := by
  apply (HomotopyCategory.Plus.localizerMorphism_derives
    (homotopyHomology F i ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  dsimp [homologyDerivedUnit]
  infer_instance

/-- Exact postcomposition commutes with cohomology on the homotopy category. -/
@[no_expose] noncomputable def homotopyHomologyPostIso
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] [G.PreservesHomology]
    (i : ℤ) : homotopyHomology (F ⋙ G) i ≅ homotopyHomology F i ⋙ G := by
  refine NatIso.ofComponents (fun K ↦ ?_) ?_
  · unfold homotopyHomology HomotopyCategory.homologyFunctor
    exact (((F.mapHomologicalComplex (.up ℤ)).obj K.obj.as).sc i).mapHomologyIso G
  intro K L φ
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective φ.hom
  dsimp [homotopyHomology]
  rw [← hg]
  unfold HomotopyCategory.homologyFunctor
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor B (.up ℤ) i).map
      ((F.mapHomologicalComplex (.up ℤ)).map g)) G

/-- Exact postcomposition commutes with cohomology of total right derived functors. -/
@[no_expose] noncomputable def postcomposeHomologyIso
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E]
    [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] [G.PreservesHomology]
    (i : ℤ) : (F ⋙ G).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E i ≅
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B i ⋙ G := by
  letI : (F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B i ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (homologyDerivedUnit F i) G)
        (HomotopyCategory.Plus.quasiIso A) := by
    exact homologyDerivedUnit_isDerived F i G
  letI : ((F ⋙ G).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor E i).IsRightDerivedFunctor
      (homologyDerivedUnit (F ⋙ G) i)
        (HomotopyCategory.Plus.quasiIso A) := by
    apply (HomotopyCategory.Plus.localizerMorphism_derives
      (homotopyHomology (F ⋙ G) i)).isRightDerivedFunctor_of_isIso
    intro K
    dsimp [homologyDerivedUnit]
    infer_instance
  exact Functor.rightDerivedNatIso _ _
    (homologyDerivedUnit (F ⋙ G) i)
    (Functor.whiskerRight (homologyDerivedUnit F i) G)
    (HomotopyCategory.Plus.quasiIso A) (homotopyHomologyPostIso F G i)

/-- The cohomology of the total right derived functor of `F` is the right derived functor of
`homotopyHomology F i`, with unit `homologyDerivedUnit F i`. -/
private theorem homologyDerivedUnit_isDerived_self
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (i : ℤ) :
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B i).IsRightDerivedFunctor
      (homologyDerivedUnit F i) (HomotopyCategory.Plus.quasiIso A) := by
  exact homologyDerivedUnit_isDerived F i (𝟭 B)

attribute [local instance] homologyDerivedUnit_isDerived_self homologyDerivedUnit_isDerived

/-- Exact postcomposition commutes with the derived-category cohomology of objects. -/
@[no_expose] noncomputable def rightDerivedPlusPostcomposeIso
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    (G : B ⥤ E) [G.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G] (i : ℤ) :
    F.rightDerivedPlus i ⋙ G ≅ (F ⋙ G).rightDerivedPlus i := by
  letI : G.PreservesHomology := Functor.preservesHomologyOfExact G
  exact Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor A 0)
    (postcomposeHomologyIso F G i).symm

end DCAG.Cohomology.HigherDirectImagePresheaf
