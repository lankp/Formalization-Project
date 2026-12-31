/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/BoundedBelowComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
public import Preliminaries.Injectives.KInjective.FunctorialResolution
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Right derived functors on unbounded complexes with acyclic terms

Let `F : A ⥤ B` be an additive functor of abelian categories, where `A` is a Grothendieck category,
and `RF : D(A) ⥤ D(B)` a right derived functor of `F`. For a bounded below complex `K` of right
`F`-acyclic objects, `F(K) ⟶ RF(K)` is an isomorphism. A general complex `K` is compared with its
stupid truncations `σ_{≥ a} K`.

## Main results

* `DCAG.DerivedAcyclic.isTriangulated_of_isRightDerivedFunctor`: `RF` is triangulated.
* `DCAG.DerivedAcyclic.isIso_app_of_plus_of_rightAcyclic`: `F(K) ⟶ RF(K)` is an isomorphism for a
  bounded below complex `K` of right acyclic objects.
* `DCAG.DerivedAcyclic.isIso_homologyFunctor_map_termwise_stupidTrunc`: the morphism
  `F(σ_{≥ a} K) ⟶ F(K)` is an isomorphism on cohomology in degrees above `a`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.DerivedAcyclic

export CategoryTheory.Functor (stupidTruncTriangleh stupidTruncTriangleh_distinguished)

section Truncations

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]

/-- The inclusion `σ_{≥ a} K ⟶ K` is an isomorphism in degrees `≥ a`. -/
lemma isIso_ιStupidTrunc_f (K : CochainComplex A ℤ) (a i : ℤ) (hi : a ≤ i) :
    IsIso ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)).f i) :=
  K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE a)
    (i := (i - a).toNat) (by change a + ((i - a).toNat : ℤ) = i; lia)

/-- The complex `σ_{≥ a} K` is bounded below. -/
lemma plus_stupidTruncGE (K : CochainComplex A ℤ) (a : ℤ) :
    CochainComplex.plus A (K.stupidTrunc (ComplexShape.embeddingUpIntGE a)) := by
  refine ⟨a, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦ ?_⟩
  exact K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) i
    (by rw [ComplexShape.notMem_range_embeddingUpIntGE_iff]; lia)

end Truncations

/-- The complex `σ_{≤ a} K` lies in `D^{≤ a}`. -/
lemma isLE_stupidTruncLE {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (K : CochainComplex A ℤ) (a : ℤ) :
    (DerivedCategory.Q.obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntLE a))).IsLE a := by
  change DerivedCategory.TStructure.t.IsLE _ a
  refine ⟨K.stupidTrunc (ComplexShape.embeddingUpIntLE a), Iso.refl _,
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦ ?_⟩
  exact K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE a) i
    (by rw [ComplexShape.notMem_range_embeddingUpIntLE_iff]; lia)

/-- If `Hⁱ(K⟦a⟧) = 0`, then `Hᵃ⁺ⁱ(K) = 0`. -/
lemma isZero_homology_shift_of_isZero
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory C) (a i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor C i).obj
      ((shiftFunctor (DerivedCategory C) a).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor C (a + i)).obj K) :=
  h.of_iso (((DerivedCategory.homologyFunctor C 0).shiftIso a i (a + i) rfl).app K).symm

section RightDerived

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [Category* B] [Abelian B] [HasDerivedCategory B]

/-- If `A` has enough injectives, then the functor `K⁺(A) ⥤ D⁺(B)` of an additive functor `A ⥤ B`
has a pointwise right derived functor. -/
instance mapHomotopyCategoryPlus_hasPointwiseRightDerivedFunctor
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).hasPointwiseRightDerivedFunctor

/-- If `A` has enough injectives, then the functor `K⁺(A) ⥤ D⁺(B)` of an additive functor `A ⥤ B`
has a right derived functor. -/
instance mapHomotopyCategoryPlus_hasRightDerivedFunctor
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A) :=
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- A right derived functor `RF : D(A) ⥤ D(B)` of an additive functor `A ⥤ B` is triangulated if `A`
is a Grothendieck category. -/
theorem isTriangulated_of_isRightDerivedFunctor [IsGrothendieckAbelian A]
    (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    letI := Functor.IsRightDerivedFunctor.commShift RF α
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
    RF.IsTriangulated :=
  DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian A)
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) RF α

/-- If the terms of `K` are right `F`-acyclic, then so are those of `σ_{≥ a} K`. -/
lemma rightAcyclic_stupidTruncGE [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℤ)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) (a n : ℤ) :
    F.rightAcyclic ((K.stupidTrunc (ComplexShape.embeddingUpIntGE a)).X n) := by
  by_cases hn : ∃ i, (ComplexShape.embeddingUpIntGE a).f i = n
  · obtain ⟨i, hi⟩ := hn
    exact (NatTrans.isIso_app_iff_of_iso _ ((HomotopyCategory.Plus.singleFunctor A 0).mapIso
      (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE a) hi).symm)).1 (hacyclic n)
  · have := (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) n
      (by simpa using hn)).injective
    exact F.rightAcyclic_of_injective _

/-- The morphism of complexes `F(σ_{≥ a} K) ⟶ F(K)` is an isomorphism on cohomology in degrees above
`a`. -/
lemma isIso_homologyMap_map_ιStupidTrunc
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive]
    (K : CochainComplex A ℤ) (a q : ℤ) (ha : a < q) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a))) q) := by
  let g := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a))
  change IsIso (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℤ) q).map g))
  have key (i : ℤ) (hi : a ≤ i) : IsIso (g.f i) := by
    have := isIso_ιStupidTrunc_f K a i hi
    dsimp [g]
    infer_instance
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · change Epi (g.f ((ComplexShape.up ℤ).prev q))
    rw [CochainComplex.prev]
    have := key (q - 1) (by lia)
    infer_instance
  · exact key q (by lia)
  · change Mono (g.f ((ComplexShape.up ℤ).next q))
    rw [CochainComplex.next]
    have := key (q + 1) (by lia)
    infer_instance

omit [HasDerivedCategory A] in
/-- The morphism `F(σ_{≥ a} K) ⟶ F(K)` in `D(B)` is an isomorphism on cohomology in degrees above
`a`. -/
lemma isIso_homologyFunctor_map_termwise_stupidTrunc
    (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℤ)
    (a q : ℤ) (ha : a < q) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
          (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a))))) := by
  let g := K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)
  let e := (Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso B).symm) ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm _
  have h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g))) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors B q) _).2
      (isIso_homologyMap_map_ιStupidTrunc F K a q ha)
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor B q)) g).1 h

end RightDerived

section PlusToUnbounded

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category B] [Abelian B] [HasDerivedCategory B]

/-- If the terms of a bounded below complex `K` are right `F`-acyclic, then `F(K) ⟶ RF(K)` is an
isomorphism for each right derived functor `RF : D(A) ⥤ D(B)`. -/
@[sga "4½ Etat_0 4.2.3.2" "Bounded-below part"]
theorem isIso_app_of_plus_of_rightAcyclic
    [IsGrothendieckAbelian A] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (K : CochainComplex A ℤ) (hK : CochainComplex.plus A K)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) :
    IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
  have ⟨a, _⟩ := hK
  obtain ⟨J, _, s, hs⟩ := CochainComplex.Plus.exists_quasiIso_injective ⟨K, hK⟩ a
  let I := ((InjectiveObject.ι A).mapCochainComplexPlus.obj J).obj
  have hI (n : ℤ) : Injective (I.X n) := inferInstanceAs (Injective ((InjectiveObject.ι A).obj _))
  obtain ⟨b, _⟩ := ((InjectiveObject.ι A).mapCochainComplexPlus.obj J).property
  have : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective _
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian A)).2 _ RF α I
      (CochainComplex.isKInjective_of_injective I b)
  let f := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map s.hom
  have : IsIso (DerivedCategory.Qh.map f) := Localization.inverts _
    (HomotopyCategory.quasiIso A _) _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hs)
  have : QuasiIso s.hom := hs
  have : IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map f) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
        (F.quasiIso_mapHomologicalComplex_of_rightAcyclic s.hom hK ⟨b, ‹_›⟩ hacyclic
          fun n ↦ F.rightAcyclic_of_injective (I.X n)))
  have h : IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map f ≫
    α.app _) := inferInstance
  rw [α.naturality f] at h
  have : IsIso ((DerivedCategory.Qh ⋙ RF).map f) :=
    inferInstanceAs (IsIso (RF.map (DerivedCategory.Qh.map f)))
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Qh ⋙ RF).map f)

end PlusToUnbounded

end DCAG.DerivedAcyclic

end
