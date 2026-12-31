/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/PowerLift/KoszulPowerLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.KoszulSpreadingOut
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.PowerLift.KoszulTorsion
import all Preliminaries.MoreOnAlgebra.PowerLift.KoszulTorsion

/-!
# Lifting a degree-zero class along a Koszul complex on powers

Let `A` be a commutative ring, `f₁, …, f_r ∈ A`, and `E` an object of `D(A)` whose cohomology in the
degrees `-r + 1, …, 0` is `f_i`-power torsion for every `i`. Then every morphism `A[0] ⟶ E` factors
through the canonical morphism `A[0] ⟶ K(f₁^{e+1}, …, f_r^{e+1})` for some `e`. The proof is by
induction on `r`: the Koszul complex of `r + 1` elements is the cone of multiplication by the last
one on the Koszul complex of the others.

## Main results

* `DCAG.Koszul.PowerLift.exists_smul_koszulPowerUnit`
* `DCAG.Koszul.PowerLift.exists_koszulPower_lift_koszulCochain`

## References

* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks Project, Tag 0629](https://stacks.math.columbia.edu/tag/0629)
* [Stacks Project, Tag 0BKC](https://stacks.math.columbia.edu/tag/0BKC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ExteriorAlgebra

universe u w

namespace DCAG.Koszul.PowerLift

variable {A : Type u} [CommRing A]

/-! ### The canonical map from the ring, in degree zero -/

/-- In degree zero, the canonical map `A ⟶ K(f^{n+1})` sends `a` to `a` times the unit of the
exterior algebra. -/
private theorem koszulPowerUnitChain_f_zero_apply {r : ℕ} (f : Fin r → A) (n : ℕ) (a : A) :
    (AdicKoszul.koszulPowerUnitChain f n).f 0 a =
      a • (⟨ExteriorAlgebra.ιMulti A 0 (fun i ↦ Fin.elim0 i),
        Koszul.ιMulti_mem 0 (fun i ↦ Fin.elim0 i)⟩ : ⋀[A]^0 (Fin r → A)) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (_root_.koszulPowerComplexes_form_inverseSystem f))))).2.2.2.2.2.1 n a

/-- The canonical maps `A ⟶ K(f^{n+1})` are compatible with the transition maps. -/
private theorem koszulPowerUnitChain_transition {r : ℕ} (f : Fin r → A) (m n : ℕ) (h : n ≤ m) :
    AdicKoszul.koszulPowerUnitChain f m ≫ AdicKoszul.koszulPowerTransition f m n h =
      AdicKoszul.koszulPowerUnitChain f n :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec
      (_root_.koszulPowerComplexes_form_inverseSystem f))))).2.2.2.2.2.2.1 m n h

/-- The canonical map `A ⟶ K(f^{n+1})` is surjective in degree zero. -/
private theorem epi_koszulPowerUnitChain_f_zero {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Epi ((AdicKoszul.koszulPowerUnitChain f n).f 0) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  refine ⟨exteriorPower.zeroEquiv A (Fin r → A) x, ?_⟩
  have hx := koszulPowerUnitChain_f_zero_apply f n (exteriorPower.zeroEquiv A (Fin r → A) x)
  refine hx.trans ?_
  apply (exteriorPower.zeroEquiv A (Fin r → A)).injective
  rw [map_smul]
  change (exteriorPower.zeroEquiv A (Fin r → A) x) •
      (exteriorPower.zeroEquiv A (Fin r → A))
        (exteriorPower.ιMulti A 0 (fun i ↦ Fin.elim0 i)) = _
  rw [exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-! ### Morphisms out of the ring in degree zero -/

/-- The composite of two epimorphisms is an epimorphism. -/
private theorem epi_comp' {C : Type*} [Category C] {X Y Z : C} (g : X ⟶ Y) (h : Y ⟶ Z)
    (hg : Epi g) (hh : Epi h) : Epi (g ≫ h) :=
  @epi_comp _ _ _ _ _ _ hg _ hh

/-- The embedding `n ↦ -n` sends `0` to `0`. -/
private theorem embeddingDownNat_f_zero : ComplexShape.embeddingDownNat.f 0 = 0 := by
  simp only [ComplexShape.embeddingDownNat_f, CharP.cast_eq_zero, neg_zero]

/-- The Koszul complex, as a cochain complex, is zero in degree one. -/
private theorem isZero_koszulPowerCochain_X_one {r : ℕ} (g : Fin r → A) :
    IsZero (((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
      (Koszul.seqComplex g)).X 1) := by
  apply HomologicalComplex.isZero_extend_X (Koszul.seqComplex g)
    ComplexShape.embeddingDownNat 1
  intro j
  change -(j : ℤ) ≠ 1
  lia

/-- The term in degree zero of the Koszul complex as a cochain complex is its term in degree zero as
a chain complex. -/
private def koszulCochainXZeroIso {r : ℕ} (g : Fin r → A) :
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex g)).X 0 ≅ (Koszul.seqComplex g).X 0 :=
  HomologicalComplex.extendXIso (Koszul.seqComplex g) ComplexShape.embeddingDownNat
    (i := 0) (i' := 0) embeddingDownNat_f_zero

/-- The canonical map `A ⟶ K(f^{n+1})` in degree zero, from the term of the complex `A[0]`. -/
private def koszulPowerUnitZero {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj (ModuleCat.of A A)).X 0 ⟶
      (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)).hom ≫
    (AdicKoszul.koszulPowerUnitChain f n).f 0

/-- The map `koszulPowerUnitZero` is surjective. -/
private theorem epi_koszulPowerUnitZero {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Epi (koszulPowerUnitZero f n) :=
  epi_comp' _ _ (IsIso.epi_of_iso _) (epi_koszulPowerUnitChain_f_zero f n)

/-- The maps `koszulPowerUnitZero` are compatible with the transition maps. -/
private theorem koszulPowerUnitZero_transition {r : ℕ} (f : Fin r → A) (m n : ℕ) (h : n ≤ m) :
    koszulPowerUnitZero f m ≫ (AdicKoszul.koszulPowerTransition f m n h).f 0 =
      koszulPowerUnitZero f n :=
  (Category.assoc _ _ _).trans
    (congrArg (fun z ↦
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)).hom ≫ z)
      (((HomologicalComplex.comp_f (AdicKoszul.koszulPowerUnitChain f m)
            (AdicKoszul.koszulPowerTransition f m n h) 0).symm.trans
        (congrArg (fun ψ ↦ HomologicalComplex.Hom.f ψ 0)
          (koszulPowerUnitChain_transition f m n h)))))

/-- The component in degree zero of the canonical map `A[0] ⟶ K(f^{n+1})` of cochain complexes. -/
private theorem koszulPowerUnit_f_zero {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (AdicKoszul.koszulPowerUnit f n).f 0 =
      koszulPowerUnitZero f n ≫ (koszulCochainXZeroIso (fun i ↦ f i ^ (n + 1))).inv :=
  (HomologicalComplex.mkHomFromSingle_f _ _).trans (Category.assoc _ _ _).symm

/-- The canonical map `A[0] ⟶ K(f^{n+1})` is surjective in degree zero. -/
private theorem epi_koszulPowerUnit_f_zero {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Epi ((AdicKoszul.koszulPowerUnit f n).f 0) := by
  rw [koszulPowerUnit_f_zero]
  exact epi_comp' _ _ (epi_koszulPowerUnitZero f n) (IsIso.epi_of_iso _)

/-- The canonical map `A[0] ⟶ K(f^{n+1})` is surjective on `H⁰`. -/
private theorem epi_homologyMap_koszulPowerUnit {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Epi (HomologicalComplex.homologyMap (AdicKoszul.koszulPowerUnit f n) 0) := by
  set S := ((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
    (ModuleCat.of A A) with hS
  set Y := (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
    (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))) with hY
  have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp only [CochainComplex.next, zero_add]
  have hdY : Y.d 0 1 = 0 := (isZero_koszulPowerCochain_X_one _).eq_of_tgt _ _
  have hdS : S.d 0 1 = 0 := by
    rw [hS]; exact HomologicalComplex.single_obj_d _ _ _ _ _
  have hSiso : IsIso (S.iCycles 0) := HomologicalComplex.isIso_iCycles S 0 1 hnext hdS
  have hYiso : IsIso (Y.iCycles 0) := HomologicalComplex.isIso_iCycles Y 0 1 hnext hdY
  have hcyc : Epi (HomologicalComplex.cyclesMap (AdicKoszul.koszulPowerUnit f n) 0) := by
    have hfac : HomologicalComplex.cyclesMap (AdicKoszul.koszulPowerUnit f n) 0 =
        (S.iCycles 0 ≫ (AdicKoszul.koszulPowerUnit f n).f 0) ≫ inv (Y.iCycles 0) := by
      rw [← HomologicalComplex.cyclesMap_i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hfac]
    have := epi_koszulPowerUnit_f_zero f n
    infer_instance
  have hcomp : Epi (S.homologyπ 0 ≫
      HomologicalComplex.homologyMap (AdicKoszul.koszulPowerUnit f n) 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  exact epi_of_epi (S.homologyπ 0) _

section FreeModel

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The canonical morphism `A[0] ⟶ K(f^{n+1})` of `D(A)` is surjective on `H⁰`. -/
private theorem epi_derivedHomologyMap_koszulPowerUnit {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n))) := by
  have hepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n)) ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).hom.app
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))))) := by
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    exact epi_comp' _ _ (IsIso.epi_of_iso _) (epi_homologyMap_koszulPowerUnit f n)
  have hfac : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n)) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
          (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n)) ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).hom.app
          ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
            (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))))) ≫
      inv ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) 0).hom.app
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))))) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hfac]
  exact epi_comp' _ _ hepi (IsIso.epi_of_iso _)

/-- Every morphism `A[0] ⟶ K(f^{n+1})` of `D(A)` is a multiple of the canonical one. -/
public theorem exists_smul_koszulPowerUnit {r : ℕ} (f : Fin r → A) (n : ℕ)
    (w : DerivedCategory.Q.obj
        (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
          (ModuleCat.of A A)) ⟶
      DerivedCategory.Q.obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))))) :
    ∃ c : A, w = c • DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n) := by
  set U := DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n) with hU
  set L := DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A)
    (DerivedCategory.Q.obj
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))))) 0 A with hL
  have hepi : Epi (L U) := by
    rw [hL, DerivedCategory.homologyFromSingleLinearEquiv_apply]
    exact epi_comp' _ _ (IsIso.epi_of_iso _) (epi_derivedHomologyMap_koszulPowerUnit f n)
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (L U)).1 hepi
    ((ConcreteCategory.hom (L w)) (1 : A))
  refine ⟨c, L.injective ?_⟩
  rw [map_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hone : ∀ (N : ModuleCat.{u} A) (φ : ModuleCat.of A A ⟶ N) (y : A),
      (ConcreteCategory.hom φ) y = y • (ConcreteCategory.hom φ) (1 : A) := fun N φ y ↦ by
    simpa using (map_smul (ConcreteCategory.hom φ) y (1 : A))
  have h1 := hone _ (L w) x
  have h2 := hone _ (L U) c
  have h3 := hone _ (L U) x
  change (ConcreteCategory.hom (L w)) x = (ConcreteCategory.hom (c • L U)) x
  rw [h1, ← hc, h2]
  change _ = c • (ConcreteCategory.hom (L U)) x
  rw [h3, smul_comm]

/-! ### The induction -/

/-- The Koszul complex of the empty sequence is `A[0]`. -/
private theorem exists_iso_koszulPowerCochain_single (f : Fin 0 → A) (n : ℕ) :
    Nonempty (DerivedCategory.Q.obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (n + 1)))) ≅
      DerivedCategory.Q.obj
        (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
          (ModuleCat.of A A))) :=
  ⟨KoszulTensorVanishing.koszulEmptyIsoSingle (fun i ↦ f i ^ (n + 1))⟩

omit [HasDerivedCategory.{w} (ModuleCat.{u} A)] in
/-- The powers of a sequence with one more element are the powers of the sequence with the power of
the element. -/
private theorem snoc_pow {r : ℕ} (f : Fin r → A) (a : A) (e : ℕ) :
    Fin.snoc (fun i : Fin r ↦ f i ^ (e + 1)) (a ^ (e + 1)) =
      fun i ↦ (Fin.snoc f a : Fin (r + 1) → A) i ^ (e + 1) :=
  (Fin.comp_snoc (· ^ (e + 1)) f a).symm

/-- A factorization through `K(f^{n+1})` gives one through `K(f^{m+1})` for `m ≥ n`, and what
annihilates the first factor annihilates the second. -/
private theorem exists_lift_of_le {r : ℕ} (f : Fin r → A)
    {E : DerivedCategory (ModuleCat.{u} A)}
    {s : DerivedCategory.Q.obj
      (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
        (ModuleCat.of A A)) ⟶ E} {n : ℕ}
    (t : DerivedCategory.Q.obj
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i ↦ f i ^ (n + 1)))) ⟶ E)
    (ht : s = DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f n) ≫ t)
    (m : ℕ) (hm : n ≤ m) :
    ∃ t' : DerivedCategory.Q.obj
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i ↦ f i ^ (m + 1)))) ⟶ E,
      s = DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f m) ≫ t' ∧
        ∀ b : A, ∀ k : ℕ, b ^ k • t = 0 → b ^ k • t' = 0 := by
  refine ⟨DerivedCategory.Q.map ((ComplexShape.embeddingDownNat.extendFunctor
    (ModuleCat.{u} A)).map (AdicKoszul.koszulPowerTransition f m n hm)) ≫ t, ?_, ?_⟩
  · rw [ht, ← Category.assoc, ← DerivedCategory.Q.map_comp]
    congr 2
    refine HomologicalComplex.from_single_hom_ext ?_
    have hτ : ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map
          (AdicKoszul.koszulPowerTransition f m n hm)).f 0 =
        (koszulCochainXZeroIso (fun i ↦ f i ^ (m + 1))).hom ≫
          (AdicKoszul.koszulPowerTransition f m n hm).f 0 ≫
          (koszulCochainXZeroIso (fun i ↦ f i ^ (n + 1))).inv :=
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat (i := 0) (i' := 0)
        embeddingDownNat_f_zero
    rw [HomologicalComplex.comp_f, koszulPowerUnit_f_zero, koszulPowerUnit_f_zero, hτ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (koszulPowerUnitZero f m), koszulPowerUnitZero_transition f m n hm]
  · intro b k hk
    rw [← Linear.comp_smul, hk, comp_zero]

/-- The localization functor sends `b • 𝟙` to `b • 𝟙`. -/
private theorem Q_map_smul_id (K : CochainComplex (ModuleCat.{u} A) ℤ) (b : A) :
    DerivedCategory.Q.map (b • 𝟙 K) = b • 𝟙 (DerivedCategory.Q.obj K) := by
  rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]

/-- In a distinguished triangle, a morphism from the second object that vanishes on the first
factors through every object isomorphic to the third. -/
private theorem exists_factor_of_iso_obj₃ {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : Triangle C) (hT : T ∈ distTriang C) {X E : C} (ε : X ≅ T.obj₃)
    (t : T.obj₂ ⟶ E) (ht : T.mor₁ ≫ t = 0) :
    ∃ (ι : T.obj₂ ⟶ X) (u : X ⟶ E), t = ι ≫ u := by
  obtain ⟨w, hw⟩ := T.yoneda_exact₂ hT t ht
  refine ⟨T.mor₂ ≫ ε.inv, ε.hom ≫ w, ?_⟩
  rwa [Category.assoc, Iso.inv_hom_id_assoc]

/-- A morphism from the Koszul complex on the powers `g_i^{e+1}` that `a^{e+1}` annihilates factors
through the Koszul complex on the powers of `(g, a)`. -/
private theorem exists_factor_koszulPower_snoc {r : ℕ} (g : Fin r → A) (a : A) (e : ℕ)
    {E : DerivedCategory (ModuleCat.{u} A)}
    (t : DerivedCategory.Q.obj ((ComplexShape.embeddingDownNat.extendFunctor
        (ModuleCat.{u} A)).obj (Koszul.seqComplex (fun i ↦ g i ^ (e + 1)))) ⟶ E)
    (ht : (a ^ (e + 1)) • t = 0) :
    ∃ (ι : DerivedCategory.Q.obj ((ComplexShape.embeddingDownNat.extendFunctor
            (ModuleCat.{u} A)).obj (Koszul.seqComplex (fun i ↦ g i ^ (e + 1)))) ⟶
          DerivedCategory.Q.obj ((ComplexShape.embeddingDownNat.extendFunctor
            (ModuleCat.{u} A)).obj (Koszul.seqComplex
              (fun i ↦ (Fin.snoc g a : Fin (r + 1) → A) i ^ (e + 1)))))
        (u : DerivedCategory.Q.obj ((ComplexShape.embeddingDownNat.extendFunctor
            (ModuleCat.{u} A)).obj (Koszul.seqComplex
              (fun i ↦ (Fin.snoc g a : Fin (r + 1) → A) i ^ (e + 1)))) ⟶ E),
      t = ι ≫ u := by
  obtain ⟨ε₀⟩ := exists_iso_koszulCochain_snoc (fun i : Fin r ↦ g i ^ (e + 1)) (a ^ (e + 1))
  rw [snoc_pow g a e] at ε₀
  have hdist := DerivedCategory.mappingCone_triangle_distinguished
    ((a ^ (e + 1)) • 𝟙 ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
      (Koszul.seqComplex (fun i : Fin r ↦ g i ^ (e + 1)))))
  obtain ⟨ε⟩ : Nonempty (DerivedCategory.Q.obj ((ComplexShape.embeddingDownNat.extendFunctor
          (ModuleCat.{u} A)).obj (Koszul.seqComplex
            (fun i ↦ (Fin.snoc g a : Fin (r + 1) → A) i ^ (e + 1)))) ≅
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
        ((a ^ (e + 1)) • 𝟙 ((ComplexShape.embeddingDownNat.extendFunctor
          (ModuleCat.{u} A)).obj (Koszul.seqComplex
            (fun i : Fin r ↦ g i ^ (e + 1))))))).obj₃) :=
    ⟨DerivedCategory.Q.mapIso ε₀⟩
  have hmor : (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
      ((a ^ (e + 1)) • 𝟙 ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i : Fin r ↦ g i ^ (e + 1))))))).mor₁ ≫ t = 0 := by
    change DerivedCategory.Q.map ((a ^ (e + 1)) • 𝟙
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i : Fin r ↦ g i ^ (e + 1))))) ≫ t = 0
    rw [Q_map_smul_id, Linear.smul_comp, Category.id_comp, ht]
  exact exists_factor_of_iso_obj₃ _ hdist ε t hmor

/-- The case of the empty sequence. -/
private theorem exists_koszulPower_lift_zero (E : DerivedCategory (ModuleCat.{u} A))
    (f : Fin 0 → A) (s : DerivedCategory.Q.obj
      (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj (ModuleCat.of A A)) ⟶ E) :
    ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (e + 1)))) ⟶ E,
      s = DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f e) ≫ t := by
  obtain ⟨θ⟩ := exists_iso_koszulPowerCochain_single f 0
  obtain ⟨c, hc⟩ := exists_smul_koszulPowerUnit f 0 θ.inv
  refine ⟨0, θ.hom ≫ (c • s), ?_⟩
  have hid : c • (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f 0) ≫ θ.hom) = 𝟙 _ := by
    rw [← Linear.smul_comp, ← hc, Iso.inv_hom_id]
  rw [Linear.comp_smul, Linear.comp_smul, ← Category.assoc, ← Linear.smul_comp, hid,
    Category.id_comp]

/-- The induction in the proof of `exists_koszulPower_lift_koszulCochain`. -/
private theorem exists_koszulPower_lift_aux (E : DerivedCategory (ModuleCat.{u} A)) :
    ∀ (r : ℕ) (f : Fin r → A),
      (∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
        ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj E,
          ∃ k : ℕ, f i ^ k • x = 0) →
      ∀ s : DerivedCategory.Q.obj
        (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
          (ModuleCat.of A A)) ⟶ E,
      ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj
          ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
            (Koszul.seqComplex (fun i ↦ f i ^ (e + 1)))) ⟶ E,
        s = DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f e) ≫ t := by
  intro r
  induction r with
  | zero =>
    exact fun f _ s ↦ exists_koszulPower_lift_zero E f s
  | succ r ih =>
    intro f hE s
    obtain ⟨g, a, rfl⟩ : ∃ (g : Fin r → A) (a : A), f = Fin.snoc g a :=
      ⟨Fin.init f, f (Fin.last r), (Fin.snoc_init_self f).symm⟩
    obtain ⟨e₀, t₀, ht₀⟩ := ih g
      (fun i m hm₁ hm₂ x ↦ by
        have h := hE i.castSucc m (by push_cast; lia) hm₂ x
        rwa [Fin.snoc_castSucc] at h) s
    obtain ⟨k, hk⟩ := homPowerTorsion_koszul a E (fun i : Fin r ↦ g i ^ (e₀ + 1))
      (fun m hm₁ hm₂ x ↦ by
        have h := hE (Fin.last r) m (by push_cast; lia) hm₂ x
        rwa [Fin.snoc_last] at h) t₀
    obtain ⟨t₁, ht₁, hzero⟩ := exists_lift_of_le g t₀ ht₀ (max e₀ k) (le_max_left _ _)
    have hak : a ^ (max e₀ k + 1) • t₁ = 0 := by
      rw [← pow_sub_mul_pow a ((le_max_right e₀ k).trans (Nat.le_succ _)), mul_smul, hzero a k hk,
        smul_zero]
    obtain ⟨ι, v, hv⟩ := exists_factor_koszulPower_snoc g a (max e₀ k) t₁ hak
    obtain ⟨c, hc⟩ := exists_smul_koszulPowerUnit (Fin.snoc g a) (max e₀ k)
      (DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit g (max e₀ k)) ≫ ι)
    refine ⟨max e₀ k, c • v, ?_⟩
    rwa [Linear.comp_smul, ← Linear.smul_comp, ← hc, Category.assoc, ← hv]

/-- Let `E` be an object of `D(A)` such that every element of `Hⁿ(E)`, for `-r + 1 ≤ n ≤ 0`, is
annihilated by a power of each `f_i`. Then every morphism `A[0] ⟶ E` factors through the canonical
morphism `A[0] ⟶ K(f₁^{e+1}, …, f_r^{e+1})` for some `e` ([Stacks, Tag 08E3], over a ring). -/
public theorem exists_koszulPower_lift_koszulCochain {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory (ModuleCat.{u} A))
    (hE : ∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
      ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj E,
        ∃ k : ℕ, f i ^ k • x = 0)
    (s : DerivedCategory.Q.obj
      (((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj
        (ModuleCat.of A A)) ⟶ E) :
    ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex (fun i ↦ f i ^ (e + 1)))) ⟶ E,
      s = DerivedCategory.Q.map (AdicKoszul.koszulPowerUnit f e) ≫ t :=
  exists_koszulPower_lift_aux E r f hE s

end FreeModel

end DCAG.Koszul.PowerLift

end
