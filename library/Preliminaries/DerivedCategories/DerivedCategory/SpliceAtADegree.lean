/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SpliceAtADegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.MappingConeTriangleDegreewiseIso

/-!
# A complex in degrees `< m` and a complex in degrees `≥ m`

Let `𝒜` be an abelian category and `m` an integer.

## Main definitions

* `CochainComplex.homOfDegreeComponent`: for complexes `F` in degrees `≤ m` and `E` in degrees
  `≥ m`, the morphism `F ⟶ E` given by a map `F^m ⟶ E^m` whose compositions with the differentials
  are zero.

## Main results

* `CochainComplex.exists_hom_Q_map_eq`: every morphism `F ⟶ E` of the derived category between such
  complexes is given by a morphism of complexes.
* `CochainComplex.exists_splice_triangle`: let `L` be a complex in degrees `< m`, `E` one in degrees
  `≥ m`, and `g : L ⟶ E⟦1⟧` a morphism of the derived category. Then `g` is the third morphism of a
  distinguished triangle `E ⟶ M ⟶ L ⟶ E⟦1⟧`, with `M` a complex equal to `E` in degrees `≥ m` and to
  `L` in degrees `< m`.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Lemma 13.27.3 (Tag 06XS)](https://stacks.math.columbia.edu/tag/06XS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace CochainComplex

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A]

section Component

variable {F E : CochainComplex A ℤ} {m : ℤ}

/-- If `F` is zero in degrees `> m`, then its differential out of degree `m` is zero. -/
lemma d_eq_zero_of_isStrictlyLE [F.IsStrictlyLE m] : F.d m (m + 1) = 0 :=
  (F.isZero_of_isStrictlyLE m (m + 1) (by lia)).eq_of_tgt _ _

/-- If `E` is zero in degrees `< m`, then its differential into degree `m` is zero. -/
lemma d_eq_zero_of_isStrictlyGE [E.IsStrictlyGE m] : E.d (m - 1) m = 0 :=
  (E.isZero_of_isStrictlyGE m (m - 1) (by lia)).eq_of_src _ _

/-- The morphism of complexes `F ⟶ E` that is `φ : F^m ⟶ E^m` in degree `m` and zero in all others,
for `φ` whose compositions with the differentials are zero. -/
def homOfDegreeComponent (φ : F.X m ⟶ E.X m)
    (h₁ : F.d (m - 1) m ≫ φ = 0) (h₂ : φ ≫ E.d m (m + 1) = 0) : F ⟶ E :=
  HomologicalComplex.mkHomToSingle (K := F) (j := m) (A := E.cycles m)
      (E.liftCycles φ (m + 1) (by simp) h₂)
      (fun i hi ↦ by
        obtain rfl : i = m - 1 := by
          simp only [ComplexShape.up_Rel] at hi; lia
        rw [← cancel_mono (E.iCycles m), zero_comp, assoc,
          HomologicalComplex.liftCycles_i, h₁]) ≫
    HomologicalComplex.mkHomFromSingle (K := E) (j := m) (A := E.cycles m)
      (E.iCycles m) (fun i hi ↦ by
        obtain rfl : i = m + 1 := by
          simp only [ComplexShape.up_Rel] at hi; lia
        exact E.iCycles_d m (m + 1))

/-- The component of `homOfDegreeComponent φ h₁ h₂` in degree `m` is `φ`. -/
@[simp]
lemma homOfDegreeComponent_f_self (φ : F.X m ⟶ E.X m)
    (h₁ : F.d (m - 1) m ≫ φ = 0) (h₂ : φ ≫ E.d m (m + 1) = 0) :
    (homOfDegreeComponent φ h₁ h₂).f m = φ := by
  rw [homOfDegreeComponent, HomologicalComplex.comp_f,
    HomologicalComplex.mkHomToSingle_f, HomologicalComplex.mkHomFromSingle_f, assoc,
    Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i]

variable [F.IsStrictlyLE m] [E.IsStrictlyGE m]

/-- The map `F^m ⟶ H^m(F) ⟶ H^m(E) ⟶ E^m` given by a map on cohomology, for `F` in degrees `≤ m` and
`E` in degrees `≥ m`. -/
def componentOfHomologyMap (h : F.homology m ⟶ E.homology m) : F.X m ⟶ E.X m :=
  (F.iCyclesIso m (m + 1) (by simp) d_eq_zero_of_isStrictlyLE).inv ≫ F.homologyπ m ≫ h ≫
    (E.isoHomologyπ (m - 1) m (by simp) d_eq_zero_of_isStrictlyGE).inv ≫ E.iCycles m

/-- The composition of `componentOfHomologyMap h` with the differential into `F^m` is zero. -/
lemma d_comp_componentOfHomologyMap (h : F.homology m ⟶ E.homology m) :
    F.d (m - 1) m ≫ componentOfHomologyMap h = 0 := by
  have key : F.d (m - 1) m ≫
      (F.iCyclesIso m (m + 1) (by simp) d_eq_zero_of_isStrictlyLE).inv =
      F.toCycles (m - 1) m := by
    rw [← cancel_mono (F.iCycles m), assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      comp_id, HomologicalComplex.toCycles_i]
  rw [componentOfHomologyMap, ← assoc, key, ← assoc, F.toCycles_comp_homologyπ,
    zero_comp]

/-- The composition of `componentOfHomologyMap h` with the differential out of `E^m` is zero. -/
lemma componentOfHomologyMap_comp_d (h : F.homology m ⟶ E.homology m) :
    componentOfHomologyMap h ≫ E.d m (m + 1) = 0 := by
  rw [componentOfHomologyMap]
  simp

/-- The morphism of complexes `F ⟶ E` that is `h` on `H^m`, for `F` in degrees `≤ m` and `E` in
degrees `≥ m`. -/
def homOfHomologyMap (h : F.homology m ⟶ E.homology m) : F ⟶ E :=
  homOfDegreeComponent (componentOfHomologyMap h) (d_comp_componentOfHomologyMap h)
    (componentOfHomologyMap_comp_d h)

/-- The morphism `homOfHomologyMap h` is `h` on `H^m`. -/
lemma homologyMap_homOfHomologyMap (h : F.homology m ⟶ E.homology m) :
    HomologicalComplex.homologyMap (homOfHomologyMap h) m = h := by
  have hπE : IsIso (E.homologyπ m) :=
    E.isIso_homologyπ (m - 1) m (by simp) d_eq_zero_of_isStrictlyGE
  have hcm : HomologicalComplex.cyclesMap (homOfHomologyMap h) m =
      F.homologyπ m ≫ h ≫
        (E.isoHomologyπ (m - 1) m (by simp) d_eq_zero_of_isStrictlyGE).inv := by
    rw [← cancel_mono (E.iCycles m), HomologicalComplex.cyclesMap_i, homOfHomologyMap,
      homOfDegreeComponent_f_self, componentOfHomologyMap, ← assoc,
      HomologicalComplex.iCyclesIso_hom_inv_id, id_comp, assoc, assoc]
  apply (cancel_epi (F.homologyπ m)).mp
  rw [HomologicalComplex.homologyπ_naturality, hcm, assoc, assoc,
    HomologicalComplex.isoHomologyπ_inv_hom_id, comp_id]

end Component

section Realize

variable [HasDerivedCategory.{w} A]

/-- Let `F` be a complex in degrees `≤ m` and `E` one in degrees `≥ m`. Every morphism `F ⟶ E` of
the derived category is given by a morphism of complexes. -/
theorem exists_hom_Q_map_eq (F E : CochainComplex A ℤ) (m : ℤ)
    [F.IsStrictlyLE m] [E.IsStrictlyGE m]
    (γ : DerivedCategory.Q.obj F ⟶ DerivedCategory.Q.obj E) :
    ∃ ψ : F ⟶ E, DerivedCategory.Q.map ψ = γ := by
  refine ⟨homOfHomologyMap ((DerivedCategory.homologyFunctorFactors A m).inv.app F ≫
    (DerivedCategory.homologyFunctor A m).map γ ≫
    (DerivedCategory.homologyFunctorFactors A m).hom.app E), ?_⟩
  refine (DerivedCategory.bijective_homologyFunctor_map_of_isLE_of_isGE
    (DerivedCategory.Q.obj F) (DerivedCategory.Q.obj E) m).1 ?_
  apply (cancel_mono ((DerivedCategory.homologyFunctorFactors A m).hom.app E)).mp
  exact ((DerivedCategory.homologyFunctorFactors A m).hom.naturality _).trans ((congrArg
    ((DerivedCategory.homologyFunctorFactors A m).hom.app F ≫ ·)
      (homologyMap_homOfHomologyMap _)).trans (Iso.hom_inv_id_app_assoc _ F _))

end Realize

section Splice

variable [HasDerivedCategory.{w} A]

/-- The isomorphism of complexes `(L⟦-1⟧)⟦1⟧ ≅ L`. -/
private def shiftNegShiftIso (L : CochainComplex A ℤ) : (L⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ L :=
  (shiftFunctorCompIsoId (CochainComplex A ℤ) (-1 : ℤ) (1 : ℤ) (by lia)).app L

/-- The isomorphism `L ≅ (L⟦-1⟧)⟦1⟧` of the derived category. -/
private def QShiftNegShiftIso (L : CochainComplex A ℤ) :
    DerivedCategory.Q.obj L ≅ (DerivedCategory.Q.obj (L⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
  (DerivedCategory.Q.mapIso (shiftNegShiftIso L)).symm ≪≫
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).app (L⟦(-1 : ℤ)⟧)

/-- For a morphism of complexes `ψ : L⟦-1⟧ ⟶ E`, the triangle `E ⟶ cone(ψ) ⟶ L ⟶ E⟦1⟧` is
distinguished. -/
private theorem distinguished_mappingCone_inr {E L : CochainComplex A ℤ} (ψ : L⟦(-1 : ℤ)⟧ ⟶ E) :
    Triangle.mk (DerivedCategory.Q.map (mappingCone.inr ψ))
      (DerivedCategory.Q.map ((mappingCone.triangle ψ).mor₃ ≫ (shiftNegShiftIso L).hom))
      ((QShiftNegShiftIso L).hom ≫ (-(DerivedCategory.Q.map ψ)⟦(1 : ℤ)⟧')) ∈
        distTriang (DerivedCategory A) := by
  refine isomorphic_distinguished _
    (rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished ψ)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (QShiftNegShiftIso L)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Eq.trans ?_ (Category.id_comp _).symm)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))
  exact (congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (DerivedCategory.Q.map (mappingCone.triangle ψ).mor₃ ≫ ·)
      ((DerivedCategory.Q.mapIso (shiftNegShiftIso L)).hom_inv_id_assoc _)))

/-- Let `E` be a complex in degrees `≥ m`, `L` one in degrees `< m` and `g : L ⟶ E⟦1⟧` a morphism of
the derived category. There are a complex `M` and morphisms of complexes `ι : E ⟶ M` and `π : M ⟶
L`, isomorphisms in degrees `≥ m` and `< m`, such that `E ⟶ M ⟶ L ⟶ E⟦1⟧` is a distinguished
triangle with third morphism `g`. -/
theorem exists_splice_triangle (E L : CochainComplex A ℤ) (m : ℤ)
    [E.IsStrictlyGE m] [L.IsStrictlyLE (m - 1)]
    (g : DerivedCategory.Q.obj L ⟶ (DerivedCategory.Q.obj E)⟦(1 : ℤ)⟧) :
    ∃ (M : CochainComplex A ℤ) (ι : E ⟶ M) (π : M ⟶ L),
      (∀ i : ℤ, m ≤ i → IsIso (ι.f i)) ∧ (∀ i : ℤ, i < m → IsIso (π.f i)) ∧
      Triangle.mk (DerivedCategory.Q.map ι) (DerivedCategory.Q.map π) g ∈
        distTriang (DerivedCategory A) := by
  have : (L⟦(-1 : ℤ)⟧).IsStrictlyLE m := L.isStrictlyLE_shift (m - 1) (-1) m (by lia)
  obtain ⟨γ, hγ⟩ := (CategoryTheory.shiftFunctor (DerivedCategory A) (1 : ℤ)).map_surjective
    (-((QShiftNegShiftIso L).inv ≫ g))
  obtain ⟨ψ, rfl⟩ := exists_hom_Q_map_eq (L⟦(-1 : ℤ)⟧) E m γ
  refine ⟨mappingCone ψ, mappingCone.inr ψ,
    (mappingCone.triangle ψ).mor₃ ≫ (shiftNegShiftIso L).hom,
    fun i hi ↦ mappingCone.isIso_inr_f ψ i ?_, fun i hi ↦ ?_, ?_⟩
  · exact (L.isZero_of_isStrictlyLE (m - 1) i (by lia)).of_iso
      (L.shiftFunctorObjXIso (-1) (i + 1) i (by lia))
  · exact IsIso.comp_isIso'
      (mappingCone.isIso_triangle_mor₃_f ψ i (E.isZero_of_isStrictlyGE m i (by lia)))
      (inferInstanceAs (IsIso ((HomologicalComplex.eval A (ComplexShape.up ℤ) i).map
        (shiftNegShiftIso L).hom)))
  · have h : (QShiftNegShiftIso L).hom ≫ (-(DerivedCategory.Q.map ψ)⟦(1 : ℤ)⟧') = g := by
      rw [hγ, neg_neg, Iso.hom_inv_id_assoc]
    exact h ▸ distinguished_mappingCone_inr ψ

end Splice

end CochainComplex

end
