/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KunnethTopDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.StandardModelScoped
public import Preliminaries.DerivedCategories.Tor.DerivedTensorBoundedAbove
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution

/-!
# The Künneth formula in the top degree

Let `R` be a commutative ring and `K` and `L` objects of `D(R)` whose cohomology vanishes above the
degrees `i` and `j`. Then the product `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` is an isomorphism.

## Main definitions

* `CochainComplex.Kunneth.cohomologyTensorProductIsoTop`: the isomorphism.

## Main results

* `CochainComplex.Kunneth.isIso_tensorHomology_top`: the statement for the tensor product of
  complexes.
* `CochainComplex.Kunneth.isIso_cohomologyTensorProduct_map_top`: the statement for the derived
  tensor product.

## Implementation notes

The product is defined for the standard derived category, so the section `Derived` opens
`DCAG.StandardDerivedModel`.

## References

* [Stacks Project, Tag 068H](https://stacks.math.columbia.edu/tag/068H)
* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 0G8J](https://stacks.math.columbia.edu/tag/0G8J)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

namespace CochainComplex.Kunneth

variable {R : Type u} [CommRing R]

/-- The tensor product with a module on the right preserves finite colimits. -/
local instance preservesFiniteColimits_curriedTensor_flip_obj (X : ModuleCat.{u} R) :
    PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).flip.obj X) :=
  preservesFiniteColimits_of_natIso
    (NatIso.ofComponents (fun Y ↦ β_ X Y) (fun f ↦ by simp) :
      (curriedTensor (ModuleCat.{u} R)).obj X ≅ (curriedTensor (ModuleCat.{u} R)).flip.obj X)

section TopDegree

variable (P Q : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) [P.IsStrictlyLE i]
  [Q.IsStrictlyLE j]

/-- Let `a ≠ i`, and `j < b` if `a < i`. Then `Pᵃ ⊗ Qᵇ = 0`. -/
private theorem isZero_tensor_of_ne_of_lt (a b : ℤ) (ha : a ≠ i) (hb : a < i → j < b) :
    IsZero (P.X a ⊗ Q.X b) := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · exact (tensorLeft _).map_isZero (Q.isZero_of_isStrictlyLE j b (hb ha))
  · exact (tensorRight _).map_isZero (P.isZero_of_isStrictlyLE i a ha)

/-- If `a + b = i + j` and `a ≠ i`, then `Pᵃ ⊗ Qᵇ = 0`. -/
theorem isZero_tensor_of_add_eq_of_ne (a b : ℤ) (h : a + b = i + j) (ha : a ≠ i) :
    IsZero (P.X a ⊗ Q.X b) :=
  isZero_tensor_of_ne_of_lt P Q i j a b ha (by lia)

/-- If `i + j < a + b`, then `Pᵃ ⊗ Qᵇ = 0`. -/
theorem isZero_tensor_of_lt_add (a b : ℤ) (h : i + j < a + b) : IsZero (P.X a ⊗ Q.X b) := by
  rcases lt_or_ge i a with ha | ha
  · exact (tensorRight _).map_isZero (P.isZero_of_isStrictlyLE i a ha)
  · exact (tensorLeft _).map_isZero (Q.isZero_of_isStrictlyLE j b (by lia))

/-- The complex `P ⊗ Q` vanishes above the degree `i + j`. -/
theorem isZero_tensorObj_X_of_lt (n : ℤ) (hn : i + j < n) :
    IsZero ((HomologicalComplex.tensorObj P Q).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b h
  have h' : a + b = n := h
  exact (isZero_tensor_of_lt_add P Q i j a b (by lia)).eq_of_src _ _

/-- The part of `P ⊗ Q` in the degree `i + j` is `Pⁱ ⊗ Qʲ`. -/
theorem isIso_ιTensorObj_top :
    IsIso (HomologicalComplex.ιTensorObj P Q i j (i + j) rfl) := by
  refine ⟨HomologicalComplex.mapBifunctorDesc (fun a b h ↦
    if ha : a = i then eqToHom (by
        have h' : a + b = i + j := h
        rw [ha, show b = j by lia]
        rfl) else 0), ?_, ?_⟩
  · simp only [HomologicalComplex.ιTensorObj, HomologicalComplex.ι_mapBifunctorDesc]
    simp
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b h
    have h' : a + b = i + j := h
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc, Category.comp_id]
    by_cases ha : a = i
    · subst ha
      obtain rfl : b = j := by lia
      simp
    · rw [dite_eq_right ha, Limits.zero_comp,
        (isZero_tensor_of_add_eq_of_ne P Q i j a b h' ha).eq_of_src
          (HomologicalComplex.ιMapBifunctor P Q (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.up ℤ) a b (i + j) h) 0]

/-- Every element of `Pⁱ` is a cocycle. -/
theorem isIso_iCycles_top : IsIso (P.iCycles i) :=
  P.isIso_iCycles i (i + 1) (by simp)
    ((P.isZero_of_isStrictlyLE i (i + 1) (by lia)).eq_of_tgt _ _)

/-- Every element of `P ⊗ Q` in the degree `i + j` is a cocycle. -/
theorem isIso_tensorObj_iCycles_top :
    IsIso ((HomologicalComplex.tensorObj P Q).iCycles (i + j)) :=
  (HomologicalComplex.tensorObj P Q).isIso_iCycles (i + j) (i + j + 1) (by simp)
    ((isZero_tensorObj_X_of_lt P Q i j (i + j + 1) (by lia)).eq_of_tgt _ _)

/-- The map `Zⁱ(P) ⊗ Zʲ(Q) ⟶ Zⁱ⁺ʲ(P ⊗ Q)` is an isomorphism. -/
theorem isIso_tensorCycles_top : IsIso (CochainComplex.tensorCycles P Q i j) := by
  have := isIso_iCycles_top P i
  have := isIso_iCycles_top Q j
  have := isIso_ιTensorObj_top P Q i j
  have := isIso_tensorObj_iCycles_top P Q i j
  have h : IsIso (CochainComplex.tensorCycles P Q i j ≫
      (HomologicalComplex.tensorObj P Q).iCycles (i + j)) := by
    rw [CochainComplex.tensorCycles_i]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((HomologicalComplex.tensorObj P Q).iCycles (i + j))

omit [P.IsStrictlyLE i] [Q.IsStrictlyLE j] in
/-- The differential of `P ⊗ Q` on `Pⁱ⁻¹ ⊗ Qʲ` is that of `P`, as a map to the cocycles. -/
theorem ιTensorObj_toCycles_left (hij : i - 1 + j = i + j - 1) [IsIso (Q.iCycles j)] :
    HomologicalComplex.ιTensorObj P Q (i - 1) j (i + j - 1) hij ≫
        (HomologicalComplex.tensorObj P Q).toCycles (i + j - 1) (i + j) =
      (𝟙 (P.X (i - 1)) ⊗ₘ inv (Q.iCycles j)) ≫ (P.toCycles (i - 1) i ⊗ₘ 𝟙 (Q.cycles j)) ≫
        CochainComplex.tensorCycles P Q i j := by
  rw [← cancel_mono ((HomologicalComplex.tensorObj P Q).iCycles (i + j))]
  simp only [Category.assoc, CochainComplex.tensorCycles_i, HomologicalComplex.toCycles_i]
  rw [← Category.assoc (P.toCycles (i - 1) i ⊗ₘ 𝟙 (Q.cycles j)), tensorHom_comp_tensorHom,
    HomologicalComplex.toCycles_i, Category.id_comp,
    ← CochainComplex.tensor_left_boundary_d, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp, IsIso.inv_hom_id, MonoidalCategory.id_tensorHom_id,
    Category.id_comp]

omit [P.IsStrictlyLE i] [Q.IsStrictlyLE j] in
/-- The differential of `P ⊗ Q` on `Pⁱ ⊗ Qʲ⁻¹` is, up to the sign of the tensor product, that of
`Q`, as a map to the cocycles. -/
theorem ιTensorObj_toCycles_right (hij : i + (j - 1) = i + j - 1) [IsIso (P.iCycles i)] :
    HomologicalComplex.ιTensorObj P Q i (j - 1) (i + j - 1) hij ≫
        (HomologicalComplex.tensorObj P Q).toCycles (i + j - 1) (i + j) =
      ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨i, j - 1⟩ •
        ((inv (P.iCycles i) ⊗ₘ 𝟙 (Q.X (j - 1))) ≫ (𝟙 (P.cycles i) ⊗ₘ Q.toCycles (j - 1) j) ≫
          CochainComplex.tensorCycles P Q i j) := by
  rw [← cancel_mono ((HomologicalComplex.tensorObj P Q).iCycles (i + j))]
  simp only [Category.assoc, CochainComplex.tensorCycles_i, HomologicalComplex.toCycles_i,
    Linear.units_smul_comp]
  rw [← cancel_epi (P.iCycles i ⊗ₘ 𝟙 (Q.X (j - 1))), Linear.comp_units_smul]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, IsIso.hom_inv_id, Category.id_comp,
    HomologicalComplex.toCycles_i]
  exact CochainComplex.tensor_right_boundary_d P Q i j

/-- The map `Zⁱ⁺ʲ(P ⊗ Q) ≅ Zⁱ(P) ⊗ Zʲ(Q) ⟶ Hⁱ(P) ⊗ Hʲ(Q)` kills the coboundaries. -/
theorem toCycles_inv_tensorCycles_homologyπ [IsIso (CochainComplex.tensorCycles P Q i j)] :
    (HomologicalComplex.tensorObj P Q).toCycles (i + j - 1) (i + j) ≫
        inv (CochainComplex.tensorCycles P Q i j) ≫ (P.homologyπ i ⊗ₘ Q.homologyπ j) = 0 := by
  have := isIso_iCycles_top P i
  have := isIso_iCycles_top Q j
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b h
  have h' : a + b = i + j - 1 := h
  rw [comp_zero]
  by_cases ha : a = i - 1
  · subst ha
    obtain rfl : b = j := by lia
    have e := ιTensorObj_toCycles_left P Q i b h
    change HomologicalComplex.ιTensorObj P Q (i - 1) b (i + b - 1) h ≫ _ = 0
    rw [reassoc_of% e, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      HomologicalComplex.toCycles_comp_homologyπ, MonoidalPreadditive.zero_tensor, comp_zero]
  · by_cases hb : a = i
    · subst hb
      obtain rfl : b = j - 1 := by lia
      have e := ιTensorObj_toCycles_right P Q a j h
      change HomologicalComplex.ιTensorObj P Q a (j - 1) (a + j - 1) h ≫ _ = 0
      rw [reassoc_of% e, Linear.units_smul_comp, Category.assoc, Category.assoc,
        IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
        HomologicalComplex.toCycles_comp_homologyπ, MonoidalPreadditive.tensor_zero, comp_zero,
        smul_zero]
    · exact (isZero_tensor_of_ne_of_lt P Q i j a b hb (by lia)).eq_of_src _ _

/-- Let `P` vanish above the degree `i` and `Q` above `j`. The product `Hⁱ(P) ⊗ Hʲ(Q) ⟶ Hⁱ⁺ʲ(P ⊗ Q)`
is an isomorphism. -/
theorem isIso_tensorHomology_top : IsIso (CochainComplex.tensorHomology P Q i j) := by
  have := isIso_tensorCycles_top P Q i j
  have hepi : Epi (P.homologyπ i ⊗ₘ Q.homologyπ j) :=
    RingTheory.TorProducts.epi_tensorHom _ _
  let T := HomologicalComplex.tensorObj P Q
  let ψ : T.homology (i + j) ⟶ P.homology i ⊗ Q.homology j :=
    (T.homologyIsCokernel (i + j - 1) (i + j) (by simp)).desc
      (CokernelCofork.ofπ (inv (CochainComplex.tensorCycles P Q i j) ≫
        (P.homologyπ i ⊗ₘ Q.homologyπ j)) (by
          simpa using toCycles_inv_tensorCycles_homologyπ P Q i j))
  have hψ : T.homologyπ (i + j) ≫ ψ =
      inv (CochainComplex.tensorCycles P Q i j) ≫ (P.homologyπ i ⊗ₘ Q.homologyπ j) :=
    Cofork.IsColimit.π_desc (T.homologyIsCokernel (i + j - 1) (i + j) (by simp))
  refine ⟨ψ, ?_, ?_⟩
  · rw [← cancel_epi (P.homologyπ i ⊗ₘ Q.homologyπ j), ← Category.assoc,
      CochainComplex.homologyπ_tensorHomology, Category.assoc]
    change _ ≫ T.homologyπ (i + j) ≫ ψ = _
    rw [hψ, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (T.homologyπ (i + j)), ← Category.assoc, hψ, Category.assoc,
      CochainComplex.homologyπ_tensorHomology, IsIso.inv_hom_id_assoc, Category.comp_id]

end TopDegree

section Derived

open scoped DCAG.StandardDerivedModel

/-- Let the cohomology of `K` vanish above the degree `i` and that of `L` above `j`. The product
`Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` is an isomorphism. -/
theorem isIso_cohomologyTensorProduct_map_top (K L : DerivedCat R)
    (i j : ℤ) [K.IsLE i] [L.IsLE j] :
    IsIso (RingTheory.TorProducts.cohomologyTensorProduct K L i j).map := by
  obtain ⟨P, hP, _, ⟨eK⟩⟩ := DCAG.TorAmplitude.exists_projective_representative_of_isLE
    K i ((DerivedCategory.isLE_iff K i).1 inferInstance)
  obtain ⟨Q, hQ, _, ⟨eL⟩⟩ := DCAG.TorAmplitude.exists_projective_representative_of_isLE
    L j ((DerivedCategory.isLE_iff L j).1 inferInstance)
  have : ∀ n, Projective (P.X n) := hP
  have : ∀ n, Projective (Q.X n) := hQ
  have hPf : P.KFlat := CochainComplex.DerivedTensor.kFlat_of_projective_isStrictlyLE P i hP
  have hQf : Q.KFlat := CochainComplex.DerivedTensor.kFlat_of_projective_isStrictlyLE Q j hQ
  exact (RingTheory.TorProducts.isIso_cohomologyTensorProduct_map_iff hPf hQf eK.symm eL.symm i j).2
    (isIso_tensorHomology_top P Q i j)

/-- Let the cohomology of `K` vanish above the degree `i` and that of `L` above `j`. Then
`Hⁱ(K) ⊗ Hʲ(L)` is `Hⁱ⁺ʲ(K ⊗ᴸ L)`. -/
def cohomologyTensorProductIsoTop (K L : DerivedCat R) (i j : ℤ)
    [K.IsLE i] [L.IsLE j] :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K ⊗
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).obj L ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).obj
        (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  have := isIso_cohomologyTensorProduct_map_top K L i j
  asIso (RingTheory.TorProducts.cohomologyTensorProduct K L i j).map

/-- The isomorphism `cohomologyTensorProductIsoTop` is the product in cohomology. -/
@[simp]
theorem cohomologyTensorProductIsoTop_hom (K L : DerivedCat R)
    (i j : ℤ) [K.IsLE i] [L.IsLE j] :
    (cohomologyTensorProductIsoTop K L i j).hom =
      (RingTheory.TorProducts.cohomologyTensorProduct K L i j).map :=
  rfl

end Derived

end CochainComplex.Kunneth
