/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncGEIsoOfCohomologyIsomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical truncation of an approximation

Let `α : P ⟶ F` be a morphism of cochain complexes that is an isomorphism on `Hⁱ` for `i ≥ a`, and
let `F` have no cohomology below `a`.  Then `τ^{≥a} P` and `F` are isomorphic in the derived
category.

## Main results

* `CochainComplex.exists_iso_Q_truncGE_of_isIso_homologyMap`: this isomorphism.
* `DerivedCategory.isIso_homologyFunctor_map_Q_map`: a morphism of complexes that is a
  quasi-isomorphism in degree `n` is an isomorphism on `Hⁿ` in the derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

/-- A morphism of complexes that is a quasi-isomorphism in degree `n` is an isomorphism on `Hⁿ` in
the derived category. -/
theorem isIso_homologyFunctor_map_Q_map {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (h : QuasiIsoAt f n) : IsIso ((homologyFunctor C n).map (Q.map f)) :=
  (NatIso.isIso_map_iff (homologyFunctorFactors C n) f).2
    ((quasiIsoAt_iff_isIso_homologyMap f n).1 h)

/-- The map `H^n(τ^{≤a} K) ⟶ H^n(K)` is an isomorphism for `n ≤ a`. -/
@[sga "4 XVII 1.1.14"]
theorem isIso_homologyFunctor_map_Q_map_ιTruncLE (K : CochainComplex C ℤ) (a n : ℤ) (hn : n ≤ a) :
    IsIso ((homologyFunctor C n).map (Q.map (K.ιTruncLE a))) :=
  isIso_homologyFunctor_map_Q_map _ n (K.quasiIsoAt_ιTruncLE a n hn)

end DerivedCategory

namespace CochainComplex

/-- The quotient of `P` by `τ_{≤ a - 1}P` has no cohomology below `a`. -/
private lemma isZero_homology_shortComplexTruncLE_X₃ (P : CochainComplex C ℤ) {a n : ℤ}
    (hn : n < a) : IsZero ((DerivedCategory.homologyFunctor C n).obj
      (DerivedCategory.Q.obj (P.shortComplexTruncLE (a - 1)).X₃)) := by
  have h := (P.shortComplexTruncLE_X₃_isSupportedOutside
    (ComplexShape.embeddingUpIntLE (a - 1))).exactAt (a - 1 - n).toNat
  have hn' : (ComplexShape.embeddingUpIntLE (a - 1)).f (a - 1 - n).toNat = n := by
    simp only [ComplexShape.embeddingUpIntLE_f]
    lia
  rw [hn', HomologicalComplex.exactAt_iff_isZero_homology] at h
  exact h.of_iso ((DerivedCategory.homologyFunctorFactors C n).app _)

/-- The quotient map from `P` by `τ_{≤ a - 1}P` is an isomorphism on cohomology from `a` on. -/
private lemma isIso_homologyFunctor_map_shortComplexTruncLE_g (P : CochainComplex C ℤ) {a n : ℤ}
    (hn : a ≤ n) : IsIso ((DerivedCategory.homologyFunctor C n).map
      (DerivedCategory.Q.map (P.shortComplexTruncLE (a - 1)).g)) :=
  DerivedCategory.isIso_homologyFunctor_map_Q_map _ n <| (quasiIsoAt_iff_isIso_homologyMap _ n).2
    (P.isIso_homologyMap_shortComplexTruncLE_g (ComplexShape.embeddingUpIntLE (a - 1)) n
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff (a - 1) n).2 (by lia)))

/-- Let `α : P ⟶ F` be a morphism of cochain complexes that is an isomorphism on `Hⁱ` for `i ≥ a`,
and let `F` have no cohomology below `a`.  Then `τ^{≥a} P` and `F` are isomorphic in the derived
category. -/
theorem exists_iso_Q_truncGE_of_isIso_homologyMap {P F : CochainComplex C ℤ} (a : ℤ) (α : P ⟶ F)
    (hα : ∀ i : ℤ, a ≤ i → IsIso (HomologicalComplex.homologyMap α i))
    [(DerivedCategory.Q.obj F).IsGE a] :
    Nonempty (DerivedCategory.Q.obj (P.truncGE a) ≅ DerivedCategory.Q.obj F) := by
  have hS := P.shortComplexTruncLE_shortExact (a - 1)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (DerivedCategory.triangleOfSES_distinguished hS)
    (DerivedCategory.Q.map α) (DerivedCategory.TStructure.t.zero
      (X := DerivedCategory.Q.obj (P.truncLE (a - 1))) _ (a - 1) a (by lia))
  have : IsIso g := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rcases lt_or_ge n a with hn | hn
    · exact (isZero_homology_shortComplexTruncLE_X₃ P hn).isIso
        ((DerivedCategory.Q.obj F).isZero_of_isGE a n hn) _
    · have h : IsIso ((DerivedCategory.homologyFunctor C n).map
          ((DerivedCategory.triangleOfSES hS).mor₂ ≫ g)) := by
        rw [← hg]
        exact DerivedCategory.isIso_homologyFunctor_map_Q_map α n
          ((quasiIsoAt_iff_isIso_homologyMap α n).2 (hα n hn))
      have : IsIso ((DerivedCategory.homologyFunctor C n).map
          (DerivedCategory.triangleOfSES hS).mor₂) :=
        isIso_homologyFunctor_map_shortComplexTruncLE_g P hn
      rw [Functor.map_comp] at h
      exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor C n).map
        (DerivedCategory.triangleOfSES hS).mor₂) _
  have : IsIso (DerivedCategory.Q.map (P.shortComplexTruncLEX₃ToTruncGE (a - 1) a (by lia))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) _).2 inferInstance
  exact ⟨(asIso (DerivedCategory.Q.map
    (P.shortComplexTruncLEX₃ToTruncGE (a - 1) a _))).symm ≪≫ (asIso g :)⟩

end CochainComplex

end
