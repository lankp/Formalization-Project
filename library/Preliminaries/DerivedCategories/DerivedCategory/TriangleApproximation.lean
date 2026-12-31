/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TriangleApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Morphisms of the derived category that are isomorphisms on cohomology in high degrees

Let `m` be an integer. The conditions below on a morphism `φ` of the derived category of an abelian
category are that `Hⁱ(φ)` is an isomorphism for `i > m` and an epimorphism for `i = m`.

## Main results

* `DerivedCategory.triangle_obj₃_isLE_of_approximation`,
  `DerivedCategory.approximation_of_triangle_isLE`: the first morphism of a distinguished triangle
  satisfies them if and only if the third object lies in `D^{≤ m - 1}`.
* `DerivedCategory.approximation_of_isLE_functor`: a triangulated functor that carries `D^{≤ c}`
  into `D^{≤ c + e}` for all `c` carries `φ` to a morphism that satisfies them for `m + e`.
* `DerivedCategory.isLE_Q_obj_of_approximation`: if the source of `φ` is a complex that is zero in
  degrees `> c`, then its target lies in `D^{≤ max m c}`.

## References

* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- If `Hⁱ(φ)` is an isomorphism for `i > s` and an epimorphism for `i = s`, then it is an
epimorphism for `i ≥ s`. -/
theorem epi_homologyMap_of_le {Y Z : DerivedCategory A} (φ : Y ⟶ Z) (s t : ℤ) (hst : s ≤ t)
    (hiso : ∀ i : ℤ, s < i → IsIso ((homologyFunctor A i).map φ))
    (hepi : Epi ((homologyFunctor A s).map φ)) :
    Epi ((homologyFunctor A t).map φ) := by
  rcases eq_or_lt_of_le hst with rfl | h
  · exact hepi
  · have := hiso t h
    infer_instance

/-- Let `T` be a distinguished triangle. If `Hⁱ` of its first morphism is an isomorphism for `i > m`
and an epimorphism for `i = m`, then its third object lies in `D^{≤ m - 1}`. -/
theorem triangle_obj₃_isLE_of_approximation
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    (hiso : ∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map T.mor₁))
    (hepi : Epi ((homologyFunctor A m).map T.mor₁)) :
    T.obj₃.IsLE (m - 1) := by
  rw [isLE_iff]
  intro i hi
  have hi' : m ≤ i := by lia
  have hαepi := epi_homologyMap_of_le T.mor₁ m i hi' hiso hepi
  have hβ : (homologyFunctor A i).map T.mor₂ = 0 :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 hαepi
  have hδα : HomologySequence.δ T i (i + 1) rfl = 0 := by
    apply (HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).1
    exact @IsIso.mono_of_iso _ _ _ _ _ (hiso (i + 1) (by lia))
  exact (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros hβ hδα

/-- Let `T` be a distinguished triangle whose third object lies in `D^{≤ m - 1}`. Then `Hⁱ` of its
first morphism is an isomorphism for `i > m` and an epimorphism for `i = m`. -/
theorem approximation_of_triangle_isLE
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    (hLE : T.obj₃.IsLE (m - 1)) :
    (∀ i : ℤ, m < i → IsIso ((homologyFunctor A i).map T.mor₁)) ∧
      Epi ((homologyFunctor A m).map T.mor₁) := by
  have hepi : ∀ i : ℤ, m ≤ i → Epi ((homologyFunctor A i).map T.mor₁) := fun i hi ↦ by
    rw [HomologySequence.epi_homologyMap_mor₁_iff T hT i]
    exact (isZero_of_isLE T.obj₃ (m - 1) i (by lia)).eq_of_tgt _ _
  refine ⟨fun i hi ↦ ?_, hepi m le_rfl⟩
  have := hepi i hi.le
  have : Mono ((homologyFunctor A i).map T.mor₁) := by
    rw [HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by lia)]
    exact (isZero_of_isLE T.obj₃ (m - 1) (i - 1) (by lia)).eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- Let `F` be a triangulated functor that carries `D^{≤ c}` into `D^{≤ c + e}` for all `c`. If
`Hⁱ(φ)` is an isomorphism for `i > s` and an epimorphism for `i = s`, then `Hⁱ(F(φ))` is an
isomorphism for `i > s + e` and an epimorphism for `i = s + e`. -/
theorem approximation_of_isLE_functor
    (F : DerivedCategory A ⥤ DerivedCategory A) [F.CommShift ℤ] [F.IsTriangulated] (e : ℤ)
    (hF : ∀ (Z : DerivedCategory A) (c : ℤ), Z.IsLE c → (F.obj Z).IsLE (c + e))
    {Y Z : DerivedCategory A} (φ : Y ⟶ Z) (s : ℤ)
    (hiso : ∀ i : ℤ, s < i → IsIso ((homologyFunctor A i).map φ))
    (hepi : Epi ((homologyFunctor A s).map φ)) :
    (∀ i : ℤ, s + e < i → IsIso ((homologyFunctor A i).map (F.map φ))) ∧
      Epi ((homologyFunctor A (s + e)).map (F.map φ)) := by
  obtain ⟨Cn, g, h, hT⟩ := distinguished_cocone_triangle φ
  have hC : Cn.IsLE (s - 1) := triangle_obj₃_isLE_of_approximation _ hT s hiso hepi
  have hFC₀ := hF Cn (s - 1) hC
  have hFC : (F.obj Cn).IsLE (s + e - 1) :=
    TStructure.t.isLE_of_le _ (s - 1 + e) (s + e - 1) (by lia)
  exact approximation_of_triangle_isLE _ (F.map_distinguished _ hT) (s + e) hFC

/-- Let `P` be a complex that is zero in degrees `> c` and `α : P ⟶ K` a morphism of the derived
category such that `Hⁱ(α)` is an isomorphism for `i > s`. Then `K` lies in `D^{≤ max s c}`. -/
theorem isLE_Q_obj_of_approximation {P K : CochainComplex A ℤ} (s c : ℤ)
    (hPz : ∀ j : ℤ, c < j → IsZero (P.X j)) (α : Q.obj P ⟶ Q.obj K)
    (hiso : ∀ j : ℤ, s < j → IsIso ((homologyFunctor A j).map α)) :
    (Q.obj K).IsLE (max s c) := by
  have : P.IsStrictlyLE c := (CochainComplex.isStrictlyLE_iff P c).2 hPz
  rw [isLE_iff]
  intro j hj
  have h3 : IsIso ((homologyFunctor A j).map α) := hiso j (by lia)
  exact (isZero_of_isLE (Q.obj P) c j (by lia)).of_iso
    (asIso ((homologyFunctor A j).map α)).symm

/-- Let `P` be a complex that is zero in degrees `> c` and `α : P ⟶ K` a morphism of complexes such
that `Hⁱ(α)` is an isomorphism for `i > s`. Then `K` lies in `D^{≤ max s c}`. -/
theorem isLE_Q_obj_of_homologyMap_approximation {P K : CochainComplex A ℤ} (s c : ℤ)
    (hPz : ∀ j : ℤ, c < j → IsZero (P.X j)) (α : P ⟶ K)
    (hiso : ∀ j : ℤ, s < j → IsIso (HomologicalComplex.homologyMap α j)) :
    (Q.obj K).IsLE (max s c) :=
  isLE_Q_obj_of_approximation s c hPz (Q.map α) fun j hj ↦
    (NatIso.isIso_map_iff (homologyFunctorFactors A j) α).mpr (hiso j hj)

end DerivedCategory

end
