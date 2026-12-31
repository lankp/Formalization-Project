/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.ProductOfSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CoordinateMatrix
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity

/-!
# The matrix of the determinantal partners

Let $x_0, \dots, x_3$ be the coordinates of $\mathbf{P}^3$. The two determinantal partners are the
projective bundles of the cokernels of the morphism
$\theta \colon \mathcal{O}^2 \to \mathcal{O}(1) \oplus \mathcal{O}(2)$ with the matrix
$$\begin{pmatrix} x_0 & -(x_1^2 + x_2^2) \\ x_1 & x_0^2 \end{pmatrix}$$
and of its dual. The rows of the matrix are the images of the basis, so $\theta$ is the morphism
$\vartheta^\vee$ of [Lan26n, Proposition 4.18]. The determinant of the matrix is
$x_0^3 + x_1^3 + x_1 x_2^2$.

## Main definitions

* `DCAG.DeterminantalPartners.partnerMatrix`: the matrix.
* `DCAG.DeterminantalPartners.partnerMorphism`: the morphism $\theta$.

## Main results

* `DCAG.DeterminantalPartners.hasCoordinateMatrix_partnerMorphism`: on each open subset
  $x_j \ne 0$ the morphism is given by the matrix.
* `DCAG.DeterminantalPartners.partnerMatrix_relations_iff`,
  `DCAG.DeterminantalPartners.partnerMatrix_transpose_relations_iff`: the equations of the
  two projective bundles.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*, Proposition 4.18

## Tags

determinantal variety, projective bundle
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory MvPolynomial
open DCAG.RelativeProj

universe u

namespace DCAG.DeterminantalPartners

/-- The indices of the coordinates of $\mathbf{P}^3$, in the universe `u`. It is an abbreviation, so
that the numerals of `Fin 4` apply. -/
abbrev CoordinateIndex : Type u := ULift.{u} (Fin 4)

/-- A property holds for all indices of coordinates of $\mathbf{P}^3$ exactly if it holds for the
four of them. -/
theorem forall_coordinateIndex {p : CoordinateIndex.{u} → Prop} :
    (∀ n, p n) ↔ p ⟨0⟩ ∧ p ⟨1⟩ ∧ p ⟨2⟩ ∧ p ⟨3⟩ :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h0, h1, h2, h3⟩ ⟨n⟩ ↦ by fin_cases n <;> assumption⟩

/-- The matrix with the rows $(x_0, -(x_1^2 + x_2^2))$ and $(x_1, x_0^2)$. -/
def partnerMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial CoordinateIndex.{u} ℤ) :=
  !![X ⟨0⟩, -(X ⟨1⟩ ^ 2 + X ⟨2⟩ ^ 2); X ⟨1⟩, X ⟨0⟩ ^ 2]

/-- The values of the entries of `partnerMatrix` at a point `x`. -/
theorem evalMatrix_partnerMatrix {R : Type*} [CommRing R] (x : CoordinateIndex.{u} → R) :
    evalMatrix partnerMatrix x =
      !![x ⟨0⟩, -(x ⟨1⟩ ^ 2 + x ⟨2⟩ ^ 2); x ⟨1⟩, x ⟨0⟩ ^ 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [evalMatrix, partnerMatrix]

section Relations

variable {R : Type*} [CommRing R] (x : CoordinateIndex.{u} → R) (l : Fin 2 → R)

/-- The equations of the first projective bundle: $x_0 l_0 = (x_1^2 + x_2^2) l_1$ and
$x_1 l_0 = -x_0^2 l_1$. -/
theorem partnerMatrix_relations_iff :
    (∀ r, evalMatrix partnerMatrix x r 0 * l 0 + evalMatrix partnerMatrix x r 1 * l 1 = 0) ↔
      x ⟨0⟩ * l 0 - (x ⟨1⟩ ^ 2 + x ⟨2⟩ ^ 2) * l 1 = 0 ∧ x ⟨1⟩ * l 0 + x ⟨0⟩ ^ 2 * l 1 = 0 := by
  rw [Fin.forall_fin_two, evalMatrix_partnerMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_mul, sub_eq_add_neg]

/-- The equations of the second projective bundle: $x_0 l_0 = -x_1 l_1$ and
$(x_1^2 + x_2^2) l_0 = x_0^2 l_1$. -/
theorem partnerMatrix_transpose_relations_iff :
    (∀ r, evalMatrix partnerMatrix.transpose x r 0 * l 0 +
      evalMatrix partnerMatrix.transpose x r 1 * l 1 = 0) ↔
      x ⟨0⟩ * l 0 + x ⟨1⟩ * l 1 = 0 ∧ -(x ⟨1⟩ ^ 2 + x ⟨2⟩ ^ 2) * l 0 + x ⟨0⟩ ^ 2 * l 1 = 0 := by
  rw [Fin.forall_fin_two, evalMatrix_transpose, evalMatrix_partnerMatrix]
  simp

end Relations

attribute [local instance] DCAG.AlgebraicGeometry.ThetaMul.schemeMonoidal

variable (S : Scheme.{u}) {T : Scheme.{u}}

/-- The projective space $\mathbf{P}^3_S$, as the projective bundle of the free module. It is an
abbreviation, so that the lemmas on projective bundles apply. -/
abbrev projectiveThreeSpace : Scheme.{u} := projectiveBundle S (freeModule (T := S) CoordinateIndex)

/-- The sheaf $\mathcal{O}(1)$ on $\mathbf{P}^3_S$. It is an abbreviation, so that the lemmas on the
tautological quotient apply. -/
abbrev twistOne : (projectiveThreeSpace S).Modules :=
  tautologicalDatumTwist (freeModule (T := S) CoordinateIndex)

/-- The sheaf $\mathcal{O}(2) = \mathcal{O}(1) \otimes \mathcal{O}(1)$ on $\mathbf{P}^3_S$. It is an
abbreviation, so that the lemmas on tensor products apply. -/
abbrev twistTwo : (projectiveThreeSpace S).Modules := twistOne S ⊗ twistOne S

/-- The section $x_i x_k$ of $\mathcal{O}(2)$. -/
def coordinateProduct (i k : CoordinateIndex.{u}) :
    Scheme.unitModule (projectiveThreeSpace S) ⟶ twistTwo S :=
  (λ_ (𝟙_ (projectiveThreeSpace S).Modules)).inv ≫ (coordinateSection i ⊗ₘ coordinateSection k)

/-- The morphism $\theta \colon \mathcal{O}^2 \to \mathcal{O}(1) \oplus \mathcal{O}(2)$ of the
determinantal partners. -/
def partnerMorphism : Scheme.unitPair (projectiveThreeSpace S) ⟶ twistOne S ⊞ twistTwo S :=
  biprod.desc
    (biprod.lift (coordinateSection ⟨0⟩)
      (-(coordinateProduct S ⟨1⟩ ⟨1⟩ + coordinateProduct S ⟨2⟩ ⟨2⟩)))
    (biprod.lift (coordinateSection ⟨1⟩) (coordinateProduct S ⟨0⟩ ⟨0⟩))

variable {S} in
/-- On a scheme over $x_j \ne 0$ the sheaf $\mathcal{O}(2)$ has a generator such that $x_i x_k$ is
the product of the coordinates $x_i/x_j$ and $x_k/x_j$. -/
private theorem exists_iso_pullback_twistTwo (j : CoordinateIndex.{u})
    (f : T ⟶ projectiveThreeSpace S) (hf : Set.range f.base ⊆ coordinateOpen S j) :
    ∃ t : Scheme.unitModule T ≅ (Scheme.Modules.pullback f).obj (twistTwo S), ∀ i k,
      (Scheme.Modules.pullbackUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map (coordinateProduct S i k) =
      Scheme.unitScalar (affineCoordinate j f hf i * affineCoordinate j f hf k) ≫ t.hom := by
  let _ : (Scheme.Modules.pullback f).Monoidal :=
    DCAG.PullbackTensorCoherence.pullbackComparisonMonoidal f.toLRSHom.toShHom
  let e : 𝟙_ T.Modules ≅ (Scheme.Modules.pullback f).obj (𝟙_ (projectiveThreeSpace S).Modules) :=
    (Scheme.Modules.pullbackUnitIso f).symm
  obtain ⟨t, ht⟩ := (Scheme.Modules.pullback f).exists_iso_obj_tensorObj e
    (coordinateTrivialization j f hf) (coordinateTrivialization j f hf)
  refine ⟨t, fun i k ↦ ?_⟩
  rw [← Scheme.unitScalar_comp]
  exact ht (coordinateSection i) (coordinateSection k) _ _ (pullback_map_coordinateSection j f hf i)
    (pullback_map_coordinateSection j f hf k)

/-- **The morphism $\theta$ is given by the matrix of the determinantal partners.** -/
theorem hasCoordinateMatrix_partnerMorphism :
    HasCoordinateMatrix (partnerMorphism S) partnerMatrix := by
  intro j T f hf
  let u := (Scheme.Modules.pullbackUnitIso f).inv
  obtain ⟨t, ht⟩ := exists_iso_pullback_twistTwo j f hf
  have hx (i) := pullback_map_coordinateSection j f hf i
  have hxx : u ≫ (Scheme.Modules.pullback f).map
      (-(coordinateProduct S ⟨1⟩ ⟨1⟩ + coordinateProduct S ⟨2⟩ ⟨2⟩)) = Scheme.unitScalar
        (-(affineCoordinate j f hf ⟨1⟩ ^ 2 + affineCoordinate j f hf ⟨2⟩ ^ 2)) ≫ t.hom := by
    rw [Functor.map_neg, Preadditive.comp_neg, Functor.map_add, Preadditive.comp_add, ht, ht,
      Scheme.unitScalar_neg, Scheme.unitScalar_add, Preadditive.neg_comp, Preadditive.add_comp, sq,
      sq]
  refine ⟨Scheme.pullbackUnitPairIso f,
    (Scheme.Modules.pullback f).biprodObjIso (coordinateTrivialization j f hf) t, ?_⟩
  rw [evalMatrix_partnerMatrix]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [Scheme.pullbackUnitPairIso, Functor.biprodObjIso, biprod.inl_desc_assoc, Category.assoc,
      ← Functor.map_comp, partnerMorphism, biprod.inl_desc, Scheme.unitPairMap,
      biprod.inl_desc_assoc]
    exact Functor.map_lift_eq_lift_comp_biprodObjIso _ _ t u _ _ _ _ (hx ⟨0⟩) hxx
  · rw [Scheme.pullbackUnitPairIso, Functor.biprodObjIso, biprod.inr_desc_assoc, Category.assoc,
      ← Functor.map_comp, partnerMorphism, biprod.inr_desc, Scheme.unitPairMap,
      biprod.inr_desc_assoc]
    exact Functor.map_lift_eq_lift_comp_biprodObjIso _ _ t u _ _ _ _ (hx ⟨1⟩)
      ((ht ⟨0⟩ ⟨0⟩).trans (by simp [sq]))

end DCAG.DeterminantalPartners
