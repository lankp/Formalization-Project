/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomotopyCategoryFiveLemma.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Preliminaries.MoreOnAlgebra.HomologicalFunctorFiveLemma

/-!
# Four and five lemmas for distinguished triangles in the homotopy category

Let `C` be an abelian category and let `φ : S ⟶ T` be a morphism of distinguished triangles in
the homotopy category of cochain complexes in `C`. Each of the two triangles has a long exact
cohomology sequence, and `φ` induces a morphism between them. Splicing those sequences into
exact `CategoryTheory.ComposableArrows` and applying the four and five lemmas for an abelian
category reads off `Hⁱ(φ₃)` from `Hⁱ(φ₁)`, `Hⁱ(φ₂)` and their counterparts in degree `i + 1`.

## Main results

* `CategoryTheory.isIso_homology_of_homotopyTriangleMorphism`: the four lemma for a morphism of
  distinguished triangles in the homotopy category.
* `CategoryTheory.epi_homology_of_homotopyTriangleMorphism`: the surjectivity half of the five
  lemma for such a morphism.
* `CategoryTheory.isIso_homologyMap_mappingCone_of_homotopy` and
  `CategoryTheory.epi_homologyMap_mappingCone_of_homotopy`: the same two statements for the map of
  mapping cones induced by a homotopy-commutative square, phrased with
  `HomologicalComplex.homologyMap`.

## References

* [Stacks Project, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- The four lemma for a morphism of distinguished triangles in the homotopy category. In a
fixed degree `i`, cohomology of the third component is an isomorphism when cohomology of the
first component is an epimorphism in degree `i` and an isomorphism in degree `i + 1`, and
cohomology of the second component is an isomorphism in degree `i` and a monomorphism in degree
`i + 1`. -/
theorem isIso_homology_of_homotopyTriangleMorphism
    {S T : Triangle (HomotopyCategory C (ComplexShape.up ℤ))}
    (hS : S ∈ HomotopyCategory.Pretriangulated.distinguishedTriangles C)
    (hT : T ∈ HomotopyCategory.Pretriangulated.distinguishedTriangles C)
    (φ : S ⟶ T) (i : ℤ)
    (h1 : Epi ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map φ.hom₁))
    (h2 : IsIso ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map φ.hom₂))
    (h1' : IsIso ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) (i + 1)).map φ.hom₁))
    (h2' : Mono ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) (i + 1)).map φ.hom₂)) :
    IsIso ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map φ.hom₃) := by
  exact (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).isIso_shift_map_hom₃ rfl
    hS hT h1 h2 h1' h2'

/-- The five lemma for a morphism of distinguished triangles in the homotopy category,
surjectivity half. In a fixed degree `i`, cohomology of the third component is an epimorphism
when cohomology of the second component is an epimorphism in degree `i` and a monomorphism in
degree `i + 1`, and cohomology of the first component is an epimorphism in degree `i + 1`. -/
theorem epi_homology_of_homotopyTriangleMorphism
    {S T : Triangle (HomotopyCategory C (ComplexShape.up ℤ))}
    (hS : S ∈ HomotopyCategory.Pretriangulated.distinguishedTriangles C)
    (hT : T ∈ HomotopyCategory.Pretriangulated.distinguishedTriangles C)
    (φ : S ⟶ T) (i : ℤ)
    (h2 : Epi ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map φ.hom₂))
    (h1' : Epi ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) (i + 1)).map φ.hom₁))
    (h2' : Mono ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) (i + 1)).map φ.hom₂)) :
    Epi ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map φ.hom₃) := by
  exact (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).epi_shift_map_hom₃ rfl
    hS hT h2 h1' h2'

/-- A morphism property that respects isomorphisms holds for `Hⁱ` of a morphism of the
homotopy category coming from a map of complexes iff it holds for `homologyMap` of that map. -/
private theorem homologyFunctor_map_quotient_iff {P A : CochainComplex C ℤ} (W : MorphismProperty C)
    [W.RespectsIso] (g : P ⟶ A) (i : ℤ) :
    W ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) i).map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g)) ↔
      W (HomologicalComplex.homologyMap g i) :=
  W.arrow_mk_iso_iff (Arrow.isoMk
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app P)
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app A)
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.naturality g).symm)

variable [HasZeroObject C] {P E A B : CochainComplex C ℤ} {γ : P ⟶ E} {f : A ⟶ B}
  {α : P ⟶ A} {β : E ⟶ B}

/-- Cohomology of the map of mapping cones induced by a homotopy-commutative square is an
isomorphism in degree `i` when `Hⁱ(α)` is an epimorphism, `Hⁱ(β)` an isomorphism, `Hⁱ⁺¹(α)` an
isomorphism and `Hⁱ⁺¹(β)` a monomorphism. -/
theorem isIso_homologyMap_mappingCone_of_homotopy
    (H : Homotopy (γ ≫ β) (α ≫ f)) (i : ℤ)
    (hα : Epi (HomologicalComplex.homologyMap α i))
    (hβ : IsIso (HomologicalComplex.homologyMap β i))
    (hα' : IsIso (HomologicalComplex.homologyMap α (i + 1)))
    (hβ' : Mono (HomologicalComplex.homologyMap β (i + 1))) :
    IsIso (HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.mapOfHomotopy H) i) := by
  exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i)
    (CochainComplex.mappingCone.mapOfHomotopy H)).mp
    (isIso_homology_of_homotopyTriangleMorphism
      (HomotopyCategory.mappingCone_triangleh_distinguished γ)
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (CochainComplex.mappingCone.trianglehMapOfHomotopy H) i
      ((homologyFunctor_map_quotient_iff (MorphismProperty.epimorphisms C) α i).mpr hα)
      ((homologyFunctor_map_quotient_iff (MorphismProperty.isomorphisms C) β i).mpr hβ)
      ((homologyFunctor_map_quotient_iff (MorphismProperty.isomorphisms C) α (i + 1)).mpr hα')
      ((homologyFunctor_map_quotient_iff (MorphismProperty.monomorphisms C) β (i + 1)).mpr hβ'))

/-- Cohomology of the map of mapping cones induced by a homotopy-commutative square is an
epimorphism in degree `i` when `Hⁱ(β)` is an epimorphism, `Hⁱ⁺¹(α)` an epimorphism and
`Hⁱ⁺¹(β)` a monomorphism. -/
theorem epi_homologyMap_mappingCone_of_homotopy
    (H : Homotopy (γ ≫ β) (α ≫ f)) (i : ℤ)
    (hβ : Epi (HomologicalComplex.homologyMap β i))
    (hα' : Epi (HomologicalComplex.homologyMap α (i + 1)))
    (hβ' : Mono (HomologicalComplex.homologyMap β (i + 1))) :
    Epi (HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.mapOfHomotopy H) i) := by
  exact (homologyFunctor_map_quotient_iff (MorphismProperty.epimorphisms C)
    (CochainComplex.mappingCone.mapOfHomotopy H) i).mp
    (epi_homology_of_homotopyTriangleMorphism
      (HomotopyCategory.mappingCone_triangleh_distinguished γ)
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (CochainComplex.mappingCone.trianglehMapOfHomotopy H) i
      ((homologyFunctor_map_quotient_iff (MorphismProperty.epimorphisms C) β i).mpr hβ)
      ((homologyFunctor_map_quotient_iff (MorphismProperty.epimorphisms C) α (i + 1)).mpr hα')
      ((homologyFunctor_map_quotient_iff (MorphismProperty.monomorphisms C) β (i + 1)).mpr hβ'))

end CategoryTheory
