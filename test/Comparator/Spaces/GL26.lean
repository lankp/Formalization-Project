/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TriangulatedCategories.WeakApproximability.Defs
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import TriangulatedCategories.Generation.ClassicalGenerators
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme

/-!
# The solution of the second-tier comparator for [GL26]

Each statement of `preprints/Spaces/GL26.lean`, proved from the library's tagged theorem: the
solution module of `comparator/Spaces/GL26.json`.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.8**, by `DCAG.AlgebraicSpace.ofHom_represents_of_mem_range`. -/
theorem lem_factor_residual_gerbes {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS}
    (t : DCAG.AlgebraicSpace.fieldSpace hS hk σ ⟶ X)
    {p : Pts X} (hp : p ∈ Set.range (ptsMap t)) : (ofHom t).Represents p :=
  ofHom_represents_of_mem_range t hp

/-- **Remark 3.11**, by `DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure`. -/
theorem rmk_topological_fact_for_stacks
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (q : Pts X) :
    ∃ p : Pts X, IsClosedPt p ∧ p ∈ closure ({q} : Set (Pts X)) :=
  exists_isClosedPt_mem_closure hXqc hXqs q

section CompactGeneration

open DCAG.WeakApproximability

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [LocallySmall.{w} C]
  [HasCoproducts.{w} C]

/-- **Lemma 2.4**, by
`DCAG.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb`.
-/
theorem lem_localizing_iff_cpt_gen {G : C} (hG : IsCompactAb.{w} G) :
    IsZeroDetecting G ↔
      DCAG.CategoricalPreliminaries.ObjectProperty.localizingClosure.{w}
        (ObjectProperty.singleton G) = ⊤ :=
  CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb hG

/-- **Lemma 2.5**, by
`DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty`. -/
theorem lem_equivalence_or_fully_faithful_via_compacts {D : Type u₂} [Category.{v₂} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [LocallySmall.{w} D] [HasCoproducts.{w} D]
    (hC : ∃ P : C, IsCompactAb.{w} P ∧ IsZeroDetecting P)
    (hD : ∃ P : D, IsCompactAb.{w} P ∧ IsZeroDetecting P) {F : C ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] {G : D ⥤ C} (adj : F ⊣ G)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] :
    F.IsEquivalence ↔
      IsEquivalenceOn (IsCompactAb.{w} (C := C)) (IsCompactAb.{w} (C := D)) F := by
  obtain ⟨P, hP, hP'⟩ := hC
  obtain ⟨P₁, hP₁, hP₁'⟩ := hD
  exact Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty adj hP hP' hP₁ hP₁'

end CompactGeneration

section EllipticFibration

open DCAG.Examples.Elliptic

/-- **Reminder 11.2**, by `DCAG.Examples.Elliptic.isEllipticFibration_iff`. -/
theorem rem_elliptic_fibration {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    IsEllipticFibration f ↔
      Space.IsNoetherian B S hS B.contains_terminal X.1 ∧ Space.IsNoetherian B S hS
        B.contains_terminal Y.1 ∧
        Space.IsProper B S hS f.hom ∧ Space.IsGorenstein B S hS f.hom ∧
        ∀ p : points B S hS X.1, ∃ x : FieldValuedPoint B S hS X.1, x.class B S hS X.1 = p ∧
          ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
              (g : yonedaSpace B S hS W ⟶ Y),
            IsPullback g (ObjectProperty.homMk (yoneda.map π)) f
                (ObjectProperty.homMk (yonedaEquiv.symm x.value) :
                  yonedaSpace B S hS (x.siteObject B S hS X.1) ⟶ X) ∧
              GeometricallyIntegral (Y := Spec (.of x.carrier))
                ((BigFppfOver.toScheme B S hS).map π) ∧
              topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj W) = 1 ∧
              genus (k := x.carrier) ((BigFppfOver.toScheme B S hS).map π) = 1 :=
  isEllipticFibration_iff f

end EllipticFibration

end

end GL26
