/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse

/-!
# Iterated derived change of rings

Let `A → B → C` be homomorphisms of commutative rings, `N` a complex of `B`-modules and `K` a
complex of `C`-modules.  Then `(M ⊗ᴸ_A N) ⊗ᴸ_B K = M ⊗ᴸ_A (N ⊗ᴸ_B K)`, naturally in `M`.

Both sides are derived extensions of scalars followed by derived tensor products.  Derived
extension of scalars is transitive, because restriction of scalars is, and it commutes with derived
tensor products; over `C` the derived tensor product is associative.

## Main definitions

* `CochainComplex.DerivedTensor.IteratedChangeOfRings.doubleBaseChangeIso`: the isomorphism.

## References

* [Stacks Project, Tag 08YU](https://stacks.math.columbia.edu/tag/08YU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe uA uB uC u v

namespace CochainComplex.DerivedTensor.IteratedChangeOfRings

attribute [local instance] HasDerivedCategory.standard

/-- `(X ⊗ᴸ Y) ⊗ᴸ Z = X ⊗ᴸ (Y ⊗ᴸ Z)`, naturally in `X`. -/
private lemma nonempty_associator {R : Type u} [CommRing R]
    (Y Z : DerivedCategory (ModuleCat.{max u v} R)) :
    Nonempty (derivedTensorProduct.{u, v} Y ⋙ derivedTensorProduct.{u, v} Z ≅
      derivedTensorProduct.{u, v} ((derivedTensorProduct.{u, v} Z).obj Y)) := by
  let := canonicalDerivedMonoidalStructure.{u, v} R
  let e (Y : DerivedCategory (ModuleCat.{max u v} R)) :
      tensorRight Y ≅ derivedTensorProduct.{u, v} Y :=
    ((flipFunctor _ _ _).mapIso (canonicalDerivedMonoidalTensorIso.{u, v} R)).app Y
  exact ⟨Functor.isoWhiskerRight (e Y).symm _ ≪≫ Functor.isoWhiskerLeft _ (e Z).symm ≪≫
    (tensorRightTensor Y Z).symm ≪≫ e _ ≪≫
    ((canonicalDerivedTensorProductGeneral.{u, v} R).tensor.flip.mapIso ((e Z).app Y))⟩

section

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)

/-- Derived extension of scalars. -/
private abbrev extension : DerivedCategory (ModuleCat.{max v uA uB} A) ⥤
    DerivedCategory (ModuleCat.{max v uA uB} B) :=
  (DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f).functor

/-- Derived extension of scalars is left adjoint to restriction of scalars. -/
private def extensionAdjunction : extension.{uA, uB, v} f ⊣
    (ModuleCat.restrictScalars.{max v uA uB} f).mapDerivedCategory :=
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f
  have : D.functor.IsLeftDerivedFunctor (F :=
      (ModuleCat.extendScalars.{uA, uB, max v uA uB} f).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q) D.comparison (HomologicalComplex.quasiIso _ _) := D.isLeftDerived
  DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{uA, uB, v} f D.functor D.comparison

/-- `- ⊗ᴸ_A N` is derived extension of scalars followed by `- ⊗ᴸ_B N`. -/
private lemma nonempty_extension_iso
    (N : CochainComplex (ModuleCat.{max v uA uB} B) ℤ) :
    Nonempty ((canonicalDerivedTensorChangeOfRings.{uA, uB, v} f N).F ≅
      extension.{uA, uB, v} f ⋙ derivedTensorProduct.{uB, max v uA} (DerivedCategory.Q.obj N)) :=
  let D := DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f
  have : D.functor.IsLeftDerivedFunctor (F := extendScalarsLarge.{v, uA, uB} f ⋙ DerivedCategory.Q)
    D.comparison (HomologicalComplex.quasiIso _ _) := D.isLeftDerived
  (canonicalDerivedTensorChangeOfRings.{uA, uB, v} f N).nonempty_iso D.functor D.comparison

/-- Derived extension of scalars commutes with derived tensor products. -/
private lemma nonempty_derivedTensorProduct_comp_extension
    (X : DerivedCategory (ModuleCat.{max v uA uB} A)) :
    Nonempty (derivedTensorProduct.{uA, max v uB} X ⋙ extension.{uA, uB, v} f ≅
      extension.{uA, uB, v} f ⋙ derivedTensorProduct.{uB, max v uA} ((extension f).obj X)) := by
  let e := (derivedExtensionScalarsTensorIso.{uA, uB, v} f
    (canonicalDerivedTensorProductGeneral.{uA, max v uB} A)
    (canonicalDerivedTensorProductGeneral.{uB, max v uA} B)
    (DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f)).iso
  refine ⟨(NatIso.ofComponents (fun Y ↦ e.app (Y, X)) fun {Y Z} g ↦ ?_).symm⟩
  have h := e.hom.naturality (X := (Y, X)) (Y := (Z, X)) (g, 𝟙 X)
  simp only [Functor.comp_map, Functor.prod_map, Functor.prod_obj, Functor.uncurry_obj_map,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

end

/-- The tensor product of K-flat resolutions of `N` and `K` is `N ⊗ᴸ_B K`. -/
private lemma nonempty_directTensor_iso {B : Type uB} {C : Type uC} [CommRing B] [CommRing C]
    (g : B →+* C) (N : CochainComplex (ModuleCat.{max v uB uC} B) ℤ)
    (K : CochainComplex (ModuleCat.{max v uB uC} C) ℤ) :
    Nonempty ((derivedTensorProduct.{uC, max v uB uC} (DerivedCategory.Q.obj K)).obj
        ((extension.{uB, uC, max v uB uC} g).obj (DerivedCategory.Q.obj N)) ≅
      DerivedCategory.Q.obj ((canonicalDerivedTensorChangeOfRings.{uB, uC, max v uB uC} g
        (CochainComplex.KFlat.chosenResolution.{uC, max v uB} K).complex).directTensor.obj
          (CochainComplex.KFlat.chosenResolution.{uB, max v uC} N).complex)) := by
  let P := CochainComplex.KFlat.chosenResolution.{uB, max v uC} N
  let L := CochainComplex.KFlat.chosenResolution.{uC, max v uB} K
  have := P.quasiIso
  have := L.quasiIso
  let T := canonicalDerivedTensorChangeOfRings.{uB, uC, max v uB uC} g L.complex
  obtain ⟨e⟩ := nonempty_extension_iso.{uB, uC, max v uB uC} g L.complex
  have := T.isIso_alphaF P.complex P.kFlat
  exact ⟨((canonicalDerivedTensorProductGeneral.{uC, max v uB uC} C).tensor.flip.mapIso
      (asIso (DerivedCategory.Q.map L.π)).symm).app _ ≪≫
    (extension.{uB, uC, max v uB uC} g ⋙ derivedTensorProduct.{uC, max v uB uC} _).mapIso
      (asIso (DerivedCategory.Q.map P.π)).symm ≪≫ e.symm.app _ ≪≫
    asIso (T.alphaF.app P.complex)⟩

variable {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C)

/-- Derived extension of scalars is transitive. -/
private def extensionComp :
    extension.{uA, uB, max v uA uB uC} f ⋙ extension.{uB, uC, max v uA uB uC} g ≅
      extension.{uA, uC, max v uA uB uC} (g.comp f) :=
  ((extensionAdjunction.{uA, uB, max v uA uB uC} f).comp
    (extensionAdjunction.{uB, uC, max v uA uB uC} g)).leftAdjointUniq
      ((extensionAdjunction.{uA, uC, max v uA uB uC} (g.comp f)).ofNatIsoRight
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
            (ModuleCat.restrictScalarsComp.{max v uA uB uC} f g) ≪≫
          DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _))

variable (N : CochainComplex (ModuleCat.{max v uA uB uC} B) ℤ)
  (K : CochainComplex (ModuleCat.{max v uA uB uC} C) ℤ)

private lemma nonempty_doubleBaseChangeIso :
    Nonempty ((canonicalDerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N).F ⋙
        (canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K).F ≅
      (canonicalDerivedTensorChangeOfRings.{uA, uC, max v uA uB uC} (g.comp f)
        ((canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g
            (CochainComplex.KFlat.chosenResolution.{uC, max v uA uB} K).complex).directTensor.obj
          (CochainComplex.KFlat.chosenResolution.{uB, max v uA uC} N).complex)).F) := by
  obtain ⟨e₁⟩ := nonempty_extension_iso.{uA, uB, max v uA uB uC} f N
  obtain ⟨e₂⟩ := nonempty_extension_iso.{uB, uC, max v uA uB uC} g K
  obtain ⟨e₃⟩ := nonempty_directTensor_iso.{uB, uC, max v uA} g N K
  obtain ⟨e₄⟩ := nonempty_extension_iso.{uA, uC, max v uA uB uC} (g.comp f) _
  obtain ⟨e₅⟩ := nonempty_derivedTensorProduct_comp_extension.{uB, uC, max v uA uB uC} g
    (DerivedCategory.Q.obj N)
  obtain ⟨e₆⟩ := nonempty_associator.{uC, max v uA uB uC}
    ((extension.{uB, uC, max v uA uB uC} g).obj (DerivedCategory.Q.obj N)) (DerivedCategory.Q.obj K)
  exact ⟨calc
    _ ≅ (extension f ⋙ derivedTensorProduct _) ⋙ extension g ⋙ derivedTensorProduct _ :=
      Functor.isoWhiskerRight e₁ _ ≪≫ Functor.isoWhiskerLeft _ e₂
    _ ≅ extension f ⋙ (derivedTensorProduct _ ⋙ extension g) ⋙ derivedTensorProduct _ := .refl _
    _ ≅ extension f ⋙ (extension g ⋙ derivedTensorProduct _) ⋙ derivedTensorProduct _ :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e₅ _)
    _ ≅ (extension f ⋙ extension g) ⋙ derivedTensorProduct _ ⋙ derivedTensorProduct _ := .refl _
    _ ≅ extension (g.comp f) ⋙ derivedTensorProduct _ :=
      Functor.isoWhiskerRight (extensionComp.{uA, uB, uC, v} f g) _ ≪≫
        Functor.isoWhiskerLeft _ (e₆ ≪≫
          (canonicalDerivedTensorProductGeneral.{uC, max v uA uB uC} C).tensor.flip.mapIso e₃)
    _ ≅ _ := e₄.symm⟩

/-- `(M ⊗ᴸ_A N) ⊗ᴸ_B K = M ⊗ᴸ_A (N ⊗ᴸ_B K)`, naturally in `M`.  On the right, `N ⊗ᴸ_B K` is
represented by the tensor product of K-flat resolutions. -/
@[no_expose]
def doubleBaseChangeIso :
    (canonicalDerivedTensorChangeOfRings.{uA, uB, max v uA uB uC} f N).F ⋙
        (canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g K).F ≅
      (canonicalDerivedTensorChangeOfRings.{uA, uC, max v uA uB uC} (g.comp f)
        ((canonicalDerivedTensorChangeOfRings.{uB, uC, max v uA uB uC} g
            (CochainComplex.KFlat.chosenResolution.{uC, max v uA uB} K).complex).directTensor.obj
          (CochainComplex.KFlat.chosenResolution.{uB, max v uA uC} N).complex)).F :=
  Classical.choice (nonempty_doubleBaseChangeIso f g N K)

end CochainComplex.DerivedTensor.IteratedChangeOfRings

end
