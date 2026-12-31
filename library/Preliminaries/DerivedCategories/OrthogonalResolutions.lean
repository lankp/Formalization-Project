/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/OrthogonalResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DerivedCategories.Computing

/-!
# Derived functors from resolutions by orthogonal objects

Let `𝒩` be a triangulated subcategory of a triangulated category `C`, and let `𝒩.trW` be the class
of the morphisms with cone in `𝒩`. Let `F` be a functor on `C`.

## Main definitions

* `CategoryTheory.structuredArrowMkIdIsInitial`, `CategoryTheory.costructuredArrowMkIdIsTerminal`:
  if a functor `L` is bijective on the morphisms from `P` (to `I`), then the identity of `L(P)` (of
  `L(I)`) is an initial (terminal) object of the category of arrows from `L(P)` (to `L(I)`).

## Main results

* `CategoryTheory.ObjectProperty.isIso_of_trW_of_leftOrthogonal`,
  `CategoryTheory.ObjectProperty.isIso_of_trW_of_rightOrthogonal`: a morphism in `𝒩.trW` between two
  objects orthogonal to `𝒩` is an isomorphism.
* `CategoryTheory.ObjectProperty.hasLeftDerivedFunctor_of_leftOrthogonal_resolutions`: if every
  object has a morphism in `𝒩.trW` from a left orthogonal object, then `F` has a left derived
  functor.
* `CategoryTheory.ObjectProperty.hasRightDerivedFunctor_of_rightOrthogonal_resolutions`: if every
  object has a morphism in `𝒩.trW` to a right orthogonal object, then `F` has a right derived
  functor.
* `isRightDerivable_and_computesRightDerived_of_rightOrthogonal_resolutions`:
  the right derived functor is then defined everywhere, and the right orthogonal objects compute it.

## References

* [Stacks Project, Tag 05S8](https://stacks.math.columbia.edu/tag/05S8)
* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV)
* [Stacks Project, Tag 05SX](https://stacks.math.columbia.edu/tag/05SX)
* [Stacks Project, Tag 06XN](https://stacks.math.columbia.edu/tag/06XN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H]

/-- If `L` is bijective on the morphisms from `P`, then the identity of `L(P)` is an initial object
of the category of arrows from `L(P)` to objects `L(Y)`. -/
noncomputable def structuredArrowMkIdIsInitial (L : C ⥤ D) (P : C)
    (h : ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    IsInitial (StructuredArrow.mk (𝟙 (L.obj P)) : StructuredArrow (L.obj P) L) :=
  IsInitial.ofUniqueHom
    (fun g ↦ StructuredArrow.homMk ((Equiv.ofBijective _ (h g.right)).symm g.hom) (by
      simpa using Equiv.ofBijective_apply_symm_apply _ (h g.right) g.hom))
    (fun g m ↦ StructuredArrow.hom_ext _ _ (by
      change StructuredArrow.Hom.right m = (Equiv.ofBijective _ (h g.right)).symm g.hom
      rw [Equiv.eq_symm_apply]
      simpa using m.w))

/-- If `L` is bijective on the morphisms to `I`, then the identity of `L(I)` is a terminal object of
the category of arrows to `L(I)` from objects `L(Y)`. -/
noncomputable def costructuredArrowMkIdIsTerminal (L : C ⥤ D) (I : C)
    (h : ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    IsTerminal (CostructuredArrow.mk (𝟙 (L.obj I)) : CostructuredArrow L (L.obj I)) :=
  IsTerminal.ofUniqueHom
    (fun g ↦ CostructuredArrow.homMk ((Equiv.ofBijective _ (h g.left)).symm g.hom) (by
      simpa using Equiv.ofBijective_apply_symm_apply _ (h g.left) g.hom))
    (fun g m ↦ CostructuredArrow.hom_ext _ _ (by
      change CostructuredArrow.Hom.left m = (Equiv.ofBijective _ (h g.left)).symm g.hom
      rw [Equiv.eq_symm_apply]
      simpa using m.w))

/-- If `L` is bijective on the morphisms from `P`, then every functor has a pointwise right Kan
extension along `L` at `L(P)`. -/
lemma hasPointwiseRightKanExtensionAt_of_bijective (L : C ⥤ D) (F : C ⥤ H) (P : C)
    (h : ∀ Y : C, Function.Bijective (L.map : (P ⟶ Y) → (L.obj P ⟶ L.obj Y))) :
    Functor.HasPointwiseRightKanExtensionAt L F (L.obj P) :=
  ⟨_, limitOfDiagramInitial (structuredArrowMkIdIsInitial L P h) _⟩

/-- If `L` is bijective on the morphisms to `I`, then every functor has a pointwise left Kan
extension along `L` at `L(I)`. -/
lemma hasPointwiseLeftKanExtensionAt_of_bijective (L : C ⥤ D) (F : C ⥤ H) (I : C)
    (h : ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    Functor.HasPointwiseLeftKanExtensionAt L F (L.obj I) :=
  ⟨_, colimitOfDiagramTerminal (costructuredArrowMkIdIsTerminal L I h) _⟩

namespace ObjectProperty

/-- A morphism `f : X ⟶ Y` is an isomorphism if `L(f)` is and `L` is surjective on the morphisms
from `Y` to `X` and injective on the endomorphisms of `X` and `Y`. -/
private theorem isIso_of_map_injective_of_surjective {L : C ⥤ D} {X Y : C} (f : X ⟶ Y)
    [IsIso (L.map f)] (hs : Function.Surjective (L.map : (Y ⟶ X) → _))
    (hX : Function.Injective (L.map : (X ⟶ X) → _))
    (hY : Function.Injective (L.map : (Y ⟶ Y) → _)) : IsIso f := by
  obtain ⟨g, hg⟩ := hs (inv (L.map f))
  exact ⟨g, hX (by simp [hg]), hY (by simp [hg])⟩

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (𝒩 : ObjectProperty C) [𝒩.IsTriangulated]

/-- A morphism in `𝒩.trW` between two objects left orthogonal to `𝒩` is an isomorphism. -/
lemma isIso_of_trW_of_leftOrthogonal {X Y : C} (f : X ⟶ Y) (hf : 𝒩.trW f)
    (hX : 𝒩.leftOrthogonal X) (hY : 𝒩.leftOrthogonal Y) : IsIso f :=
  have : IsIso (𝒩.trW.Q.map f) := Localization.inverts 𝒩.trW.Q 𝒩.trW f hf
  isIso_of_map_injective_of_surjective (L := 𝒩.trW.Q) f
    (leftOrthogonal.map_bijective_of_isTriangulated hY 𝒩.trW.Q X).surjective
    (leftOrthogonal.map_bijective_of_isTriangulated hX 𝒩.trW.Q X).injective
    (leftOrthogonal.map_bijective_of_isTriangulated hY 𝒩.trW.Q Y).injective

/-- A morphism in `𝒩.trW` between two objects right orthogonal to `𝒩` is an isomorphism. -/
lemma isIso_of_trW_of_rightOrthogonal {X Y : C} (f : X ⟶ Y) (hf : 𝒩.trW f)
    (hX : 𝒩.rightOrthogonal X) (hY : 𝒩.rightOrthogonal Y) : IsIso f :=
  have : IsIso (𝒩.trW.Q.map f) := Localization.inverts 𝒩.trW.Q 𝒩.trW f hf
  isIso_of_map_injective_of_surjective (L := 𝒩.trW.Q) f
    (rightOrthogonal.map_bijective_of_isTriangulated hX 𝒩.trW.Q Y).surjective
    (rightOrthogonal.map_bijective_of_isTriangulated hX 𝒩.trW.Q X).injective
    (rightOrthogonal.map_bijective_of_isTriangulated hY 𝒩.trW.Q Y).injective

section Left

variable (F : C ⥤ H)
  (hres : ∀ X : C, ∃ (P : C) (s : P ⟶ X), 𝒩.trW s ∧ 𝒩.leftOrthogonal P)

include hres

/-- If every object has a morphism in `𝒩.trW` from a left orthogonal object, then every functor has
a pointwise left derived functor. -/
lemma hasPointwiseLeftDerivedFunctor_of_leftOrthogonal_resolutions :
    F.HasPointwiseLeftDerivedFunctor 𝒩.trW := by
  intro X
  obtain ⟨P, s, hs, hP⟩ := hres X
  rw [← F.hasPointwiseLeftDerivedFunctorAt_iff_of_mem 𝒩.trW s hs,
    F.hasPointwiseLeftDerivedFunctorAt_iff 𝒩.trW.Q 𝒩.trW P]
  exact hasPointwiseRightKanExtensionAt_of_bijective 𝒩.trW.Q F P
    (leftOrthogonal.map_bijective_of_isTriangulated hP 𝒩.trW.Q)

/-- If every object has a morphism in `𝒩.trW` from a left orthogonal object, then every functor has
a left derived functor. -/
lemma hasLeftDerivedFunctor_of_leftOrthogonal_resolutions :
    F.HasLeftDerivedFunctor 𝒩.trW :=
  have := 𝒩.hasPointwiseLeftDerivedFunctor_of_leftOrthogonal_resolutions F hres
  F.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor 𝒩.trW

end Left

section Right

variable (F : C ⥤ H)
  (hres : ∀ X : C, ∃ (I : C) (s : X ⟶ I), 𝒩.trW s ∧ 𝒩.rightOrthogonal I)

include hres

/-- If every object has a morphism in `𝒩.trW` to a right orthogonal object, then the right derived
functor of every functor is defined everywhere, and the right orthogonal objects compute it. -/
lemma isRightDerivable_and_computesRightDerived_of_rightOrthogonal_resolutions
    (hSat : 𝒩.trW.IsSaturatedMultiplicative) :
    F.IsRightDerivable 𝒩.trW ∧
      ∀ I : C, 𝒩.rightOrthogonal I → F.ComputesRightDerived 𝒩.trW I :=
  DCAG.DerivedFunctor.Computing.rightDerived_everywhereDefined_and_computes F 𝒩.trW hSat
    {I | 𝒩.rightOrthogonal I} hres
    (fun {_ _} s hs hX hX' ↦
      have := 𝒩.isIso_of_trW_of_rightOrthogonal s hs hX hX'; inferInstance)

/-- If every object has a morphism in `𝒩.trW` to a right orthogonal object, then the right derived
functor of every functor is defined everywhere. -/
lemma isRightDerivable_of_rightOrthogonal_resolutions
    (hSat : 𝒩.trW.IsSaturatedMultiplicative) : F.IsRightDerivable 𝒩.trW :=
  (𝒩.isRightDerivable_and_computesRightDerived_of_rightOrthogonal_resolutions F hres hSat).1

/-- If every object has a morphism in `𝒩.trW` to a right orthogonal object, then every functor has a
pointwise right derived functor. -/
lemma hasPointwiseRightDerivedFunctor_of_rightOrthogonal_resolutions :
    F.HasPointwiseRightDerivedFunctor 𝒩.trW := by
  intro X
  obtain ⟨I, s, hs, hI⟩ := hres X
  rw [F.hasPointwiseRightDerivedFunctorAt_iff_of_mem 𝒩.trW s hs,
    F.hasPointwiseRightDerivedFunctorAt_iff 𝒩.trW.Q 𝒩.trW I]
  exact hasPointwiseLeftKanExtensionAt_of_bijective 𝒩.trW.Q F I
    (rightOrthogonal.map_bijective_of_isTriangulated hI 𝒩.trW.Q)

/-- If every object has a morphism in `𝒩.trW` to a right orthogonal object, then every functor has a
right derived functor. -/
lemma hasRightDerivedFunctor_of_rightOrthogonal_resolutions :
    F.HasRightDerivedFunctor 𝒩.trW :=
  have := 𝒩.hasPointwiseRightDerivedFunctor_of_rightOrthogonal_resolutions F hres
  F.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor 𝒩.trW

end Right

end ObjectProperty

end CategoryTheory

end
