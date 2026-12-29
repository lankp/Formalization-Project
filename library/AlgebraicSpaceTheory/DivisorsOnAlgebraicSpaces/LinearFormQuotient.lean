/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ProjectiveCompletionModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SymmetricSpecPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ProjectiveBundle.InvertibleQuotientBaseChange
public import Preliminaries.HomologicalAlgebra.AdditiveCategories.BiproductImage

/-!
# Invertible quotients attached to linear forms

Let `𝒢` be a module on an algebraic space `X` and `x : Y ⟶ X` a morphism.  A linear form `ℓ` on
`x^*𝒢` gives an invertible quotient `(ℓ, 1) : x^*(𝒢 ⊕ 𝒪_X) ⟶ 𝒪_Y`.  These are the invertible
quotients of `x^*(𝒢 ⊕ 𝒪_X)` on which the summand `𝒪_X` is nowhere zero, and `ℓ` is determined by the
class of the quotient.

## Main definitions

* `AlgebraicGeometry.Space.addUnitQuotient`: the invertible quotient `(ℓ, 1)`.

## Main results

* `AlgebraicGeometry.Space.exists_addUnitQuotient_isEquivalent_iff`: the quotients of this form.
* `AlgebraicGeometry.Space.eq_of_addUnitQuotient_isEquivalent`: the linear form is determined.
* `AlgebraicGeometry.Space.addUnitQuotient_baseChange`: compatibility with inverse images.

## Implementation notes

AxiomMath's `AlgebraicGeometry.Space.addUnit` is the module `𝒢 ⊕ 𝒪_X`.  The computations are made
with the biproduct written out, where the terms agree syntactically.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y Z : AlgebraicSpaces B S hS}
  {G : Modules.{u, u} B S hS X.1 X.2}

/-- The morphism `(ℓ, 1) : x^*(𝒢 ⊕ 𝒪_X) ⟶ 𝒪_Y` attached to a linear form `ℓ` on `x^*𝒢`. -/
def linearFormQuotientMap (x : Y ⟶ X) (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    (modulePullback B S hS x).obj (G ⊞ structureModule X) ⟶ structureModule Y :=
  (modulePullback B S hS x).biprodDesc l (pullbackStructureModuleIso x).hom

/-- The restriction of `(ℓ, 1)` to `x^*𝒪_X` is the identification with `𝒪_Y`. -/
theorem map_inr_comp_linearFormQuotientMap (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    (modulePullback B S hS x).map biprod.inr ≫ linearFormQuotientMap x l =
      (pullbackStructureModuleIso x).hom :=
  have := additive_modulePullback B S hS x
  Functor.map_inr_comp_biprodDesc _ _ _

/-- The restriction of `(ℓ, 1)` to `x^*𝒢` is `ℓ`. -/
theorem map_inl_comp_linearFormQuotientMap (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    (modulePullback B S hS x).map biprod.inl ≫ linearFormQuotientMap x l = l :=
  have := additive_modulePullback B S hS x
  Functor.map_inl_comp_biprodDesc _ _ _

/-- If `(ℓ, 1)` and `(ℓ', 1)` differ by an automorphism of `𝒪_Y`, then `ℓ = ℓ'`. -/
theorem linearFormQuotientMap_injective (x : Y ⟶ X)
    {l l' : (modulePullback B S hS x).obj G ⟶ structureModule Y}
    (a : structureModule Y ≅ structureModule Y)
    (h : linearFormQuotientMap x l ≫ a.hom = linearFormQuotientMap x l') : l = l' := by
  have h2 : (pullbackStructureModuleIso x).hom ≫ a.hom = (pullbackStructureModuleIso x).hom := by
    rw [← map_inr_comp_linearFormQuotientMap x l, Category.assoc, h,
      map_inr_comp_linearFormQuotientMap, map_inr_comp_linearFormQuotientMap]
  have ha : a.hom = 𝟙 _ := by
    rw [← Iso.inv_hom_id_assoc (pullbackStructureModuleIso x) a.hom, h2, Iso.inv_hom_id]
  rw [← map_inl_comp_linearFormQuotientMap x l, ← map_inl_comp_linearFormQuotientMap x l', ← h,
    ha, Category.comp_id]

/-- The inverse image of `(ℓ, 1)` is `(f^*ℓ, 1)`. -/
theorem comp_map_linearFormQuotientMap (f : Z ⟶ Y) (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    modulePullbackCompInv B S hS f x (G ⊞ structureModule X) ≫
        (modulePullback B S hS f).map (linearFormQuotientMap x l) ≫
          (pullbackStructureModuleIso f).hom =
      linearFormQuotientMap (f ≫ x) (linearFormPullback f x l) := by
  have := additive_modulePullback B S hS (f ≫ x)
  have h₁ := map_comp_modulePullbackCompInv_comp f x (biprod.inl : G ⟶ G ⊞ structureModule X)
    (linearFormQuotientMap x l) (pullbackStructureModuleIso f).hom
  have h₂ := map_comp_modulePullbackCompInv_comp f x
    (biprod.inr : structureModule X ⟶ G ⊞ structureModule X)
    (linearFormQuotientMap x l) (pullbackStructureModuleIso f).hom
  rw [map_inl_comp_linearFormQuotientMap] at h₁
  rw [map_inr_comp_linearFormQuotientMap, modulePullbackCompInv_structureModule_comp] at h₂
  exact Functor.eq_biprodDesc_of (modulePullback B S hS (f ≫ x)) h₁ h₂

/-- The invertible quotient `(ℓ, 1)` of `x^*(𝒢 ⊕ 𝒪_X)`, with the biproduct written out. -/
@[simps]
def linearFormQuotient (x : Y ⟶ X) (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    InvertibleQuotient Y ((modulePullback B S hS x).obj (G ⊞ structureModule X)) where
  L := structureModule Y
  invertible := DCAG.SheafOfModules.isInvertible_unit _ _
  q := linearFormQuotientMap x l
  epi := by
    have h : Epi (pullbackStructureModuleIso x).hom := IsIso.epi_of_iso _
    rw [← map_inr_comp_linearFormQuotientMap x l] at h
    exact epi_of_epi ((modulePullback B S hS x).map biprod.inr) _

/-- A linear form is determined by the class of its quotient, with the biproduct written out. -/
theorem eq_of_linearFormQuotient_isEquivalent (x : Y ⟶ X)
    {l l' : (modulePullback B S hS x).obj G ⟶ structureModule Y}
    (h : (linearFormQuotient x l).IsEquivalent (linearFormQuotient x l')) : l = l' := by
  obtain ⟨a, ha⟩ := h
  exact linearFormQuotientMap_injective x a ha

/-- The quotients `(ℓ, 1)` are those on which `𝒪_X` is nowhere zero, with the biproduct written
out. -/
theorem exists_linearFormQuotient_isEquivalent_iff (x : Y ⟶ X)
    (Q : InvertibleQuotient Y ((modulePullback B S hS x).obj (G ⊞ structureModule X))) :
    (∃ l, (linearFormQuotient x l).IsEquivalent Q) ↔
      IsIso ((modulePullback B S hS x).map biprod.inr ≫ Q.q) := by
  constructor
  · rintro ⟨l, a, ha⟩
    let a' : structureModule Y ≅ Q.L := a
    have h : (modulePullback B S hS x).map biprod.inr ≫ Q.q =
        (pullbackStructureModuleIso x ≪≫ a').hom := by
      rw [← show linearFormQuotientMap x l ≫ a'.hom = Q.q from ha, ← Category.assoc,
        map_inr_comp_linearFormQuotientMap, Iso.trans_hom]
    rw [h]
    exact Iso.isIso_hom _
  · intro h
    have := additive_modulePullback B S hS x
    let s := (modulePullback B S hS x).map biprod.inr ≫ Q.q
    let a : structureModule Y ≅ Q.L := (pullbackStructureModuleIso x).symm ≪≫ asIso s
    refine ⟨(modulePullback B S hS x).map biprod.inl ≫ Q.q ≫ a.inv, a, ?_⟩
    refine (Functor.biprodDesc_comp _ _ _ a.hom).trans ?_
    refine Eq.trans ?_ (Functor.eq_biprodDesc _ Q.q).symm
    congr 1
    · rw [Category.assoc, Category.assoc, a.inv_hom_id, Category.comp_id]
    · exact Iso.hom_inv_id_assoc (pullbackStructureModuleIso x) s

/-- The inverse image of the quotient `(ℓ, 1)`, with the biproduct written out. -/
theorem linearFormQuotient_baseChange (f : Z ⟶ Y) (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    ((linearFormQuotient x l).baseChange f
      ((modulePullbackCompIso B S hS f x).app (G ⊞ structureModule X)).symm).IsEquivalent
        (linearFormQuotient (f ≫ x) (linearFormPullback f x l)) := by
  have h : ((linearFormQuotient x l).baseChange f
      ((modulePullbackCompIso B S hS f x).app (G ⊞ structureModule X)).symm).q =
        modulePullbackCompInv B S hS f x (G ⊞ structureModule X) ≫
          (modulePullback B S hS f).map (linearFormQuotientMap x l) := rfl
  refine ⟨pullbackStructureModuleIso f, ?_⟩
  refine (congrArg (· ≫ (pullbackStructureModuleIso f).hom) h).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact comp_map_linearFormQuotientMap f x l

/-- The invertible quotient `(ℓ, 1) : x^*(𝒢 ⊕ 𝒪_X) ⟶ 𝒪_Y` attached to a linear form `ℓ` on
`x^*𝒢`. -/
def addUnitQuotient (x : Y ⟶ X) (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    InvertibleQuotient Y ((modulePullback B S hS x).obj (addUnit X.2 G)) :=
  linearFormQuotient x l

/-- A linear form is determined by the class of its quotient. -/
theorem eq_of_addUnitQuotient_isEquivalent (x : Y ⟶ X)
    {l l' : (modulePullback B S hS x).obj G ⟶ structureModule Y}
    (h : (addUnitQuotient x l).IsEquivalent (addUnitQuotient x l')) : l = l' :=
  eq_of_linearFormQuotient_isEquivalent x h

/-- **The quotients `(ℓ, 1)`** are, up to isomorphism, the invertible quotients of `x^*(𝒢 ⊕ 𝒪_X)`
whose restriction to `x^*𝒪_X` is an isomorphism. -/
theorem exists_addUnitQuotient_isEquivalent_iff (x : Y ⟶ X)
    (Q : InvertibleQuotient Y ((modulePullback B S hS x).obj (addUnit X.2 G))) :
    (∃ l, (addUnitQuotient x l).IsEquivalent Q) ↔
      IsIso ((modulePullback B S hS x).map (addUnitInr X.2 G) ≫ Q.q) :=
  exists_linearFormQuotient_isEquivalent_iff x Q

/-- The inverse image of the quotient `(ℓ, 1)` is the quotient `(f^*ℓ, 1)`. -/
theorem addUnitQuotient_baseChange (f : Z ⟶ Y) (x : Y ⟶ X)
    (l : (modulePullback B S hS x).obj G ⟶ structureModule Y) :
    ((addUnitQuotient x l).baseChange f
      ((modulePullbackCompIso B S hS f x).app (addUnit X.2 G)).symm).IsEquivalent
        (addUnitQuotient (f ≫ x) (linearFormPullback f x l)) :=
  linearFormQuotient_baseChange f x l

end AlgebraicGeometry.Space
