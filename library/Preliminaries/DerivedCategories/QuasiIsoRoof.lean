/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/QuasiIsoRoof.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Complexes joined by quasi-isomorphisms

## Main definitions

* `CochainComplex.QuasiIsoRoof`: there are quasi-isomorphisms `K ⟶ G` and `L ⟶ G` to a common
  complex.

## Main results

* `CochainComplex.quasiIsoRoof_iff_nonempty_iso`: this holds if and only if `K` and `L` are
  isomorphic in the derived category.
* `CochainComplex.QuasiIsoRoof.of_quasiIso`, `CochainComplex.QuasiIsoRoof.symm`,
  `CochainComplex.QuasiIsoRoof.precomp`, `CochainComplex.QuasiIsoRoof.precomp_right`: the relation
  contains the quasi-isomorphisms, is symmetric, and `K` and `L` may be replaced by quasi-isomorphic
  complexes.
* `CochainComplex.QuasiIsoRoof.map`: exact functors preserve the relation.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂ w

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- There are quasi-isomorphisms `K ⟶ G` and `L ⟶ G` to a common complex: a left fraction of
quasi-isomorphisms. -/
def QuasiIsoRoof (K L : CochainComplex C ℤ) : Prop :=
  ∃ φ : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).LeftFraction K L, QuasiIso φ.f

/-- The relation `QuasiIsoRoof K L` holds if and only if there are quasi-isomorphisms `K ⟶ G` and
`L ⟶ G` to a common complex. -/
theorem quasiIsoRoof_iff {K L : CochainComplex C ℤ} :
    QuasiIsoRoof K L ↔
      ∃ (G : CochainComplex C ℤ) (f : K ⟶ G) (s : L ⟶ G), QuasiIso f ∧ QuasiIso s :=
  ⟨fun ⟨φ, hf⟩ ↦ ⟨φ.Y', φ.f, φ.s, hf, φ.hs⟩, fun ⟨_, f, s, hf, hs⟩ ↦ ⟨⟨f, s, hs⟩, hf⟩⟩

namespace QuasiIsoRoof

/-- A quasi-isomorphism `K ⟶ L` gives `QuasiIsoRoof K L`. -/
theorem of_quasiIso {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIsoRoof K L :=
  ⟨MorphismProperty.LeftFraction.ofHom _ f, hf⟩

/-- An isomorphism of complexes gives `QuasiIsoRoof K L`. -/
theorem of_iso {K L : CochainComplex C ℤ} (e : K ≅ L) : QuasiIsoRoof K L :=
  of_quasiIso e.hom (quasiIso_of_isIso e.hom)

/-- The relation `QuasiIsoRoof` is symmetric. -/
theorem symm {K L : CochainComplex C ℤ} (h : QuasiIsoRoof K L) : QuasiIsoRoof L K := by
  obtain ⟨φ, hf⟩ := h
  exact ⟨⟨φ.s, φ.f, hf⟩, φ.hs⟩

/-- In `QuasiIsoRoof K L` the complex `K` may be replaced by `K'`, for a quasi-isomorphism
`K' ⟶ K`. -/
theorem precomp {K K' L : CochainComplex C ℤ} (k : K' ⟶ K) (hk : QuasiIso k)
    (h : QuasiIsoRoof K L) : QuasiIsoRoof K' L := by
  obtain ⟨φ, hf⟩ := h
  exact ⟨⟨k ≫ φ.f, φ.s, φ.hs⟩, quasiIso_comp _ _ (hφ := hk) (hφ' := hf)⟩

/-- In `QuasiIsoRoof K L` the complex `L` may be replaced by `L'`, for a quasi-isomorphism
`L' ⟶ L`. -/
theorem precomp_right {K L L' : CochainComplex C ℤ} (l : L' ⟶ L) (hl : QuasiIso l)
    (h : QuasiIsoRoof K L) : QuasiIsoRoof K L' :=
  (h.symm.precomp l hl).symm

/-- In `QuasiIsoRoof K L` the complex `L` may be replaced by an isomorphic complex `L'`. -/
theorem precomp_right_iso {K L L' : CochainComplex C ℤ} (e : L' ≅ L) (h : QuasiIsoRoof K L) :
    QuasiIsoRoof K L' :=
  h.precomp_right e.hom (quasiIso_of_isIso e.hom)

/-- An exact functor preserves the relation `QuasiIsoRoof`. -/
theorem map {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] {K L : CochainComplex C ℤ} (h : QuasiIsoRoof K L) :
    QuasiIsoRoof ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  obtain ⟨φ, hf⟩ := h
  have : QuasiIso φ.s := φ.hs
  exact ⟨⟨(F.mapHomologicalComplex _).map φ.f, (F.mapHomologicalComplex _).map φ.s,
    HomologicalComplex.quasiIso_map_of_preservesHomology φ.s F⟩,
    HomologicalComplex.quasiIso_map_of_preservesHomology φ.f F⟩

end QuasiIsoRoof

/-- The relation `QuasiIsoRoof K L` holds if and only if `K` and `L` are isomorphic in the derived
category. -/
theorem quasiIsoRoof_iff_nonempty_iso [HasDerivedCategory.{w} C] (K L : CochainComplex C ℤ) :
    QuasiIsoRoof K L ↔ Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) := by
  constructor
  · rintro ⟨φ, hf⟩
    have : QuasiIso φ.s := φ.hs
    exact ⟨asIso (DerivedCategory.Q.map φ.f) ≪≫ (asIso (DerivedCategory.Q.map φ.s)).symm⟩
  · rintro ⟨e⟩
    obtain ⟨G, γ, s, hs, fac⟩ := DerivedCategory.left_fac e.hom
    have hγ : DerivedCategory.Q.map γ = e.hom ≫ DerivedCategory.Q.map s := by simp [fac]
    have : IsIso (DerivedCategory.Q.map γ) := by rw [hγ]; infer_instance
    exact quasiIsoRoof_iff.2 ⟨G, γ, s, (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := γ)).1 this,
      (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := s)).1 hs⟩

end CochainComplex
