/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectLocalRep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms from a strictly perfect complex in the derived category

Let `E` be a strictly perfect complex on a ringed space `X`. Locally on `X`, a morphism from `E` in
the derived category is given by a morphism of complexes, and a morphism of complexes from `E` which
is zero in the derived category is null homotopic.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_local_complex_map_of_instances`: the local representation by
  a morphism of complexes.
* `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_derived_eq_zero`: the local null
  homotopy.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace CochainComplex

universe v₁ v₂ u₁ u₂

/-- Let `Φ` be an additive functor and let `t : Z ⟶ E` and `α : E ⟶ F` be morphisms of complexes
with `t ≫ α` null homotopic. If `Φ(t)` has a left inverse up to homotopy, then `Φ(α)` is null
homotopic. -/
theorem nonempty_homotopy_zero_of_lift_homotopy_id {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] (Φ : C ⥤ D) [Φ.Additive]
    {E F Z : CochainComplex C ℤ} (α : E ⟶ F) (t : Z ⟶ E)
    (β : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
      (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)
    (hβ : Nonempty (Homotopy (β ≫ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map t)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (𝟙 E))))
    (hnull : Nonempty (Homotopy (t ≫ α) 0)) :
    Nonempty (Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map α) 0) := by
  obtain ⟨hβ⟩ := hβ
  obtain ⟨hnull⟩ := hnull
  exact ⟨(Homotopy.ofEq (by rw [← Functor.map_comp, Category.id_comp])).trans
    ((hβ.symm.compRight ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map α)).trans
      ((Homotopy.ofEq (by rw [Category.assoc, ← Functor.map_comp])).trans
        (((Φ.mapHomotopy hnull).compLeft β).trans (Homotopy.ofEq (by simp)))))⟩

end CochainComplex

namespace CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- Let `R` be an exact functor, let `α = Q(γ) ≫ Q(f)⁻¹` be a morphism of the derived category and
let `β` be a lift of `R(γ)` through `R(f)` up to homotopy. Then `β` represents the image of `α`
under `R`. -/
theorem Functor.mapDerivedCategory_map_eq_of_lift {B : Type u₂} [Category.{v₂} B] [Abelian B]
    [HasDerivedCategory.{w₂} B] (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] {E F G : CochainComplex A ℤ}
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (γ : E ⟶ G) (f : F ⟶ G)
    (hf : IsIso (DerivedCategory.Q.map f))
    (hαfac : α = DerivedCategory.Q.map γ ≫ CategoryTheory.inv (DerivedCategory.Q.map f))
    (β : (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
    (h : Nonempty (Homotopy (β ≫ (R.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map γ))) :
    R.mapDerivedCategory.map α ≫ R.mapDerivedCategoryFactors.hom.app F =
      R.mapDerivedCategoryFactors.hom.app E ≫ DerivedCategory.Q.map β := by
  have hfq : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) f).mp hf
  have hiso : IsIso (DerivedCategory.Q.map
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := B) _).2 inferInstance
  have hα : α ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map γ := by
    rw [hαfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f)),
    Category.assoc, Category.assoc, ← R.mapDerivedCategoryFactors_hom_naturality,
    ← Functor.map_comp_assoc, hα, R.mapDerivedCategoryFactors_hom_naturality,
    ← DerivedCategory.Q.map_comp, DerivedCategory.Q_map_eq_of_homotopy (C := B) h.some]

/-- A morphism of complexes which is zero in the derived category becomes null homotopic after
composition with a quasi-isomorphism. -/
theorem exists_quasiIso_comp_homotopy_zero {E F : CochainComplex A ℤ} (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α = 0) :
    ∃ (Z : CochainComplex A ℤ) (t : Z ⟶ E), QuasiIso t ∧ Nonempty (Homotopy (t ≫ α) 0) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hQh : DerivedCategory.Qh.map (q.map α) = 0 := by
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app F)).1
    simpa only [Functor.comp_map, hα, comp_zero, zero_comp] using
      (DerivedCategory.quotientCompQhIso A).hom.naturality α
  obtain ⟨Z, s, hs, hcomp⟩ := (MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (q.map α) 0).1
      (by simpa only [Functor.map_zero] using hQh)
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨t, rfl⟩ := q.map_surjective s
  rw [comp_zero, ← Functor.map_comp] at hcomp
  exact ⟨Z, t, (HomotopyCategory.quotient_map_mem_quasiIso_iff t).1 hs,
    (HomotopyCategory.quotient_map_eq_zero_iff _).1 hcomp⟩

end CategoryTheory

namespace AlgebraicGeometry.RingedSpace

universe u d d'

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  {E F : CochainComplex (OXMod.{u, u} X) ℤ}

/-- Let `α : E ⟶ F` be a morphism of complexes of `O_X`-modules with `E` strictly perfect which is
zero in the derived category. Then every point of `X` has an open neighbourhood on which `α` is null
homotopic. -/
@[stacks 08C9 "local_null_homotopy", sga "6 I 4.1" "special case"]
theorem exists_local_homotopy_zero_of_derived_eq_zero (α : E ⟶ F) (hE : IsStrictlyPerfect E)
    (hα : DerivedCategory.Q.map α = 0) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      Nonempty (Homotopy
        (((SheafOfModules.overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) 0) := by
  obtain ⟨a, ha⟩ := hE.exists_forall_lt_isZero
  obtain ⟨Z, t, ht, hnull⟩ := exists_quasiIso_comp_homotopy_zero α hα
  have ht' := isIso_homologyMap_of_isIso_Q_map t
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (C := OXMod.{u, u} X) t).mpr ht)
  obtain ⟨U, hxU, β, h⟩ := exists_local_lift_homotopy (𝟙 E) t a hE ha (fun j _ ↦ ht' j)
    (have := ht' a; inferInstance) x
  exact ⟨U, hxU, CochainComplex.nonempty_homotopy_zero_of_lift_homotopy_id _ α t β h hnull⟩

/-- Let `α` be a morphism of the derived category from a strictly perfect complex `E`, written as a
left fraction `Q(γ) ≫ Q(f)⁻¹`. Then every point of `X` has an open neighbourhood on which `γ` lifts
through `f` up to homotopy. -/
theorem exists_local_lift_of_left_fac (hE : IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (x : X.carrier) :
    ∃ (G : CochainComplex (OXMod.{u, u} X) ℤ) (γ : E ⟶ G) (f : F ⟶ G)
      (_ : IsIso (DerivedCategory.Q.map f)),
      α = DerivedCategory.Q.map γ ≫ CategoryTheory.inv (DerivedCategory.Q.map f) ∧
        ∃ U : Opens X.carrier, x ∈ U ∧
          ∃ β : restrictComplex E U ⟶ restrictComplex F U,
            Nonempty (Homotopy
              (β ≫ ((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
              (((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).map γ)) := by
  obtain ⟨G, γ, f, hf, hαfac⟩ := DerivedCategory.left_fac α
  obtain ⟨a, ha⟩ := hE.exists_forall_lt_isZero
  have hf' := isIso_homologyMap_of_isIso_Q_map f hf
  exact ⟨G, γ, f, hf, hαfac, exists_local_lift_homotopy_restrictModules γ f a hE ha
    (fun j _ ↦ hf' j) (have := hf' a; inferInstance) x⟩

/-- Let `α : E ⟶ F` be a morphism of the derived category of `X` with `E` strictly perfect. Then
every point of `X` has an open neighbourhood on which `α` is given by a morphism of complexes. -/
@[stacks 08C9 "local_representation"]
theorem exists_local_complex_map_of_instances
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (hE : IsStrictlyPerfect E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ β : ((restrictModules.{u, u, u} X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
          ((restrictModules.{u, u, u} X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj F,
        (restrictModules.{u, u, u} X U).mapDerivedCategory.map α ≫
            (restrictModules.{u, u, u} X U).mapDerivedCategoryFactors.hom.app F =
          (restrictModules.{u, u, u} X U).mapDerivedCategoryFactors.hom.app E ≫
            DerivedCategory.Q.map β := by
  obtain ⟨G, γ, f, hf, hαfac, U, hx, β, h⟩ := exists_local_lift_of_left_fac hE α x
  exact ⟨U, hx, β, Functor.mapDerivedCategory_map_eq_of_lift _ α γ f hf hαfac β h⟩

end AlgebraicGeometry.RingedSpace

end
