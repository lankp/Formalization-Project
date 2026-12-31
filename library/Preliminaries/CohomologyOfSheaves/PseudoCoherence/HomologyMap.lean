/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.Categories.Functor.NatIsoMonoEpi

/-!
# Morphisms of complexes which are isomorphisms or epimorphisms on cohomology in one degree

Let `C` be an abelian category. The morphisms of complexes which are an isomorphism, or an
epimorphism, on cohomology in a given degree are preserved by exact functors, by composition, and
by passing to a lift up to homotopy or to the numerator of a left fraction.

## Main results

* `CategoryTheory.isIso_homologyMap_mapHomologicalComplex` and
  `CategoryTheory.epi_homologyMap_mapHomologicalComplex`: the case of an exact functor.
* `CategoryTheory.isIso_homologyMap_of_homotopy` and
  `CategoryTheory.epi_homologyMap_of_homotopy`: the case of a lift up to homotopy.
* `CategoryTheory.isIso_homologyMap_of_left_fac` and
  `CategoryTheory.epi_homologyMap_of_left_fac`: the case of the numerator of a left fraction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

section Functor

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable {P Q : CochainComplex C ℤ} (f : P ⟶ Q) (i : ℤ)

/-- An exact functor preserves the morphisms of complexes which are an isomorphism on cohomology in
degree `i`. -/
theorem isIso_homologyMap_mapHomologicalComplex
    (hf : IsIso (HomologicalComplex.homologyMap f i)) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) i) :=
  (NatIso.isIso_map_iff (F.mapHomologicalComplexHomologyIso _ i) f).mpr
    (inferInstanceAs (IsIso (F.map (HomologicalComplex.homologyMap f i))))

/-- An exact functor preserves the morphisms of complexes which are an epimorphism on cohomology in
degree `i`. -/
theorem epi_homologyMap_mapHomologicalComplex
    (hf : Epi (HomologicalComplex.homologyMap f i)) :
    Epi (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) i) :=
  (NatIso.epi_map_iff (F.mapHomologicalComplexHomologyIso _ i) f).mpr
    (inferInstanceAs (Epi (F.map (HomologicalComplex.homologyMap f i))))

end Functor

section Comp

variable {P Q R : CochainComplex C ℤ}

/-- An isomorphism of complexes is an isomorphism on cohomology. -/
theorem isIso_homologyMap_of_iso (e : P ≅ Q) (j : ℤ) :
    IsIso (HomologicalComplex.homologyMap e.hom j) :=
  inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) j).map e.hom))

/-- An isomorphism of complexes is an epimorphism on cohomology. -/
theorem epi_homologyMap_of_iso (e : P ≅ Q) (j : ℤ) :
    Epi (HomologicalComplex.homologyMap e.hom j) :=
  have := isIso_homologyMap_of_iso e j
  IsIso.epi_of_iso _

/-- The composite of two morphisms of complexes which are isomorphisms on cohomology in degree `j`
is one. -/
theorem isIso_homologyMap_comp (a : P ⟶ Q) (b : Q ⟶ R) (j : ℤ)
    (ha : IsIso (HomologicalComplex.homologyMap a j))
    (hb : IsIso (HomologicalComplex.homologyMap b j)) :
    IsIso (HomologicalComplex.homologyMap (a ≫ b) j) := by
  rw [HomologicalComplex.homologyMap_comp]
  infer_instance

/-- The composite of two morphisms of complexes which are epimorphisms on cohomology in degree `j`
is one. -/
theorem epi_homologyMap_comp (a : P ⟶ Q) (b : Q ⟶ R) (j : ℤ)
    (ha : Epi (HomologicalComplex.homologyMap a j))
    (hb : Epi (HomologicalComplex.homologyMap b j)) :
    Epi (HomologicalComplex.homologyMap (a ≫ b) j) := by
  rw [HomologicalComplex.homologyMap_comp]
  exact epi_comp _ _

/-- An exact functor takes a morphism of complexes which is an isomorphism on cohomology above `m`
and an epimorphism in degree `m` to such a morphism, up to an isomorphism of the target. -/
theorem isIso_and_epi_homologyMap_map_comp {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {S : CochainComplex D ℤ}
    (α : P ⟶ Q) (e : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ≅ S) (m : ℤ)
    (hα : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α m)) :
    (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫ e.hom) j)) ∧
    Epi (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫ e.hom) m) :=
  ⟨fun j hj ↦ isIso_homologyMap_comp _ _ j
    (isIso_homologyMap_mapHomologicalComplex F α j (hα j hj)) (isIso_homologyMap_of_iso e j),
  epi_homologyMap_comp _ _ m (epi_homologyMap_mapHomologicalComplex F α m hα₀)
    (epi_homologyMap_of_iso e m)⟩

end Comp

section Homotopy

variable {P A B : CochainComplex C ℤ} {β : P ⟶ B} {φ : B ⟶ A} {ψ : P ⟶ A}

/-- If `β ≫ φ` is homotopic to `ψ` and `Hʲ(φ)` is an isomorphism, then `Hʲ(β) = Hʲ(ψ) ≫ Hʲ(φ)⁻¹`. -/
private theorem homologyMap_eq_comp_inv_of_homotopy
    (H : Homotopy (β ≫ φ) ψ) (j : ℤ) (hφ : IsIso (HomologicalComplex.homologyMap φ j)) :
    HomologicalComplex.homologyMap β j =
      HomologicalComplex.homologyMap ψ j ≫ inv (HomologicalComplex.homologyMap φ j) :=
  (IsIso.eq_comp_inv _).2 (by simpa [HomologicalComplex.homologyMap_comp] using H.homologyMap_eq j)

/-- If `β ≫ φ` is homotopic to `ψ` and `Hʲ(φ)` and `Hʲ(ψ)` are isomorphisms, then so is `Hʲ(β)`. -/
theorem isIso_homologyMap_of_homotopy (H : Homotopy (β ≫ φ) ψ) (j : ℤ)
    (hφ : IsIso (HomologicalComplex.homologyMap φ j))
    (hψ : IsIso (HomologicalComplex.homologyMap ψ j)) :
    IsIso (HomologicalComplex.homologyMap β j) := by
  rw [homologyMap_eq_comp_inv_of_homotopy H j hφ]
  infer_instance

/-- If `β ≫ φ` is homotopic to `ψ`, `Hʲ(φ)` is an isomorphism and `Hʲ(ψ)` is an epimorphism, then
`Hʲ(β)` is an epimorphism. -/
theorem epi_homologyMap_of_homotopy (H : Homotopy (β ≫ φ) ψ) (j : ℤ)
    (hφ : IsIso (HomologicalComplex.homologyMap φ j))
    (hψ : Epi (HomologicalComplex.homologyMap ψ j)) :
    Epi (HomologicalComplex.homologyMap β j) := by
  rw [homologyMap_eq_comp_inv_of_homotopy H j hφ]
  infer_instance

end Homotopy

section Derived

variable [HasDerivedCategory.{w} C] {E F G : CochainComplex C ℤ}

/-- A morphism of complexes which becomes an isomorphism in the derived category is an isomorphism
on cohomology. -/
theorem isIso_homologyMap_of_isIso_Q_map (f : E ⟶ F) (hf : IsIso (DerivedCategory.Q.map f))
    (j : ℤ) : IsIso (HomologicalComplex.homologyMap f j) :=
  (quasiIsoAt_iff_isIso_homologyMap f j).1
    (((DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) f).mp hf).quasiIsoAt j)

variable (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (γ : E ⟶ G) (f : F ⟶ G)
  (hf : IsIso (DerivedCategory.Q.map f))
  (hfac : α = DerivedCategory.Q.map γ ≫ inv (DerivedCategory.Q.map f)) (j : ℤ)

include hfac in
/-- If `α = Q(γ) ≫ Q(f)⁻¹` in the derived category, then `Hʲ(Q(γ)) = Hʲ(α) ≫ Hʲ(Q(f))`. -/
private theorem homologyFunctor_map_Q_map_eq_of_left_fac :
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C j).map γ =
      (DerivedCategory.homologyFunctor C j).map α ≫
        (DerivedCategory.homologyFunctor C j).map (DerivedCategory.Q.map f) := by
  rw [Functor.comp_map, ← (IsIso.eq_comp_inv _).1 hfac, Functor.map_comp]

include hfac in
/-- If `α = Q(γ) ≫ Q(f)⁻¹` in the derived category and `Hʲ(α)` is an isomorphism, then so is
`Hʲ(γ)`. -/
theorem isIso_homologyMap_of_left_fac
    (hα : IsIso ((DerivedCategory.homologyFunctor C j).map α)) :
    IsIso (HomologicalComplex.homologyMap γ j) := by
  refine (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C j) γ).mp ?_
  rw [homologyFunctor_map_Q_map_eq_of_left_fac α γ f hf hfac j]
  infer_instance

include hfac in
/-- If `α = Q(γ) ≫ Q(f)⁻¹` in the derived category and `Hʲ(α)` is an epimorphism, then so is
`Hʲ(γ)`. -/
theorem epi_homologyMap_of_left_fac
    (hα : Epi ((DerivedCategory.homologyFunctor C j).map α)) :
    Epi (HomologicalComplex.homologyMap γ j) := by
  refine (NatIso.epi_map_iff (DerivedCategory.homologyFunctorFactors C j) γ).mp ?_
  rw [homologyFunctor_map_Q_map_eq_of_left_fac α γ f hf hfac j]
  infer_instance

end Derived

end CategoryTheory

namespace DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w} A]
  {K L : CochainComplex A ℤ} (α : K ⟶ L) (i : ℤ)

/-- A morphism `α` of complexes is an isomorphism on cohomology in degree `i` exactly when its image
in the derived category is. -/
theorem isIso_homologyFunctor_map_Q_map_iff :
    IsIso ((homologyFunctor A i).map (Q.map α)) ↔ IsIso (HomologicalComplex.homologyMap α i) :=
  NatIso.isIso_map_iff (homologyFunctorFactors A i) α

/-- A morphism `α` of complexes is an epimorphism on cohomology in degree `i` exactly when its image
in the derived category is. -/
theorem epi_homologyFunctor_map_Q_map_iff :
    Epi ((homologyFunctor A i).map (Q.map α)) ↔ Epi (HomologicalComplex.homologyMap α i) :=
  NatIso.epi_map_iff (homologyFunctorFactors A i) α

end DerivedCategory

end
