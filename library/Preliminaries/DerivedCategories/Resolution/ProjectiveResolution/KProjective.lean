/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/KProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms out of K-projective complexes

Let `P` be a K-projective complex in an abelian category `A`, for example a bounded above complex of
projective objects. A morphism from `P` lifts along quasi-isomorphisms, uniquely up to homotopy, and
every morphism from `P` in the derived category comes from a morphism of complexes.

## Main results

* `CochainComplex.IsKProjective.exists_lift_of_quasiIso`: a morphism from `P` lifts along a
  quasi-isomorphism up to homotopy, and exactly if the terms of `P` are projective and the
  quasi-isomorphism is an epimorphism in each degree.
* `CochainComplex.IsKProjective.Q_map_surjective`: every morphism from `P` in `D(A)` is the image of
  a morphism of complexes.
* `CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE`: if `P` is zero in degrees
  `< n` and the cohomology of `K` vanishes in degrees `≥ n`, then every morphism from `P` to `K`, in
  `K(A)` or in `D(A)`, is zero.

## References

* [Stacks Project, Tag 0648](https://stacks.math.columbia.edu/tag/0648)
* [Stacks Project, Tag 0649](https://stacks.math.columbia.edu/tag/0649)
* [Stacks Project, Tag 064A](https://stacks.math.columbia.edu/tag/064A)
* [Stacks Project, Tag 064B](https://stacks.math.columbia.edu/tag/064B)
* [Stacks Project, Tag 064D](https://stacks.math.columbia.edu/tag/064D)

## Tags

K-projective complex, projective resolution, quasi-isomorphism, homotopy, derived category
-/

@[expose] public section

universe w v u

open CategoryTheory

section Homotopy

/-- If `h` is a homotopy from `β ≫ α` to `γ` whose components factor through `α` as
`hom i j ≫ α.f j`, then `(β - nullHomotopicMap hom) ≫ α = γ`. -/
private lemma sub_nullHomotopicMap_comp_eq {ι : Type*} {V : Type u} [Category.{v} V]
    [Preadditive V] {c : ComplexShape ι} {P K L : HomologicalComplex V c} {α : L ⟶ K} {β : P ⟶ L}
    {γ : P ⟶ K} (h : Homotopy (β ≫ α) γ) (hom : ∀ i j, P.X i ⟶ L.X j)
    (hα : ∀ i j, hom i j ≫ α.f j = h.hom i j) :
    (β - Homotopy.nullHomotopicMap hom) ≫ α = γ := by
  rw [Preadditive.sub_comp, Homotopy.nullHomotopicMap_comp, funext₂ hα,
    ← Homotopy.sub_eq_nullHomotopicMap h, sub_sub_cancel]

/-- Let `α : L ⟶ K` be an epimorphism in each degree and `P` a complex with projective terms. If
`β₀ ≫ α` is homotopic to `γ : P ⟶ K`, then `γ = β ≫ α` for some `β`. -/
private lemma exists_comp_eq_of_homotopy {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V]
    {c : ComplexShape ι} {P K L : HomologicalComplex V c} [∀ n, Projective (P.X n)] {α : L ⟶ K}
    [∀ n, Epi (α.f n)] {β₀ : P ⟶ L} {γ : P ⟶ K} (h : Homotopy (β₀ ≫ α) γ) :
    ∃ β : P ⟶ L, β ≫ α = γ :=
  ⟨β₀ - Homotopy.nullHomotopicMap fun i j ↦ Projective.factorThru (h.hom i j) (α.f j),
    sub_nullHomotopicMap_comp_eq h _ fun _ _ ↦ Projective.factorThru_comp _ _⟩

end Homotopy

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

section KProjective

/-- Postcomposition with a quasi-isomorphism of `K(A)` is bijective on morphisms from a K-projective
complex. -/
private lemma isColocal_quasiIso
    (P : CochainComplex A ℤ) [P.IsKProjective] :
    (HomotopyCategory.quasiIso A (.up ℤ)).isColocal
      ((HomotopyCategory.quotient A (.up ℤ)).obj P) := by
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.isColocal_trW]
  exact IsKProjective.leftOrthogonal P

/-- If `P` is K-projective and `α : L ⟶ K` is a quasi-isomorphism, then composition with `α` is a
bijection `Hom_{K(A)}(P, L) → Hom_{K(A)}(P, K)`. See [Stacks, Tag 0648] and [Stacks, Tag 064A]. -/
@[stacks 064A "for K-projective complexes", stacks 0648]
lemma bijective_postcomp_quotient_map
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] :
    Function.Bijective (fun β : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
        (HomotopyCategory.quotient A (.up ℤ)).obj L ↦
      β ≫ (HomotopyCategory.quotient A (.up ℤ)).map α) :=
  isColocal_quasiIso P _ <| (HomotopyCategory.quotient_map_mem_quasiIso_iff α).2 <|
    (HomologicalComplex.mem_quasiIso_iff α).2 inferInstance

/-- A morphism from a K-projective complex to `K` factors, up to homotopy, through any
quasi-isomorphism `L ⟶ K`. -/
private lemma exists_nonempty_homotopy_comp
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] (γ : P ⟶ K) :
    ∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ) := by
  obtain ⟨β, hβ⟩ := (bijective_postcomp_quotient_map α).surjective
    ((HomotopyCategory.quotient A (.up ℤ)).map γ)
  obtain ⟨β, rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ <|
    by rw [CategoryTheory.Functor.map_comp]; exact hβ⟩⟩

/-- Let `α : L ⟶ K` be a quasi-isomorphism of cochain complexes in an abelian category and
`γ : P ⟶ K` a morphism, where `P` is K-projective. 1. There is a morphism `β : P ⟶ L` with `β ≫ α`
homotopic to `γ`. 2. If the terms of `P` are projective and `α` is an epimorphism in each degree,
then there is a morphism `β : P ⟶ L` with `β ≫ α = γ`. -/
@[stacks 0649]
theorem IsKProjective.exists_lift_of_quasiIso {P K L : CochainComplex A ℤ} [P.IsKProjective]
    (α : L ⟶ K) [QuasiIso α] (γ : P ⟶ K) :
    (∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ)) ∧
      ((∀ n : ℤ, Projective (P.X n)) → (∀ n : ℤ, Epi (α.f n)) → ∃ β : P ⟶ L, β ≫ α = γ) :=
  ⟨exists_nonempty_homotopy_comp α γ, fun _ _ ↦
    have ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
    exists_comp_eq_of_homotopy h⟩

end KProjective

section Vanishing

/-- A morphism from a complex in degrees `≥ n` to a complex in degrees `≤ m` is zero if `m < n`. -/
private lemma hom_eq_zero_of_isStrictlyGE_of_isStrictlyLE (P L : CochainComplex A ℤ) (n m : ℤ)
    (hmn : m < n) [P.IsStrictlyGE n] [L.IsStrictlyLE m] (f : P ⟶ L) : f = 0 := by
  ext i
  rcases lt_or_ge i n with hi | hi
  · exact (P.isZero_of_isStrictlyGE n i hi).eq_of_src _ _
  · exact (L.isZero_of_isStrictlyLE m i (by lia)).eq_of_tgt _ _

/-- If `P` is K-projective, then every morphism `Q P ⟶ Q L` in the derived category is the image of
a morphism of complexes. See [Stacks, Tag 064B]. -/
theorem IsKProjective.Q_map_surjective [HasDerivedCategory.{w} A]
    (P L : CochainComplex A ℤ) [P.IsKProjective] :
    Function.Surjective (DerivedCategory.Q.map : (P ⟶ L) → _) := by
  intro g
  obtain ⟨β, hβ⟩ := (IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)).surjective
    ((DerivedCategory.quotientCompQhIso A).hom.app P ≫ g ≫
      (DerivedCategory.quotientCompQhIso A).inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective β
  refine ⟨φ, ?_⟩
  have h := DerivedCategory.quotientCompQhIso_hom_naturality (C := A) φ
  rw [hβ] at h
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  exact ((cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app P)).1 h).symm

/-- A morphism in the derived category from a K-projective complex in degrees `≥ n` to a complex in
degrees `≤ m` is zero if `m < n`. -/
private lemma hom_Q_eq_zero_of_isStrictlyLE [HasDerivedCategory.{w} A]
    (P L : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n)
    [P.IsStrictlyGE n] [L.IsStrictlyLE m]
    (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) : g = 0 := by
  obtain ⟨φ, rfl⟩ := IsKProjective.Q_map_surjective P L g
  rw [hom_eq_zero_of_isStrictlyGE_of_isStrictlyLE P L n m hmn φ,
    CategoryTheory.Functor.map_zero]

/-- A morphism in the derived category from a K-projective complex in degrees `≥ n` to a complex
without cohomology in degrees `> m` is zero if `m < n`. -/
private lemma hom_Q_eq_zero [HasDerivedCategory.{w} A]
    (P K : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n) [P.IsStrictlyGE n]
    [K.IsLE m] (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj K) : g = 0 := by
  have h : g ≫ inv (DerivedCategory.Q.map (K.ιTruncLE m)) = 0 :=
    hom_Q_eq_zero_of_isStrictlyLE P (K.truncLE m) n m hmn _
  rw [← cancel_mono (inv (DerivedCategory.Q.map (K.ιTruncLE m))), h, Limits.zero_comp]

/-- A morphism in the homotopy category from a K-projective complex in degrees `≥ n` to a complex
without cohomology in degrees `> m` is zero if `m < n`. -/
private lemma quotient_hom_eq_zero [HasDerivedCategory.{w} A]
    (P K : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n)
    [P.IsStrictlyGE n] [K.IsLE m]
    (f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) : f = 0 := by
  refine (IsKProjective.Qh_map_bijective P _).injective ?_
  have h := hom_Q_eq_zero P K n m hmn ((DerivedCategory.quotientCompQhIso A).inv.app P ≫
    DerivedCategory.Qh.map f ≫ (DerivedCategory.quotientCompQhIso A).hom.app K)
  rw [CategoryTheory.Functor.map_zero,
    ← cancel_epi ((DerivedCategory.quotientCompQhIso A).inv.app P),
    ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app K)]
  simp [h]

/-- Let `P` be a K-projective complex with `Pⁱ = 0` for `i < n`, and let `K` be a complex with
`Hⁱ(K) = 0` for `i > m`, where `m < n`. Then `Hom_{K(A)}(P, K) = 0` and `Hom_{D(A)}(P, K) = 0`. -/
@[stacks 064D]
theorem IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE [HasDerivedCategory.{w} A]
    (P K : CochainComplex A ℤ) [P.IsKProjective] (n : ℤ) [P.IsStrictlyGE n] (m : ℤ)
    (hmn : m < n) [K.IsLE m] :
    (∀ f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, f = 0) ∧
      (∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj K, f = 0) :=
  ⟨fun f ↦ quotient_hom_eq_zero P K n m hmn f, fun f ↦ hom_Q_eq_zero P K n m hmn f⟩

end Vanishing

end CochainComplex

end
