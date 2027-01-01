/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CohomologyPresheafLocallyZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Preliminaries.CohomologyOnSites.DerivedSections.FreeYonedaSections
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Sites.EpiMono
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology classes of positive degree vanish locally

Let `F` be a sheaf of abelian groups on a site and `n > 0`. Every class in `H^n(U, F)` vanishes on
the members of a covering of `U`. Here `H^n(U, F)` is `Ext^n(ℤ[U], F)`, where `ℤ[U]` is the free
abelian sheaf on the presheaf that `U` represents.

## Main definitions

* `DCAG.Cohomology.Locality.freeYonedaSheaf`: the sheaf `ℤ[U]`.
* `DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda`: the complex of homomorphisms from an
  object in degree zero to a complex.

## Main results

* `DCAG.Cohomology.Locality.cohomologyPresheaf_locally_zero`: classes of positive degree vanish
  locally.

## References

* [Stacks Project, Tag 01FW](https://stacks.math.columbia.edu/tag/01FW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace DCAG.Cohomology.Locality

universe u v

/-- The complex of homomorphisms from an object `X` in degree zero to a complex `L` is `L` with the
functor `Hom(X, -)` applied in each degree. -/
noncomputable def homComplexSingleIsoCoyoneda
    {A : Type u} [Category.{v} A] [Abelian A] (X : A) (L : CochainComplex A ℤ) :
    ((CochainComplex.singleFunctor A 0).obj X).HomComplex L ≅
      ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j ↦ (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := X) (K := L) (p := 0) (q := j) (n := j) (by ring)).toAddCommGrpIso)
    (by
      rintro i j (rfl : i + 1 = j)
      ext (α : CochainComplex.HomComplex.Cochain _ _ _)
      obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective α i (by ring)
      exact (congrArg (· ≫ L.d i (i + 1))
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk f (zero_add i))).trans
        ((congrArg (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add (i + 1)))
          ((CochainComplex.HomComplex_d_hom_apply _ _ i (i + 1) _).trans
            (CochainComplex.HomComplex.Cochain.δ_fromSingleMk f (zero_add i) (i + 1) (i + 1)
              (zero_add _)))).trans
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk _ _)).symm)

section Ext

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- Every class in `Ext^(n + 1)(ℤ[U], G)` vanishes on the members of a covering of `U`. -/
theorem exists_cover_ext_eq_zero [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
    (G : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (U : C)
    (ξ : Ext.{v} ((FreeYoneda.freeYoneda J).obj U) G (n + 1)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      (Ext.mk₀ ((FreeYoneda.freeYoneda J).map g)).comp ξ (zero_add (n + 1)) = 0 := by
  induction n generalizing G with
  | zero =>
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS ξ (Ext.eq_zero_of_injective _) rfl
    obtain ⟨y, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' _ _).2 hS.epi_g
    refine ⟨_, Presheaf.imageSieve_mem J S.g.hom (FreeYoneda.sectionsEquiv U _ y),
      fun V g ⟨t, ht⟩ ↦ ?_⟩
    have hx : (FreeYoneda.freeYoneda J).map g ≫ y =
        (FreeYoneda.sectionsEquiv V _).symm t ≫ S.g := by
      apply (FreeYoneda.sectionsEquiv V _).injective
      rw [FreeYoneda.sectionsEquiv_naturality_left, FreeYoneda.sectionsEquiv_naturality,
        Equiv.apply_symm_apply, ht]
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀, hx,
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS ξ (Ext.eq_zero_of_injective _) rfl
    obtain ⟨T, hT, h⟩ := ih _ y
    refine ⟨T, hT, fun V g hg ↦ ?_⟩
    rw [← Ext.comp_assoc _ _ _ (zero_add _) rfl (by lia), h g hg, Ext.zero_comp]

end Ext

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}]

/-- Sheaves of abelian groups on a small site have enough injective objects. -/
@[sga "4 I 7.13" "special case",
  sga "4 V 0.1.1" "special case",
  sga "4 V 0.2.1" "special case",
  sga "4 V 2.5.2" "special case",
  sga "4½ Arcata 1.6.3" "special case"]
instance enoughInjectives_sheaf : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) :=
  (Sheaf.instIsGrothendieckAbelian J AddCommGrpCat.{u}).enoughInjectives

/-- The free abelian sheaf `ℤ[V]` on the presheaf that `V` represents. -/
@[sga "7 VII 1.4" "special case"]
noncomputable abbrev freeYonedaSheaf (V : C) : Sheaf J AddCommGrpCat.{u} :=
  (FreeYoneda.freeYoneda J).obj V

/-- The morphisms from the free presheaf of abelian groups on the presheaf that `V` represents to a
presheaf `K` are the sections of `K` over `V`. -/
noncomputable def repEquiv (V : C) (K : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (((Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.free).obj (yoneda.obj V) ⟶ K) ≃
      K.obj (op V) :=
  ((AddCommGrpCat.adj.whiskerRight _).homEquiv (yoneda.obj V) K).trans
    (yonedaEquiv (X := V) (F := K ⋙ forget AddCommGrpCat))

/-- For `n > 0`, every class in `H^n(U, G)` vanishes on the members of a covering of `U`. -/
@[stacks 01FW "for abelian sheaves", sga "4 V 3.1" "special case"]
theorem cohomologyPresheaf_locally_zero (G : Sheaf J AddCommGrpCat)
    (n : ℕ) (hn : 0 < n) (U : C) (ξ : (G.cohomologyPresheaf n).obj (op U)) :
    ∃ S : J.Cover U, ∀ g : S.Arrow, (G.cohomologyPresheaf n).map g.f.op ξ = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨S, hS, h⟩ := exists_cover_ext_eq_zero G n U ξ
  exact ⟨⟨S, hS⟩, fun g ↦ h g.f g.hf⟩

end DCAG.Cohomology.Locality

end
