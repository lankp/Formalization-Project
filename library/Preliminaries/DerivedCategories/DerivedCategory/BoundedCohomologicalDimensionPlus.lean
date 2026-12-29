/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimensionPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Bounded cohomological dimension over a weak Serre subcategory

Let `C` and `D` be abelian categories, `B` a weak Serre subcategory of `C`, and
`G : D⁺(C) ⥤ D(C')` an exact functor of triangulated categories. Say that `G` has
*cohomological dimension `d` over `B`* when `G` sends every object `M[-q]` of `D⁺(C)`, for
`M ∈ B` and `q ∈ ℤ`, to an object living in cohomological degrees `≤ q + d`.

This file proves the three consequences of that hypothesis which the convergence results for
derived inverse limits on a site use. They are the local half of Stacks 0D6T: in the
Olsson--Laszlo situation of Stacks 0D6R, `G` is the right derived functor of evaluation at a
member of a distinguished covering of a basis object, and `d` is the cohomological bound
attached to that basis object. The last result of the file is the bridge that turns the
vanishing hypothesis of that situation into the cohomological-dimension hypothesis above.

## Main results

* `DCAG.BoundedCohomologicalDimension.isLE_map_obj_of_cohomology_mem`: an object of `D⁺(C)`
  with cohomology in `B` concentrated in `[a, a + n]` is sent into degrees `≤ a + n + d`.

## Implementation notes

The window `[j - d - 2, j + 1]` of the isomorphism criterion is the one of the source: two
degrees are needed above `j` to control `Hʲ` and `Hʲ⁺¹` of the cone, and `d + 2` degrees below
`j` because the bound on the image of the cone shifts by `d`.

The weak Serre subcategory is used twice and in two different strengths. The Postnikov
induction only needs `B` to be closed under isomorphism, so that is all
`isLE_map_obj_of_cohomology_mem` assumes; the cone of a map between objects with cohomology in
`B` has cohomology in `B` only because `B` cuts out a triangulated subcategory of `D(C)`
(`DCAG.DerivedCategoryB.derivedCategoryB_isTriangulated`), which needs the full
`DCAG.WeakSerre.IsWeakSerre`.

`G` is stated as a functor into the unbounded `D(C')` rather than into `D⁺(C')`, because the
conclusion is about the cohomology of the image in a fixed degree and the right derived functor
of evaluation is most easily handled after composing with the inclusion.

## References

* [Stacks Project, Tag 0D6T](https://stacks.math.columbia.edu/tag/0D6T)
* [Stacks Project, Tag 0D6R](https://stacks.math.columbia.edu/tag/0D6R)
* [Stacks Project, Tag 07K7](https://stacks.math.columbia.edu/tag/07K7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.BoundedCohomologicalDimension

/-- **An object of `D⁺` concentrated in one degree is that degree's cohomology object.**
Read through the inclusion `D⁺(C) ⥤ D(C)`, this is
`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`.

Used in the Postnikov induction behind Stacks 0D6T. -/
lemma exists_iso_plus_singleFunctor_obj
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (q : ℤ) [K.IsGE q] [K.IsLE q] :
    ∃ M : C, Nonempty (K ≅ (DerivedCategory.Plus.singleFunctor C q).obj M) := by
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj K) q
  exact ⟨M, ⟨DerivedCategory.Plus.ι.preimageIso
    (e ≪≫ ((DerivedCategory.Plus.singleFunctorιIso C q).app M).symm)⟩⟩

/-- The map on cohomology induced by the canonical truncation map is invertible below the
truncation degree.

Used in the truncation arguments behind Stacks 0D6T. -/
theorem isIso_plus_homologyMap_truncLEι
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C i).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι a).app K)) :=
  DerivedCategory.Plus.isIso_homologyMap_truncLTι_app (a + 1) i (by omega) K

/-- A property closed under isomorphisms which holds for the cohomology of `K` in degree `i ≤ a`
holds for that of `τ^{≤ a} K`. -/
private theorem prop_homology_truncLE_obj
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {B : ObjectProperty C} (hB : B.IsClosedUnderIsomorphisms)
    (K : DerivedCategory.Plus C) (a i : ℤ) (hi : i ≤ a)
    (h : B ((DerivedCategory.Plus.homologyFunctor C i).obj K)) :
    B ((DerivedCategory.Plus.homologyFunctor C i).obj
      ((DerivedCategory.Plus.TStructure.t.truncLE a).obj K)) := by
  have := isIso_plus_homologyMap_truncLEι K a i hi
  exact hB.of_iso (asIso ((DerivedCategory.Plus.homologyFunctor C i).map
    ((DerivedCategory.Plus.TStructure.t.truncLEι a).app K))).symm h

/-- **A triangulated functor of bounded cohomological dimension on a class `B` sends an object
concentrated in one degree `q` with cohomology in `B` into degrees `≤ q + d`.** -/
lemma isLE_map_obj_of_isGE_of_isLE
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory D)
    (B : ObjectProperty C) (hB : B.IsClosedUnderIsomorphisms) (d : ℤ)
    (hSingle : ∀ (q : ℤ) (M : C), B M →
      (G.obj ((DerivedCategory.Plus.singleFunctor C q).obj M)).IsLE (q + d))
    (K : DerivedCategory.Plus C) (q : ℤ) [K.IsGE q] [K.IsLE q]
    (hK : B ((DerivedCategory.Plus.homologyFunctor C q).obj K)) :
    (G.obj K).IsLE (q + d) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_plus_singleFunctor_obj K q
  have := hSingle q M (hB.of_iso ((DerivedCategory.Plus.homologyFunctor C q).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := C) q).app M) hK)
  exact DerivedCategory.TStructure.t.isLE_of_iso (G.mapIso e).symm (q + d)

/-- **A triangulated functor of bounded cohomological dimension on a class `B` takes a bounded
object with cohomology in `B` to an object bounded above.** If `G` sends every `M[-q]` with
`M ∈ B` to an object in cohomological degrees `≤ q + d`, then it sends every `K` in `D⁺(C)`
living in degrees `[a, a + n]` with all cohomology in `B` to an object in degrees
`≤ a + n + d`.

The proof is a finite Postnikov induction on the length `n` of the window: the top cohomology
of `K` is split off by the truncation triangle `τ^{≤ b-1}K ⟶ K ⟶ τ^{≥ b}K` with `b = a + n + 1`,
the third term is a single object of `B`, and the bound for the first term is the inductive
hypothesis.

This is the local boundedness input of Stacks 0D6T. -/
theorem isLE_map_obj_of_cohomology_mem
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory D) [G.CommShift ℤ] [G.IsTriangulated]
    (B : ObjectProperty C) (hB : B.IsClosedUnderIsomorphisms) (d : ℤ)
    (hSingle : ∀ (q : ℤ) (M : C), B M →
      (G.obj ((DerivedCategory.Plus.singleFunctor C q).obj M)).IsLE (q + d)) :
    ∀ (a : ℤ) (n : ℕ) (K : DerivedCategory.Plus C), K.IsGE a → K.IsLE (a + n) →
      (∀ q : ℤ, a ≤ q → q ≤ a + n → B ((DerivedCategory.Plus.homologyFunctor C q).obj K)) →
      (G.obj K).IsLE (a + n + d) := by
  intro a n
  induction n with
  | zero =>
      intro K hGE hLE hmem
      have : K.IsLE a := by simpa using hLE
      simpa using isLE_map_obj_of_isGE_of_isLE G B hB d hSingle K a (hmem a le_rfl (by simp))
  | succ n ih =>
      intro K hGE hLE hmem
      let b := a + (n : ℤ) + 1
      have hb : b = a + n + 1 := rfl
      let t : Triangulated.TStructure (DerivedCategory.Plus C) :=
        DerivedCategory.Plus.TStructure.t
      have : K.IsLE b := by simpa [b, Nat.cast_succ, add_assoc] using hLE
      let τ := (t.truncLE (b - 1)).obj K
      let T₀ := (t.triangleLEGE (b - 1) b (sub_add_cancel b 1)).obj K
      have hT : G.mapTriangle.obj T₀ ∈ distTriang (DerivedCategory D) :=
        G.map_distinguished T₀ (t.triangleLEGE_distinguished (b - 1) b (sub_add_cancel b 1) K)
      have hτ : (G.obj τ).IsLE (a + n + d) := by
        refine ih τ ?_ (t.isLE_truncLE_obj K (b - 1) (a + n) (by omega))
          fun q haq hqb => ?_
        · dsimp [τ]
          infer_instance
        · exact prop_homology_truncLE_obj hB K (b - 1) q (by omega) (hmem q haq (by omega))
      have : T₀.obj₃.IsGE b := by
        change (t.truncGE b).obj K |>.IsGE b
        infer_instance
      have : T₀.obj₃.IsLE b := by
        change (t.truncGE b).obj K |>.IsLE b
        infer_instance
      have : IsIso ((DerivedCategory.Plus.homologyFunctor C b).map T₀.mor₂) := by
        change IsIso ((DerivedCategory.Plus.homologyFunctor C b).map ((t.truncGEπ b).app K))
        simpa [t] using DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app b b le_rfl K
      have h₃ : (G.obj T₀.obj₃).IsLE (b + d) :=
        isLE_map_obj_of_isGE_of_isLE G B hB d hSingle T₀.obj₃ b
          (hB.of_iso (asIso ((DerivedCategory.Plus.homologyFunctor C b).map T₀.mor₂))
            (hmem b (by omega) (by omega)))
      have h₁ : (G.mapTriangle.obj T₀).obj₁.IsLE (b + d) := by
        change (G.obj τ).IsLE (b + d)
        exact DerivedCategory.TStructure.t.isLE_of_le _ (a + n + d) (b + d)
          (by omega)
      have hmiddle := DerivedCategory.TStructure.t.isLE₂ (G.mapTriangle.obj T₀) hT (b + d)
        h₁ (by simpa using h₃)
      change (G.obj K).IsLE (b + d) at hmiddle
      simpa [b, Nat.cast_succ, add_assoc] using hmiddle

end DCAG.BoundedCohomologicalDimension

end
