/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargementTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.CompatibleEnlargements

/-!
# Kernels and images in all larger subcomplexes

By `DCAG.SubcomplexEnlargement.exists_enlargements_killing_kernel_and_covering_image`, subcomplexes
can be enlarged to `M₂` and `N₂` such that given kernels and cokernels of a map on cohomology
disappear. They then disappear in all larger compatible subcomplexes.

## Main results

* `DCAG.SubcomplexEnlargement.exists_enlargements_stagewise_elementwise`: the statement on elements.

## References

* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

namespace DCAG.SubcomplexEnlargement

universe u v w

attribute [local instance] HasDerivedCategory.standard

/-- Let `A → B` be a homomorphism of commutative rings. There is a cardinal `κ` with the following
property. Let `b : B ⊗_A M ⟶ N` be a morphism of complexes such that `B ⊗ᴸ_A M ⟶ N` is an
isomorphism, and let `b` restrict to `B ⊗_A M₁ ⟶ N₁` for subcomplexes `M₁ ⊆ M` and `N₁ ⊆ N`. Then
there are subcomplexes `M₂ ⊆ M` and `N₂ ⊆ N` of size at most the maximum of `κ` and the size of
`M₁` and `N₁` such that for all subcomplexes `M'` and `N'` that contain `M₁`, `M₂` and `N₁`, `N₂`,
and to which `b` restricts:

* a class of `H^i(B ⊗ᴸ_A M₁)` that is zero in `H^i(N₁)` is zero in `H^i(B ⊗ᴸ_A M')`;
* the image in `H^i(N')` of a class of `H^i(N₁)` comes from `H^i(B ⊗ᴸ_A M')`. -/
theorem exists_enlargements_stagewise_elementwise
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ κ : Cardinal.{max u v},
      letI : (ModuleCat.extendScalars.{u, v, max v (max u w)} f).IsLeftAdjoint :=
        ModuleCat.instIsLeftAdjointExtendScalars.{u, v, max u w} f
      let E : CochainComplex (ModuleCat.{max u v w} A) ℤ ⥤
          CochainComplex (ModuleCat.{max u v w} B) ℤ :=
        (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
          (ComplexShape.up ℤ)
      ∀ (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤
          DerivedCategory (ModuleCat.{max u v w} B))
        (α : DerivedCategory.Q (C := ModuleCat.{max u v w} A) ⋙ T ⟶
          E ⋙ DerivedCategory.Q (C := ModuleCat.{max u v w} B))
        [T.IsLeftDerivedFunctor α
          (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ))]
        (M : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N : CochainComplex (ModuleCat.{max u v w} B) ℤ)
        (b : E.obj M ⟶ N),
      IsIso (α.app M ≫ DerivedCategory.Q.map b) →
      ∀ (M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
        (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
        (b₁ : E.obj M₁ ⟶ N₁),
      E.map m₁ ≫ b = b₁ ≫ n₁ →
      ∃ (M₂ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N₂ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
        (m₂ : M₂ ⟶ M) (n₂ : N₂ ⟶ N),
        Cardinal.mk ((Σ i : ℤ, M₂.X i) ⊕ (Σ i : ℤ, N₂.X i)) ≤
            max (Cardinal.lift.{w} κ)
              (Cardinal.mk ((Σ i : ℤ, M₁.X i) ⊕ (Σ i : ℤ, N₁.X i))) ∧
          ∀ (M' : CochainComplex (ModuleCat.{max u v w} A) ℤ)
            (N' : CochainComplex (ModuleCat.{max u v w} B) ℤ)
            (m' : M' ⟶ M) (n' : N' ⟶ N) (_ : Mono m') (_ : Mono n')
            (p : M₁ ⟶ M') (q : N₁ ⟶ N') (b' : E.obj M' ⟶ N'),
            p ≫ m' = m₁ → q ≫ n' = n₁ → E.map m' ≫ b = b' ≫ n' →
            (∀ i, Set.range (m₂.f i) ⊆ Set.range (m'.f i)) →
            (∀ i, Set.range (n₂.f i) ⊆ Set.range (n'.f i)) →
            (∀ (i : ℤ)
              (x : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
                (T.obj (DerivedCategory.Q.obj M₁))),
              ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
                  (α.app M₁ ≫ DerivedCategory.Q.map b₁)) x = 0 →
                ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
                  (T.map (DerivedCategory.Q.map p))) x = 0) ∧
            (∀ (i : ℤ)
              (y : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
                (DerivedCategory.Q.obj N₁)),
              ∃ x : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
                (T.obj (DerivedCategory.Q.obj M')),
                ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
                    (α.app M' ≫ DerivedCategory.Q.map b')) x =
                  ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
                    (DerivedCategory.Q.map q)) y) := by
  obtain ⟨κ, hκ⟩ := exists_enlargements_killing_kernel_and_covering_image.{u, v, w} f
  refine ⟨κ, ?_⟩
  intro E T α hT M N b hb M₁ N₁ m₁ n₁ hm₁ hn₁ b₁ hcomm
  obtain ⟨M₂, N₂, m₂, n₂, _, _, m₁₂, n₁₂, _, _, b₂, hmfac, hnfac, hbfac, hker, himg, hsize⟩ :=
    hκ T α M N b hb M₁ N₁ m₁ n₁ b₁ hcomm
  refine ⟨M₂, N₂, m₂, n₂, hsize, ?_⟩
  intro M' N' m' n' _ _ p q b' hp hq hb' hMr hNr
  obtain ⟨χ, hχ⟩ := exists_lift_of_range_subset m₂ m' hMr
  obtain ⟨ψ, hψ⟩ := exists_lift_of_range_subset n₂ n' hNr
  have hpχ : m₁₂ ≫ χ = p := by
    rw [← cancel_mono m', Category.assoc, hχ, hmfac, hp]
  have hqψ : n₁₂ ≫ ψ = q := by
    rw [← cancel_mono n', Category.assoc, hψ, hnfac, hq]
  have hsq : E.map χ ≫ b' = b₂ ≫ ψ := by
    rw [← cancel_mono n', Category.assoc, Category.assoc, hψ, ← hb', ← Category.assoc,
      ← Functor.map_comp, hχ, (hbfac : E.map m₂ ≫ b = b₂ ≫ n₂)]
  refine ⟨fun i x hx ↦ ?_, fun i y ↦ ?_⟩
  · rw [← hpχ]
    simp only [Functor.map_comp, ModuleCat.comp_apply]
    rw [forall_of_kernel_comp_eq_zero _ _ (hker i) x hx, map_zero]
  · obtain ⟨x', hx'⟩ := forall_exists_of_imageSubobject_le _ _ (himg i) y
    refine ⟨(DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
      (T.map (DerivedCategory.Q.map χ)) x', ?_⟩
    have hcs := ConcreteCategory.congr_hom
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).congr_map
        (comparison_square α χ ψ b₂ b' hsq)) x'
    simp only [Functor.comp_map, Functor.map_comp, ModuleCat.comp_apply] at hcs hx' ⊢
    rw [hcs, hx', ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, hqψ]

end DCAG.SubcomplexEnlargement

end
