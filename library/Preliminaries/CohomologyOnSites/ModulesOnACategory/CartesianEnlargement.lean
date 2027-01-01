/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargement.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
CartesianEnlargementAtTheUnion.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementExists.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.DerivedBaseChangeOfSections
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.SmallFactorizationThroughSums
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargementTransport
import Preliminaries.Tags.StacksAttribute

/-!
# Small objects of the category of quasi-coherent objects

Let `C` be a category with the chaotic topology and `O` a presheaf of commutative rings on `C`. A
small subcomplex of a complex in `QC(O)` is contained in a small subcomplex in `QC(O)`: this is the
union of a sequence of subcomplexes, in which each member contains sections that repair the failure
of the comparison maps to be isomorphisms at the one before. It follows that `QC(O)` has a cardinal
`κ` such that the objects of size at most `κ` detect nonzero objects and that morphisms from them to
countable direct sums factor through direct sums of such objects.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_hasCartesianEnlargement`: small
  subcomplexes are contained in small ones in `QC(O)`.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_small_cartesian_factorization`: a
  morphism from a small object to one of `QC(O)` factors through a small object of `QC(O)`.
* `exists_cardinal_small_nonzero_map_and_factorization`: there is a cardinal `κ` such that the
  objects of `QC(O)` of size at most `κ` detect nonzero objects, and maps from them to countable
  direct sums factor through direct sums of such objects ([Stacks, Tag 0GYZ]).

## References

* [Stacks Project, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}

/-! ### The comparison map at the union of a sequence of subcomplexes -/

section Comparison

variable {U V : Cᵒᵖ} (a : V ⟶ U) (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x)

/-- Let `p : G ⟶ G'` be a morphism of complexes. On cohomology, the kernel of the comparison map
`G(V) ⊗^L O(U) ⟶ G(U)` goes to zero in `G'(V) ⊗^L O(U)`, and the image of `G(U)` in `G'(U)` is in
the image of `G'(V) ⊗^L O(U)`. -/
private def RepairsComparison {G G' : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (p : G ⟶ G') : Prop :=
  ∀ i : ℤ,
    (∀ x, (DerivedCategory.homologyFunctor (ModuleCat.{max u v r w} (O.obj U)) i).map
        (derivedSectionsComparison.{w} a hO G) x = 0 →
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v r w} (O.obj U)) i).map
        ((dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U)).map
          (DerivedCategory.Q.map ((sectionsComplexFunctor.{w} O V).map p))) x = 0) ∧
    ∀ y, ∃ x, (DerivedCategory.homologyFunctor (ModuleCat.{max u v r w} (O.obj U)) i).map
        (derivedSectionsComparison.{w} a hO G') x =
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v r w} (O.obj U)) i).map
        (DerivedCategory.Q.map ((sectionsComplexFunctor.{w} O U).map p)) y

/-- Let `H` be the union of a sequence `G₀ ⊆ G₁ ⊆ ⋯` of subcomplexes of `F` in which every step
repairs the comparison map. Then the comparison map of `H` is an isomorphism. -/
private theorem isIso_derivedSectionsComparison_of_union
    {F H : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    {G : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (h : H ⟶ F) (γ : ∀ n, G n ⟶ F) (p : ∀ n, G n ⟶ G (n + 1)) (k : ∀ n, G n ⟶ H) [Mono h]
    (hγ : ∀ n, Mono (γ n)) (hp : ∀ n, p n ≫ γ (n + 1) = γ n) (hk : ∀ n, k n ≫ h = γ n)
    (hexh : ∀ (i : ℤ) (X : Cᵒᵖ) (x : (H.X i).obj X), ∃ n y, ((k n).f i).app X y = x)
    (hrep : ∀ n, RepairsComparison.{w} a hO (p n)) :
    IsIso (derivedSectionsComparison.{w} a hO H) := by
  let := commRingOfComm (O.obj V) (hO V)
  let := commRingOfComm (O.obj U) (hO U)
  have hkm (n : ℕ) : Mono (k n) := have := hγ n; mono_of_mono_fac (hk n)
  have hpk (n : ℕ) : p n ≫ k (n + 1) = k n := by
    rw [← cancel_mono h, Category.assoc, hk, hp, hk]
  let α : DerivedCategory.Q ⋙ dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U) ⟶
      (ModuleCat.extendScalars.{r, r, max u v r w} (O.map a).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := dBaseChangeComparison.{w} a hO
  have : (dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U)).IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v r w} (O.obj V)) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{r, r, max u v w} (O.map a).hom).isLeftDerived
  exact DCAG.SubcomplexEnlargement.isIso_comparison_of_stagewise_union.{r, r, max u v r w}
    _ _ α
    (fun i ↦
      DCAG.SubcomplexEnlargement.derivedBaseChangeHomology_preservesFilteredColimits_ulift.{r,
        r, max u v r w} (O.map a).hom _ α (J := ULift.{max u v r w, 0} ℕ) i)
    ((sectionsComparison.{w} a hO).app H) _ _
    (fun n ↦ (sectionsComplexFunctor.{w} O V).map (k n))
    (fun n ↦ (sectionsComplexFunctor.{w} O U).map (k n))
    (fun n ↦ (sectionsComplexFunctor.{w} O V).map (p n))
    (fun n ↦ (sectionsComplexFunctor.{w} O U).map (p n))
    (fun n ↦ (sectionsComparison.{w} a hO).app (G n))
    (fun n ↦ mono_sectionsComplexFunctor_map.{w} (k n) V)
    (fun n ↦ mono_sectionsComplexFunctor_map.{w} (k n) U)
    (fun n ↦ by rw [← Functor.map_comp, hpk]) (fun n ↦ by rw [← Functor.map_comp, hpk])
    (fun i x ↦ hexh i V x) (fun i x ↦ hexh i U x)
    (fun n ↦ (sectionsComparison.{w} a hO).naturality (k n))
    (fun n i ↦ (hrep n i).1) (fun n i ↦ (hrep n i).2)

/-- The sections of a complex over one object are at most all its sections. -/
private lemma mk_sections_le (G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (W : Cᵒᵖ) :
    Cardinal.mk (Σ i : ℤ, ((sectionsComplexFunctor.{w} O W).obj G).X i) ≤
      complexSectionSize.{w} O G := by
  refine Cardinal.mk_le_of_injective (f := fun x ↦ (⟨x.1, W.unop, x.2⟩ :
    Σ i : ℤ, Σ W : C, (G.X i).obj (op W))) fun ⟨i, x⟩ ⟨j, y⟩ h ↦ ?_
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h)).2)

/-- The sections of a complex over two objects are at most `max ℵ₀ |G|`. -/
private lemma mk_sum_sections_le (G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ)
    (W W' : Cᵒᵖ) :
    Cardinal.mk ((Σ i : ℤ, ((sectionsComplexFunctor.{w} O W).obj G).X i) ⊕
        (Σ i : ℤ, ((sectionsComplexFunctor.{w} O W').obj G).X i)) ≤
      max Cardinal.aleph0 (complexSectionSize.{w} O G) := by
  rw [← Cardinal.add_def]
  exact (Cardinal.add_le_max _ _).trans (max_le (max_le
    (le_max_of_le_right (mk_sections_le.{w} G W)) (le_max_of_le_right (mk_sections_le.{w} G W')))
    (le_max_left _ _))

/-- The union of the ranges of a family of maps has at most as many elements as the source. -/
private lemma mk_sigma_range_le {ι : Type*} {α β : ι → Type v} (f : ∀ i, α i → β i) :
    Cardinal.mk (Σ i, Set.range (f i)) ≤ Cardinal.mk (Σ i, α i) := by
  rw [Cardinal.mk_sigma, Cardinal.mk_sigma]
  exact Cardinal.sum_le_sum _ _ fun i ↦ Cardinal.mk_range_le

/-- There is a cardinal `κ` with the following property. Let the comparison map of `F` be an
isomorphism and `G` a subcomplex of `F`. There are families of at most `max κ |G|` sections of `F`
over `V` and over `U` such that the inclusion of `G` into a larger subcomplex of `F` that contains
them repairs the comparison map. -/
private theorem exists_sections_repairsComparison :
    ∃ κ : Cardinal.{max u v r w},
      ∀ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
        IsIso (derivedSectionsComparison.{w} a hO F) →
        ∀ (G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (g : G ⟶ F) [Mono g],
          ∃ (Ms : ∀ j : ℤ, Set ((F.X j).obj V)) (Ns : ∀ j : ℤ, Set ((F.X j).obj U)),
            Cardinal.mk (Σ i, Ms i) ≤ max κ (complexSectionSize.{w} O G) ∧
            Cardinal.mk (Σ i, Ns i) ≤ max κ (complexSectionSize.{w} O G) ∧
            ∀ (G' : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (g' : G' ⟶ F) [Mono g']
              (p : G ⟶ G'), p ≫ g' = g →
              (∀ i, Ms i ⊆ Set.range ((g'.f i).app V)) →
              (∀ i, Ns i ⊆ Set.range ((g'.f i).app U)) → RepairsComparison.{w} a hO p := by
  let := commRingOfComm (O.obj V) (hO V)
  let := commRingOfComm (O.obj U) (hO U)
  obtain ⟨κ, hκ⟩ :=
    DCAG.SubcomplexEnlargement.exists_enlargements_stagewise_elementwise.{r, r, max u v r w}
      (O.map a).hom
  let α : DerivedCategory.Q ⋙ dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U) ⟶
      (ModuleCat.extendScalars.{r, r, max u v r w} (O.map a).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := dBaseChangeComparison.{w} a hO
  have : (dBaseChange.{r, max u v w} (O.map a) (hO V) (hO U)).IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v r w} (O.obj V)) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{r, r, max u v w} (O.map a).hom).isLeftDerived
  refine ⟨max Cardinal.aleph0 (Cardinal.lift.{max u v r w} κ), fun F hF G g _ ↦ ?_⟩
  have (W : Cᵒᵖ) := mono_sectionsComplexFunctor_map.{w} g W
  obtain ⟨M₂, N₂, m₂, n₂, hsize, hmain⟩ := hκ _ α _ _
    ((sectionsComparison.{w} a hO).app F) hF _ _ ((sectionsComplexFunctor.{w} O V).map g)
    ((sectionsComplexFunctor.{w} O U).map g) ((sectionsComparison.{w} a hO).app G)
    ((sectionsComparison.{w} a hO).naturality g)
  replace hsize := hsize.trans (max_le (le_max_of_le_left (le_max_right _ _))
    ((mk_sum_sections_le.{w} G V U).trans (max_le_max_right _ (le_max_left _ _))))
  refine ⟨fun i ↦ Set.range (m₂.f i), fun i ↦ Set.range (n₂.f i),
    (mk_sigma_range_le _).trans ((Cardinal.mk_le_of_injective Sum.inl_injective).trans hsize),
    (mk_sigma_range_le _).trans ((Cardinal.mk_le_of_injective Sum.inr_injective).trans hsize),
    fun G' g' _ p hp hM hN i ↦ ?_⟩
  have h := hmain _ _ ((sectionsComplexFunctor.{w} O V).map g')
    ((sectionsComplexFunctor.{w} O U).map g') (mono_sectionsComplexFunctor_map.{w} g' V)
    (mono_sectionsComplexFunctor_map.{w} g' U) ((sectionsComplexFunctor.{w} O V).map p)
    ((sectionsComplexFunctor.{w} O U).map p) ((sectionsComparison.{w} a hO).app G')
    (by rw [← Functor.map_comp, hp]) (by rw [← Functor.map_comp, hp])
    ((sectionsComparison.{w} a hO).naturality g') hM hN
  exact ⟨h.1 i, h.2 i⟩

/-- There is a cardinal `κ₀` such that for `κ ≥ κ₀` and every complex `F` whose comparison map is an
isomorphism there are families of sections of `F` for every complex `G` over `F`, with at most `κ`
elements if `G` has at most `κ` sections, which repair the comparison map if `G` is a subcomplex. -/
private theorem exists_sections_rule :
    ∃ κ₀ : Cardinal.{max u v r w}, ∀ κ ≥ κ₀,
      ∀ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
        IsIso (derivedSectionsComparison.{w} a hO F) →
        ∃ (Ms : ∀ G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ, (G ⟶ F) →
            ∀ j : ℤ, Set ((F.X j).obj V))
          (Ns : ∀ G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ, (G ⟶ F) →
            ∀ j : ℤ, Set ((F.X j).obj U)),
          (∀ G g, complexSectionSize.{w} O G ≤ κ → Cardinal.mk (Σ i, Ms G g i) ≤ κ) ∧
          (∀ G g, complexSectionSize.{w} O G ≤ κ → Cardinal.mk (Σ i, Ns G g i) ≤ κ) ∧
          ∀ G g, Mono g → ∀ (G' : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ)
            (g' : G' ⟶ F) [Mono g'] (p : G ⟶ G'), p ≫ g' = g →
            (∀ i, Ms G g i ⊆ Set.range ((g'.f i).app V)) →
            (∀ i, Ns G g i ⊆ Set.range ((g'.f i).app U)) → RepairsComparison.{w} a hO p := by
  classical
  obtain ⟨κ₀, h₀⟩ := exists_sections_repairsComparison.{w} a hO
  refine ⟨κ₀, fun κ hκ F hF ↦ ?_⟩
  choose Ms Ns hMs hNs h using h₀ F hF
  refine ⟨fun G g ↦ if hg : Mono g then Ms G g else fun _ ↦ ∅,
    fun G g ↦ if hg : Mono g then Ns G g else fun _ ↦ ∅, fun G g hG ↦ ?_, fun G g hG ↦ ?_,
    fun G g hg G' g' _ p hp hM hN ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact (hMs G g).trans (max_le hκ hG)
    · simp
  · dsimp only
    split_ifs
    · exact (hNs G g).trans (max_le hκ hG)
    · simp
  · simp only [hg, ↓reduceDIte] at hM hN
    exact h G g G' g' p hp hM hN

end Comparison

/-! ### Enlargement of small subcomplexes in `QC(O)` -/

/-- The set of the morphisms of `C`, in a higher universe. -/
private abbrev Arrows.{t, b, a} (C : Type a) [Category.{b} C] : Type (max a b t) :=
  ULift.{t} (Σ Z W : C, (Z ⟶ W))

/-- A union over the morphisms of `C` of sets with at most `κ` elements has at most `κ` elements. -/
private lemma mk_sigma_arrows_le.{t} {κ : Cardinal.{max u v t}} (hκ : Cardinal.aleph0 ≤ κ)
    (hC : Cardinal.mk (Arrows.{t, v, u} C) ≤ κ) {P : Arrows.{t, v, u} C → Type (max u v t)}
    (hP : ∀ q, Cardinal.mk (P q) ≤ κ) : Cardinal.mk (Σ q, P q) ≤ κ :=
  Cardinal.mk_sigma_le_of_le.{max u v t, max u v t} hκ (by simpa using hC) hP

/-- Let families `Ms` and `Ns` of at most `κ` sections of `F` be given for every morphism of `C`,
over its target and its source. Together they have at most `κ` elements. -/
private lemma size_sections_of_arrows_le {F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    {κ : Cardinal.{max u v r w}} (hκ : Cardinal.aleph0 ≤ κ)
    (hC : Cardinal.mk (Arrows.{max r w, v, u} C) ≤ κ)
    (Ms : ∀ (q : Arrows.{max r w, v, u} C) (i : ℤ), Set ((F.X i).obj (op q.down.2.1)))
    (Ns : ∀ (q : Arrows.{max r w, v, u} C) (i : ℤ), Set ((F.X i).obj (op q.down.1)))
    (hMs : ∀ q, Cardinal.mk (Σ i, Ms q i) ≤ κ) (hNs : ∀ q, Cardinal.mk (Σ i, Ns q i) ≤ κ) :
    presheafSectionFamilySize.{w} (F := F) (fun i Y ↦
      {x | (∃ (Z : C) (f : Z ⟶ Y), x ∈ Ms ⟨⟨Z, Y, f⟩⟩ i) ∨
        ∃ (W : C) (f : Y ⟶ W), x ∈ Ns ⟨⟨Y, W, f⟩⟩ i}) ≤ κ := by
  refine (Cardinal.mk_le_of_surjective
    (f := fun t : (Σ q, Σ i, Ms q i) ⊕ (Σ q, Σ i, Ns q i) ↦
      t.elim (fun t ↦ ⟨t.2.1, t.1.down.2.1, t.2.2.1, .inl ⟨_, _, t.2.2.2⟩⟩)
        fun t ↦ ⟨t.2.1, t.1.down.1, t.2.2.1, .inr ⟨_, _, t.2.2.2⟩⟩) ?_).trans ?_
  · rintro ⟨i, Y, x, ⟨Z, f, hx⟩ | ⟨W, f, hx⟩⟩
    · exact ⟨.inl ⟨⟨⟨Z, Y, f⟩⟩, i, x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨⟨⟨Y, W, f⟩⟩, i, x, hx⟩, rfl⟩
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hκ (mk_sigma_arrows_le.{u, v, max r w} hκ hC hMs)
      (mk_sigma_arrows_le.{u, v, max r w} hκ hC hNs)

variable (O)

/-- Let `O` be a presheaf of commutative rings. There is a cardinal `κ₀` such that for every
infinite `κ ≥ κ₀` every subcomplex with at most `κ` sections of a complex in `QC(O)` is contained in
a subcomplex with at most `κ` sections in `QC(O)`. -/
theorem exists_hasCartesianEnlargement (bc : BaseChangeData.{w} O)
    (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x) :
    ∃ κ₀ : Cardinal.{max u v r w}, ∀ κ : Cardinal.{max u v r w},
      max Cardinal.aleph0 κ₀ ≤ κ → HasCartesianEnlargement.{w} O bc κ := by
  obtain ⟨κ₁, h₁⟩ := exists_iterated_enlargement_containing_sections.{w} O
  choose κ₂ h₂ using fun q : Arrows.{max r w, v, u} C ↦
    exists_sections_rule.{w} (Quiver.Hom.op q.down.2.2) hO
  refine ⟨max κ₁ (max (⨆ q, κ₂ q) (Cardinal.mk (Arrows.{max r w, v, u} C))),
    fun κ hκ F hF S g hg hS ↦ ?_⟩
  simp only [max_le_iff] at hκ
  obtain ⟨hκ₀, hκ₁, hκ₂, hC⟩ := hκ
  choose Ms Ns hMs hNs hrep using fun q ↦ h₂ q κ
    ((le_ciSup Cardinal.bddAbove_of_small q).trans hκ₂) F
    ((isIso_comparison_Q_iff_derivedSections.{w} _ hO bc F).1 (hF _))
  obtain ⟨H, h, kS, G, γ, p, k, -, hh, hkS, hH, hγ, hp, hk, hcont, hexh⟩ := h₁ F
    (max_le hκ₀ hκ₁) _ (fun G g hG ↦ size_sections_of_arrows_le.{w} hκ₀ hC (fun q ↦ Ms q G g)
      (fun q ↦ Ns q G g) (fun q ↦ hMs q G g hG) fun q ↦ hNs q G g hG) S g hg hS
  refine ⟨H, h, kS, hh, hkS, fun {U V} a ↦ ?_, hH⟩
  refine (isIso_comparison_Q_iff_derivedSections.{w} a hO bc H).2
    (isIso_derivedSectionsComparison_of_union.{w} a hO h γ p k hγ hp hk hexh fun n ↦ ?_)
  have := hγ (n + 1)
  exact hrep ⟨⟨U.unop, V.unop, a.unop⟩⟩ (G n) (γ n) (hγ n) _ (γ (n + 1)) (p n) (hp n)
    (fun i x hx ↦ hcont n i V.unop x (.inl ⟨U.unop, a.unop, hx⟩))
    fun i x hx ↦ hcont n i U.unop x (.inr ⟨V.unop, a.unop, hx⟩)

/-! ### Factorization through small objects of `QC(O)` -/

/-- There is a cardinal `κ₀`, depending on `C` and `O` only, such that for every `κ ≥ κ₀` with the
property of `HasCartesianEnlargement` every morphism from an object of `D(O)` of size at most `κ` to
an object of `QC(O)` factors through an object of `QC(O)` of size at most `κ`. -/
theorem exists_small_cartesian_factorization (bc : BaseChangeData.{w} O) :
    ∃ κ₀ : Cardinal.{max u v r w}, ∀ κ : Cardinal.{max u v r w}, κ₀ ≤ κ →
      HasCartesianEnlargement.{w} O bc κ →
      ∀ (A B : DMod.{w} O) (φ : A ⟶ B), IsQC.{w} bc B →
        derivedObjectSize.{w} O A ≤ κ →
        ∃ (A' : DMod.{w} O) (a : A ⟶ A') (b : A' ⟶ B),
          IsQC.{w} bc A' ∧ derivedObjectSize.{w} O A' ≤ κ ∧ φ = a ≫ b := by
  obtain ⟨κ₀, hκ₀⟩ := exists_small_model_of_hom.{w} O
  refine ⟨κ₀, fun κ hκ henl A B φ hB hA ↦ ?_⟩
  obtain ⟨F, ⟨e⟩, -⟩ := exists_representative_of_derivedObjectSize.{w} O B
  obtain ⟨S, g, θ, hS, hg⟩ := hκ₀ A B φ F e
  obtain ⟨k, -, hk⟩ := exists_epi_factor_imageComplexSubmodule.{w} g
  obtain ⟨H, h, j, -, hj, hH, hsize⟩ := henl F
    (ObjectProperty.prop_of_iso (IsQC.{w} bc) e.symm hB) _
    (imageComplexSubmodule.{w} g).ι inferInstance
    ((complexSectionSize_imageComplexSubmodule_le.{w} g).trans (hS.trans (max_le hκ hA)))
  refine ⟨DerivedCategory.Q.obj H, θ.inv ≫ DerivedCategory.Q.map (k ≫ j),
    DerivedCategory.Q.map h ≫ e.hom, hH,
    (derivedObjectSize_le_complexSectionSize.{w} O H).trans hsize, ?_⟩
  rw [Category.assoc, Iso.eq_inv_comp, hg, ← Category.assoc, ← DerivedCategory.Q.map_comp,
    Category.assoc, hj, hk]

/-! ### Small objects of `QC(O)` -/

/-- Let `O` be a presheaf of commutative rings. There is a cardinal `κ` with two properties. Every
nonzero object of `QC(O)` receives a nonzero morphism from an object of `QC(O)` of size at most `κ`.
Every morphism from an object of `QC(O)` of size at most `κ` to a direct sum `⨁ Kₙ` of objects of
`QC(O)` factors through a direct sum of morphisms `Eₙ ⟶ Kₙ` from objects of `QC(O)` of size at most
`κ`. -/
@[stacks 0GYZ "for a presheaf of commutative rings"]
theorem exists_cardinal_small_nonzero_map_and_factorization (bc : BaseChangeData.{w} O)
    (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x) :
    ∃ κ : Cardinal.{max u v r w},
      (∀ K : QC.{w} bc, ¬ IsZero K.obj →
          ∃ (E : QC.{w} bc) (f : E ⟶ K), f ≠ 0 ∧ derivedObjectSize.{w} O E.obj ≤ κ) ∧
        (∀ (E : QC.{w} bc) (K : ℕ → QC.{w} bc) (α : E.obj ⟶ ∐ fun n ↦ (K n).obj),
          derivedObjectSize.{w} O E.obj ≤ κ →
          ∃ (E' : ℕ → QC.{w} bc) (f : ∀ n, E' n ⟶ K n)
            (β : E.obj ⟶ ∐ fun n ↦ (E' n).obj),
            (∀ n, derivedObjectSize.{w} O (E' n).obj ≤ κ) ∧
              α = β ≫ Limits.Sigma.map fun n ↦ (QCι.{w} bc).map (f n)) := by
  obtain ⟨kenl, henl0⟩ := exists_hasCartesianEnlargement.{w} O bc hO
  obtain ⟨kcart, hcart⟩ := exists_small_cartesian_factorization.{w} O bc
  obtain ⟨ksum, hsum⟩ := exists_factorization_of_sum_of_derivedObjectSize_le.{w} O
  set kappa : Cardinal.{max u v r w} :=
    max (max Cardinal.aleph0 kenl)
      (max kcart (max ksum (singleGeneratorBound.{w} O))) with hkappa
  have henl : HasCartesianEnlargement.{w} O bc kappa := henl0 kappa (le_max_left _ _)
  have hgen : singleGeneratorBound.{w} O ≤ kappa :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hcartle : kcart ≤ kappa := le_max_of_le_right (le_max_left _ _)
  have hsumle : ksum ≤ kappa := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  refine ⟨kappa, fun K hK ↦ exists_nonzero_map_of_size_le_of_cartesianEnlargement.{w} O bc
    hgen henl K hK, ?_⟩
  intro E K α hE
  obtain ⟨E₀, f₀, β₀, hsize₀, heq₀⟩ :=
    hsum kappa hsumle E.obj (fun n ↦ (K n).obj) α hE
  choose A' aa bb hA'QC hA'size hA'fac using fun n ↦
    hcart kappa hcartle henl (E₀ n) ((K n).obj) (f₀ n) (K n).property (hsize₀ n)
  have hmap : (Limits.Sigma.map aa) ≫ (Limits.Sigma.map bb) = Limits.Sigma.map f₀ := by
    refine Limits.Sigma.hom_ext _ _ fun n ↦ ?_
    simp only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, hA'fac n, Category.assoc]
  refine ⟨fun n ↦ ⟨A' n, hA'QC n⟩, fun n ↦ ObjectProperty.homMk (bb n),
    β₀ ≫ Limits.Sigma.map aa, hA'size, ?_⟩
  change α = (β₀ ≫ Limits.Sigma.map aa) ≫ Limits.Sigma.map bb
  rw [Category.assoc, hmap]
  exact heq₀

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
