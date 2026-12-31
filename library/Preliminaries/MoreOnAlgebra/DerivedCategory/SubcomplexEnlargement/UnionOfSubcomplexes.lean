/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/UnionOfSubcomplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.BoundedSubcomplexes
import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# The union of an increasing sequence of subcomplexes

Let `T` be the left derived functor of a functor `E` on complexes of modules and `E M ⟶ N` a
morphism that restricts to increasing sequences of subcomplexes with unions `M` and `N`. If the
kernels of the comparisons on cohomology die at the next stage and their images cover the previous
stage, then the comparison `T M ⟶ N` is an isomorphism. Conversely, an isomorphism of filtered
colimits has these two properties for a later stage.

## Main definitions

* `DCAG.SubcomplexEnlargement.SubcomplexFamily`: a subcomplex, as a family of submodules that is
  stable under the differential.
* `DCAG.SubcomplexEnlargement.familyDiagram`, `DCAG.SubcomplexEnlargement.familyCocone`: an
  increasing collection of subcomplexes as a diagram, and its cocone on the ambient complex.

## Main results

* `DCAG.SubcomplexEnlargement.familyIsColimit`: a directed collection of subcomplexes that covers
  each term has the ambient complex as its colimit.
* `DCAG.SubcomplexEnlargement.isIso_colimMap_of_stagewise`,
  `DCAG.SubcomplexEnlargement.isIso_of_stagewise_kernel_and_image`: a morphism of filtered diagrams
  whose kernels die and whose images cover at later stages is an isomorphism on colimits.
* `DCAG.SubcomplexEnlargement.isIso_comparison_of_stagewise_union`: the comparison at the union.

## References

* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

namespace DCAG.SubcomplexEnlargement

universe u v w t

attribute [local instance] HasDerivedCategory.standard

/-- Forgetting module structure preserves filtered colimits in the module universe. -/
private lemma forget_preservesFilteredColimitsOfShape
    {R : Type u} [Ring R] {J : Type v} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget (ModuleCat.{v} R)) := by
  change PreservesColimitsOfShape J
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v})
  infer_instance

attribute [local instance] forget_preservesFilteredColimitsOfShape

/-- Filtered colimits of modules are exact, for a ring in any universe. -/
lemma hasExactColimitsOfShape_moduleCat (R : Type u) [Ring R] (J : Type v) [SmallCategory J]
    [IsFiltered J] : HasExactColimitsOfShape J (ModuleCat.{v} R) := by
  have : ReflectsFiniteLimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) := inferInstance
  exact HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

/-- An element that is zero in a filtered colimit of modules is zero at a later stage. -/
private lemma exists_map_eq_zero_of_isColimit
    {R : Type u} [Ring R] {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ ModuleCat.{v} R} {c : Cocone F} (hc : IsColimit c)
    {j : J} (x : F.obj j) (hx : (c.ι.app j) x = 0) :
    ∃ (k : J) (f : j ⟶ k), (F.map f) x = 0 := by
  have h : (c.ι.app j) x = (c.ι.app j) 0 := by simpa using hx
  obtain ⟨k, f, hf⟩ := (hc.eq_iff' x 0).mp h
  exact ⟨k, f, by simpa using hf⟩

/-- If a morphism `F ⟶ G` of filtered diagrams of modules is injective on colimits, each element of
`F_j` that is zero in `G_j` is zero at a later stage of `F`. -/
private lemma exists_map_eq_zero_of_mono_colimitMap
    {R : Type u} [Ring R] {J : Type v} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ ModuleCat.{v} R} (α : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF)
    (g : cF.pt ⟶ cG.pt) [Mono g]
    (hg : ∀ j, cF.ι.app j ≫ g = α.app j ≫ cG.ι.app j)
    {j : J} (x : F.obj j) (hx : (α.app j) x = 0) :
    ∃ (k : J) (f : j ⟶ k), (F.map f) x = 0 := by
  apply exists_map_eq_zero_of_isColimit hF x
  apply (ModuleCat.mono_iff_injective g).mp inferInstance
  calc
    g ((cF.ι.app j) x) = (cG.ι.app j) ((α.app j) x) :=
      congrArg (fun h : F.obj j ⟶ cG.pt ↦ h x) (hg j)
    _ = g 0 := by simp [hx]

/-- If a morphism `F ⟶ G` of filtered diagrams of modules is surjective on colimits, the image of
each element of `G_j` at a later stage comes from `F`. -/
private lemma exists_preimage_of_epi_colimitMap
    {R : Type u} [Ring R] {J : Type v} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ ModuleCat.{v} R} (α : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG)
    (g : cF.pt ⟶ cG.pt) [Epi g]
    (hg : ∀ j, cF.ι.app j ≫ g = α.app j ≫ cG.ι.app j)
    {j : J} (y : G.obj j) :
    ∃ (k : J) (f : j ⟶ k) (x : F.obj k), (α.app k) x = (G.map f) y := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance ((cG.ι.app j) y)
  obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep F hF z
  have he : (cG.ι.app i) ((α.app i) x) = (cG.ι.app j) y := by
    calc
      _ = g ((cF.ι.app i) x) :=
        (congrArg (fun h : F.obj i ⟶ cG.pt ↦ h x) (hg i)).symm
      _ = _ := by rw [show (cF.ι.app i) x = z from hx, hz]
  obtain ⟨k, p, q, hpq⟩ := (hG.eq_iff G).mp he
  refine ⟨k, q, (F.map p) x, ?_⟩
  calc
    _ = (G.map p) ((α.app i) x) :=
      congrArg (fun h : F.obj i ⟶ G.obj k ↦ h x) (α.naturality p)
    _ = _ := hpq

/-- For each integer `i` let `F_i ⟶ G_i` be a morphism of diagrams of modules over `J` that is an
isomorphism on colimits. Let each subset of `J` of size at most an infinite cardinal `κ` have an
upper bound, and let all `F_i(j)` and `G_i(j)` have size at most `κ`. Then there is one `k ≥ j` such
that `F_i(j) ⟶ F_i(k)` kills the kernel of `F_i(j) ⟶ G_i(j)`, and the image of `G_i(j)` in `G_i(k)`
lies in the image of `F_i(k)`, for all `i`. -/
lemma exists_stage_killing_kernel_and_covering_image
    {R : Type u} [Ring R] {J : Type v} [Preorder J] [IsFiltered J]
    (F G : ℤ → J ⥤ ModuleCat.{v} R) (α : ∀ i, F i ⟶ G i)
    (cF : ∀ i, Cocone (F i)) (cG : ∀ i, Cocone (G i))
    (hF : ∀ i, IsColimit (cF i)) (hG : ∀ i, IsColimit (cG i))
    (g : ∀ i, (cF i).pt ⟶ (cG i).pt) (hgi : ∀ i, IsIso (g i))
    (hg : ∀ i j, (cF i).ι.app j ≫ g i = (α i).app j ≫ (cG i).ι.app j)
    {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ)
    (hdir : ∀ s : Set J, #s ≤ κ → ∃ k, ∀ j ∈ s, j ≤ k)
    (j : J) (hFj : ∀ i, #((F i).obj j) ≤ κ) (hGj : ∀ i, #((G i).obj j) ≤ κ) :
    ∃ (k : J) (p : j ⟶ k),
      (∀ i (x : (F i).obj j), ((α i).app j) x = 0 → ((F i).map p) x = 0) ∧
      (∀ i (y : (G i).obj j), ∃ x : (F i).obj k, ((α i).app k) x = ((G i).map p) y) := by
  have hx (i : ℤ) (x : (F i).obj j) : ∃ (k : J) (p : j ⟶ k),
      ((α i).app j) x = 0 → ((F i).map p) x = 0 := by
    by_cases h : ((α i).app j) x = 0
    · obtain ⟨k, p, hp⟩ := exists_map_eq_zero_of_mono_colimitMap (α i) (hF i) (g i) (hg i) x h
      exact ⟨k, p, fun _ ↦ hp⟩
    · exact ⟨j, 𝟙 j, fun h' ↦ (h h').elim⟩
  choose kx px hx using hx
  choose ky py xy hy using fun i (y : (G i).obj j) ↦
    exists_preimage_of_epi_colimitMap (α i) (hF i) (hG i) (g i) (hg i) y
  have hsize {X : ℤ → Type v} (hX : ∀ i, #(X i) ≤ κ) (f : (Σ i, X i) → J) :
      #(Set.range f) ≤ κ := by
    refine mk_range_le.trans ((mk_sigma X).le.trans ?_)
    exact (sum_le_sum _ _ hX).trans (sum_const_int_le hκ)
  obtain ⟨k, hk⟩ := hdir
    (insert j (Set.range (fun p : Σ i, (F i).obj j ↦ kx p.1 p.2) ∪
      Set.range fun p : Σ i, (G i).obj j ↦ ky p.1 p.2))
    (mk_insert_le.trans (add_le_of_le hκ ((mk_union_le _ _).trans
      (add_le_of_le hκ (hsize hFj _) (hsize hGj _))) (one_le_aleph0.trans hκ)))
  have hkx (i x) : kx i x ≤ k := hk _ (.inr (.inl ⟨⟨i, x⟩, rfl⟩))
  have hky (i y) : ky i y ≤ k := hk _ (.inr (.inr ⟨⟨i, y⟩, rfl⟩))
  refine ⟨k, homOfLE (hk j (.inl rfl)), fun i x h0 ↦ ?_,
    fun i y ↦ ⟨((F i).map (homOfLE (hky i y))) (xy i y), ?_⟩⟩
  · rw [Subsingleton.elim (homOfLE _) (px i x ≫ homOfLE (hkx i x)), (F i).map_comp,
      ModuleCat.comp_apply, hx i x h0, map_zero]
  · rw [Subsingleton.elim (homOfLE _) (py i y ≫ homOfLE (hky i y)), (G i).map_comp,
      ModuleCat.comp_apply, ← hy, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      (α i).naturality]

/-- A subcomplex of `M`, as a family of submodules of the terms that is stable under the
differential. -/
abbrev SubcomplexFamily {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c) :=
  {P : ∀ i, Submodule R (M.X i) // ∀ i j x, x ∈ P i → (M.d i j) x ∈ P j}

/-- The complex with the terms `P_i`. -/
abbrev SubcomplexFamily.toComplex
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {M : HomologicalComplex (ModuleCat.{v} R) c} (P : SubcomplexFamily M) :=
  complexOfSubmodules M P.1 P.2

/-- The inclusion in the ambient complex. -/
abbrev SubcomplexFamily.ι
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {M : HomologicalComplex (ModuleCat.{v} R) c} (P : SubcomplexFamily M) :=
  complexOfSubmodulesι M P.1 P.2

/-- The inclusion of a subcomplex in a larger one. -/
def SubcomplexFamily.map
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {M : HomologicalComplex (ModuleCat.{v} R) c} {P Q : SubcomplexFamily M} (h : P ≤ Q) :
    P.toComplex ⟶ Q.toComplex where
  f i := ModuleCat.ofHom (Submodule.inclusion (h i))
  comm' _ _ _ := rfl

/-- `SubcomplexFamily.map` is compatible with the inclusions in the ambient complex. -/
lemma SubcomplexFamily.map_ι
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {M : HomologicalComplex (ModuleCat.{v} R) c} {P Q : SubcomplexFamily M} (h : P ≤ Q) :
    SubcomplexFamily.map h ≫ Q.ι = P.ι := rfl

/-- The image of a morphism of complexes, as a subcomplex of the target. -/
def rangeFamily
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ M) : SubcomplexFamily M :=
  ⟨fun i ↦ LinearMap.range (φ.f i).hom, by
    rintro i j _ ⟨x, rfl⟩
    exact ⟨(K.d i j) x, (congrArg (fun g : K.X i ⟶ M.X j ↦ g x) (φ.comm i j)).symm⟩⟩

/-- The morphism from a complex to the image of a morphism. -/
def toRangeFamily
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ M) :
    K ⟶ (rangeFamily φ).toComplex where
  f i := ModuleCat.ofHom (φ.f i).hom.rangeRestrict
  comm' i j _ := by
    ext x
    exact Subtype.ext (congrArg (fun g : K.X i ⟶ M.X j ↦ g x) (φ.comm i j))

/-- The composite of `toRangeFamily` with the inclusion of the image is the given morphism. -/
lemma toRangeFamily_ι
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ M) :
    toRangeFamily φ ≫ (rangeFamily φ).ι = φ := rfl

/-- A monomorphism is an isomorphism onto its image. -/
lemma toRangeFamily_isIso
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ M) [Mono φ] :
    IsIso (toRangeFamily φ) := by
  have : Mono (toRangeFamily φ) := mono_of_mono_fac (toRangeFamily_ι φ)
  have : Epi (toRangeFamily φ) := HomologicalComplex.epi_of_epi_f _ (fun i ↦
    (ModuleCat.epi_iff_surjective _).mpr (φ.f i).hom.surjective_rangeRestrict)
  exact isIso_of_mono_of_epi _

attribute [local instance] toRangeFamily_isIso complexOfSubmodulesι_mono

/-- A term of the image has at most the size of the corresponding term of the source. -/
lemma mk_rangeFamily_term_le
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ M) (i : ι) :
    #((rangeFamily φ).toComplex.X i) ≤ #(K.X i) :=
  mk_le_of_surjective (φ.f i).hom.surjective_rangeRestrict

/-- The diagram of complexes of an increasing collection of subcomplexes. -/
def familyDiagram
    {R : Type u} [Ring R] {J : Type v} [Preorder J]
    {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (P : J → SubcomplexFamily M) (hP : Monotone P) :
    J ⥤ CochainComplex (ModuleCat.{v} R) ℤ where
  obj j := (P j).toComplex
  map g := SubcomplexFamily.map (hP (leOfHom g))

/-- The inclusions of an increasing collection of subcomplexes, as a cocone. -/
def familyCocone
    {R : Type u} [Ring R] {J : Type v} [Preorder J]
    {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (P : J → SubcomplexFamily M) (hP : Monotone P) : Cocone (familyDiagram P hP) where
  pt := M
  ι := { app := fun j ↦ (P j).ι }

/-- If a directed collection of subcomplexes covers each term of `M`, then `M` is its colimit. -/
noncomputable def familyIsColimit
    {R : Type u} [Ring R] {J : Type v} [Preorder J] [IsFiltered J]
    {M : CochainComplex (ModuleCat.{v} R) ℤ}
    (P : J → SubcomplexFamily M) (hP : Monotone P)
    (hcover : ∀ i (x : M.X i), ∃ j, x ∈ (P j).1 i) :
    IsColimit (familyCocone P hP) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  have : PreservesColimitsOfShape J (forget (ModuleCat.{v} R)) := by
    change PreservesColimitsOfShape J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v})
    infer_instance
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{v} R)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget (ModuleCat.{v} R))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨j, hj⟩ := hcover i x
    exact ⟨j, ⟨x, hj⟩, rfl⟩
  · intro j x y hxy
    refine ⟨j, 𝟙 j, ?_⟩
    have : x = y := Subtype.ext hxy
    rw [this]

/-- Let `φ : F ⟶ G` be a morphism of filtered diagrams of modules. If for each `j` there are a step
that carries the kernel of `φ_j` to zero and a step that carries `G_j` into the image of `φ`, then
`φ` is an isomorphism on colimits. -/
lemma isIso_colimMap_of_stagewise
    {S : Type u} [Ring S] {J : Type w} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ ModuleCat.{max t w} S} (φ : F ⟶ G)
    [PreservesColimit F (forget (ModuleCat.{max t w} S))]
    [PreservesColimit G (forget (ModuleCat.{max t w} S))]
    [HasColimit F] [HasColimit G]
    (hker : ∀ j : J, ∃ (j' : J) (p : j ⟶ j'),
      ∀ x : F.obj j, (φ.app j) x = 0 → (F.map p) x = 0)
    (himg : ∀ j : J, ∃ (j' : J) (p : j ⟶ j'),
      ∀ y : G.obj j, ∃ x : F.obj j', (φ.app j') x = (G.map p) y) :
    IsIso (colimMap φ) := by
  have hmono : Mono (colimMap φ) := by
    rw [ModuleCat.mono_iff_injective]
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨j, x, rfl⟩ := Concrete.colimit_exists_rep F z
    rw [← ModuleCat.comp_apply, ι_colimMap, ModuleCat.comp_apply] at hz
    obtain ⟨j₁, i, hi⟩ := Concrete.colimit_rep_eq_zero (F := G) (j := j)
      (x := (φ.app j) x) (hx := hz)
    have hnat : (φ.app j₁) ((F.map i) x) = (G.map i) ((φ.app j) x) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.naturality i]
    obtain ⟨j₂, p, hp⟩ := hker j₁
    have hzero : (F.map (i ≫ p)) x = 0 := by
      rw [F.map_comp, ModuleCat.comp_apply]
      exact hp _ (hnat.trans hi)
    calc colimit.ι F j x
        = colimit.ι F j₂ ((F.map (i ≫ p)) x) := by
          rw [← ModuleCat.comp_apply, colimit.w F (i ≫ p)]
      _ = 0 := by rw [hzero, map_zero]
  have hepi : Epi (colimMap φ) := by
    rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep G z
    obtain ⟨j', p, hp⟩ := himg j
    obtain ⟨x, hx⟩ := hp y
    refine ⟨colimit.ι F j' x, ?_⟩
    rw [← ModuleCat.comp_apply, ι_colimMap, ModuleCat.comp_apply, hx, ← ModuleCat.comp_apply,
      colimit.w G p]
  exact isIso_of_mono_of_epi _

/-! ### The colimit of a sequence of subcomplexes -/

section Sequence

/-- The forgetful functor on modules preserves sequential colimits. -/
lemma preservesColimitsOfShape_nat_forget (R : Type u) [Ring R] :
    PreservesColimitsOfShape ℕ (forget (ModuleCat.{v} R)) :=
  preservesColimitsOfShape_of_equiv (ULift.orderIso.{v, 0} (α := ℕ)).equivalence _

variable {R : Type u} [Ring R] {M : CochainComplex (ModuleCat.{v} R) ℤ}
  {X : ℕ → CochainComplex (ModuleCat.{v} R) ℤ} {q : ∀ n, X n ⟶ X (n + 1)}

/-- Compatible morphisms from a sequence of complexes to `M`, as a cocone. -/
def sequenceCocone (f : ∀ n, X n ⟶ M) (hq : ∀ n, q n ≫ f (n + 1) = f n) :
    Cocone (Functor.ofSequence q) where
  pt := M
  ι := NatTrans.ofSequence f fun n ↦ by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (hq n).trans (Category.comp_id _).symm

/-- Let `X_0 ⟶ X_1 ⟶ ⋯` be a sequence of subcomplexes of `M` whose union is `M`. Then `M` is the
colimit of the sequence. -/
def isColimitSequenceCocone (f : ∀ n, X n ⟶ M) [∀ n, Mono (f n)]
    (hq : ∀ n, q n ≫ f (n + 1) = f n)
    (hexh : ∀ (i : ℤ) (x : M.X i), ∃ (n : ℕ) (y : (X n).X i), ((f n).f i) y = x) :
    IsColimit (sequenceCocone f hq) := by
  refine HomologicalComplex.isColimitOfEval _ _ fun i ↦ ?_
  have := preservesColimitsOfShape_nat_forget.{u, v} R
  have : ReflectsColimitsOfShape ℕ (forget (ModuleCat.{v} R)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget (ModuleCat.{v} R))
    (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun n x y hxy ↦ ⟨n, 𝟙 n, ?_⟩)
  · obtain ⟨n, y, hy⟩ := hexh i x
    exact ⟨n, y, hy.symm⟩
  · rw [(ModuleCat.mono_iff_injective ((f n).f i)).mp inferInstance hxy]

end Sequence

/-- The inclusion of images induced by a commutative triangle over the common target. -/
lemma rangeFamily_compatible
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M M₁ : CochainComplex (ModuleCat.{w} A) ℤ}
    {N N₁ : CochainComplex (ModuleCat.{w} B) ℤ}
    (E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ)
    (m : M₁ ⟶ M) (n : N₁ ⟶ N) [Mono m] [Mono n]
    (b : E.obj M ⟶ N) (b₁ : E.obj M₁ ⟶ N₁) (hb : E.map m ≫ b = b₁ ≫ n) :
    ∃ b' : E.obj (rangeFamily m).toComplex ⟶ (rangeFamily n).toComplex,
      E.map (rangeFamily m).ι ≫ b = b' ≫ (rangeFamily n).ι := by
  refine ⟨E.map (inv (toRangeFamily m)) ≫ b₁ ≫ toRangeFamily n, ?_⟩
  have hm : inv (toRangeFamily m) ≫ m = (rangeFamily m).ι := by
    rw [← cancel_epi (toRangeFamily m), ← Category.assoc, IsIso.hom_inv_id,
      Category.id_comp, toRangeFamily_ι]
  rw [Category.assoc, Category.assoc, toRangeFamily_ι, ← hb, ← Category.assoc,
    ← E.map_comp, hm]

/-- Let `φ : F ⟶ G` be a morphism of filtered diagrams of modules, and `g` the morphism of their
colimits. If for each `j` there are a step that carries the kernel of `φ_j` to zero and a step that
carries `G_j` into the image of `φ`, then `g` is an isomorphism. -/
lemma isIso_of_stagewise_kernel_and_image
    {R : Type u} [Ring R] {J : Type w} [SmallCategory J] [IsFiltered J]
    [PreservesColimitsOfShape J (forget (ModuleCat.{max t w} R))]
    {F G : J ⥤ ModuleCat.{max t w} R} (φ : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hcF : IsColimit cF) (hcG : IsColimit cG)
    (g : cF.pt ⟶ cG.pt) (hg : ∀ j, cF.ι.app j ≫ g = φ.app j ≫ cG.ι.app j)
    (hker : ∀ j : J, ∃ (j' : J) (p : j ⟶ j'),
      ∀ x : F.obj j, (φ.app j) x = 0 → (F.map p) x = 0)
    (himg : ∀ j : J, ∃ (j' : J) (p : j ⟶ j'),
      ∀ y : G.obj j, ∃ x : F.obj j', (φ.app j') x = (G.map p) y) :
    IsIso g := by
  have : HasColimit F := ⟨⟨⟨cF, hcF⟩⟩⟩
  have : HasColimit G := ⟨⟨⟨cG, hcG⟩⟩⟩
  have := isIso_colimMap_of_stagewise.{u, w, t} φ hker himg
  let eF := (colimit.isColimit F).coconePointUniqueUpToIso hcF
  let eG := (colimit.isColimit G).coconePointUniqueUpToIso hcG
  have hgeq : g = eF.inv ≫ colimMap φ ≫ eG.hom := by
    rw [Iso.eq_inv_comp]
    refine colimit.hom_ext fun j ↦ ?_
    have hF := IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) hcF j
    have hG := IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) hcG j
    dsimp only [colimit.cocone_ι] at hF hG
    rw [← Category.assoc, hF, hg, ι_colimMap_assoc, hG]
  rw [hgeq]
  infer_instance

/-! ### The comparison at the union of a chain of subcomplexes -/

/-- The square of `comparison_square` after a functor `H`. -/
lemma map_comparison_square {C D E E' : Type*} [Category* C] [Category* D] [Category* E]
    [Category* E'] {F : C ⥤ D} {T : C ⥤ E} {Q : D ⥤ E} (α : T ⟶ F ⋙ Q) (H : E ⥤ E')
    {M₁ M : C} {N₁ N : D} (m : M₁ ⟶ M) (n : N₁ ⟶ N)
    (b₁ : F.obj M₁ ⟶ N₁) (b : F.obj M ⟶ N) (h : F.map m ≫ b = b₁ ≫ n) :
    H.map (T.map m) ≫ H.map (α.app M ≫ Q.map b) =
      H.map (α.app M₁ ≫ Q.map b₁) ≫ H.map (Q.map n) := by
  rw [← H.map_comp, ← H.map_comp, comparison_square α m n b₁ b h]

/-- The cohomology of complexes of modules commutes with filtered colimits. -/
lemma preservesColimitsOfShape_Q_homologyFunctor (R : Type u) [Ring R] (J : Type v)
    [SmallCategory J] [IsFiltered J] (i : ℤ) :
    PreservesColimitsOfShape J
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) i) :=
  have := hasExactColimitsOfShape_moduleCat.{u, v} R J
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor
    (A := ModuleCat.{v} R) (J := J) (ComplexShape.up ℤ) i
  preservesColimitsOfShape_of_natIso
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) i).symm

/-- Let `(T, α)` be a left derived functor of a functor `E` on complexes of modules, `b : E M ⟶ N`
a morphism, and `M_n ⊆ M` and `N_n ⊆ N` increasing sequences of subcomplexes with unions `M` and
`N` such that `b` restricts to `E M_n ⟶ N_n`. Let `T` followed by cohomology preserve sequential
colimits. Let the kernel of the comparison `T M_n ⟶ N_n` on cohomology die in `T M_{n+1}`, and let
the cohomology of `N_n` in that of `N_{n+1}` come from `T M_{n+1}`. Then the comparison `T M ⟶ N`
is an isomorphism.

The sequence is indexed by `ULift ℕ`, in the universe of the modules. -/
theorem isIso_comparison_of_stagewise_union
    {A : Type u} {B : Type v} [Ring A] [CommRing B]
    (E : CochainComplex (ModuleCat.{max u v w} A) ℤ ⥤
      CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤ DerivedCategory (ModuleCat.{max u v w} B))
    (α : DerivedCategory.Q ⋙ T ⟶ E ⋙ DerivedCategory.Q)
    (hpres : ∀ i : ℤ, PreservesColimitsOfShape (ULift.{max u v w, 0} ℕ)
      (DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i))
    {M : CochainComplex (ModuleCat.{max u v w} A) ℤ}
    {N : CochainComplex (ModuleCat.{max u v w} B) ℤ} (b : E.obj M ⟶ N)
    (Ms : ℕ → CochainComplex (ModuleCat.{max u v w} A) ℤ)
    (Ns : ℕ → CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (cM : ∀ n, Ms n ⟶ M) (cN : ∀ n, Ns n ⟶ N)
    (pM : ∀ n, Ms n ⟶ Ms (n + 1)) (pN : ∀ n, Ns n ⟶ Ns (n + 1))
    (bs : ∀ n, E.obj (Ms n) ⟶ Ns n)
    (hmM : ∀ n, Mono (cM n)) (hmN : ∀ n, Mono (cN n))
    (hpM : ∀ n, pM n ≫ cM (n + 1) = cM n) (hpN : ∀ n, pN n ≫ cN (n + 1) = cN n)
    (hexhM : ∀ (i : ℤ) (x : M.X i), ∃ (n : ℕ) (y : (Ms n).X i), ((cM n).f i) y = x)
    (hexhN : ∀ (i : ℤ) (x : N.X i), ∃ (n : ℕ) (y : (Ns n).X i), ((cN n).f i) y = x)
    (hbs : ∀ n, E.map (cM n) ≫ b = bs n ≫ cN n)
    (hker : ∀ (n : ℕ) (i : ℤ)
      (x : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
        (T.obj (DerivedCategory.Q.obj (Ms n)))),
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
          (α.app (Ms n) ≫ DerivedCategory.Q.map (bs n))) x = 0 →
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
          (T.map (DerivedCategory.Q.map (pM n)))) x = 0)
    (himg : ∀ (n : ℕ) (i : ℤ)
      (y : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
        (DerivedCategory.Q.obj (Ns n))),
      ∃ x : (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
        (T.obj (DerivedCategory.Q.obj (Ms (n + 1)))),
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
            (α.app (Ms (n + 1)) ≫ DerivedCategory.Q.map (bs (n + 1)))) x =
          ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).map
            (DerivedCategory.Q.map (pN n))) y) :
    IsIso (α.app M ≫ DerivedCategory.Q.map b) := by
  let e := (ULift.orderIso.{max u v w, 0} (α := ℕ)).equivalence
  have := preservesColimitsOfShape_nat_forget.{v, max u v w} B
  rw [DerivedCategory.isIso_iff]
  intro i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i
  have hbp (n : ℕ) : E.map (pM n) ≫ bs (n + 1) = bs n ≫ pN n := by
    rw [← cancel_mono (cN (n + 1)), Category.assoc, Category.assoc, hpN, ← hbs, ← hbs,
      ← E.map_comp_assoc, hpM]
  let φ : Functor.ofSequence pM ⋙ DerivedCategory.Q ⋙ T ⋙ H ⟶
      Functor.ofSequence pN ⋙ DerivedCategory.Q ⋙ H :=
    NatTrans.ofSequence (fun n ↦ H.map (α.app (Ms n) ≫ DerivedCategory.Q.map (bs n))) fun n ↦ by
      simp only [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
      exact map_comparison_square α H (pM n) (pN n) (bs n) (bs (n + 1)) (hbp n)
  have : PreservesColimitsOfShape ℕ (DerivedCategory.Q ⋙ T ⋙ H) :=
    have := hpres i
    preservesColimitsOfShape_of_equiv e _
  have : PreservesColimitsOfShape ℕ (DerivedCategory.Q ⋙ H) :=
    have := preservesColimitsOfShape_Q_homologyFunctor B (ULift.{max u v w, 0} ℕ) i
    preservesColimitsOfShape_of_equiv e _
  refine isIso_of_stagewise_kernel_and_image.{v, 0, max u v w} φ
    (isColimitOfPreserves (DerivedCategory.Q ⋙ T ⋙ H) (isColimitSequenceCocone cM hpM hexhM))
    (isColimitOfPreserves (DerivedCategory.Q ⋙ H) (isColimitSequenceCocone cN hpN hexhN)) _
    (fun n ↦ map_comparison_square α H (cM n) (cN n) (bs n) b (hbs n))
    (fun n ↦ ⟨n + 1, homOfLE (Nat.le_succ n), fun x hx ↦ ?_⟩)
    (fun n ↦ ⟨n + 1, homOfLE (Nat.le_succ n), fun y ↦ ?_⟩)
  · rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
    exact hker n i x hx
  · rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
    exact himg n i y

end DCAG.SubcomplexEnlargement
