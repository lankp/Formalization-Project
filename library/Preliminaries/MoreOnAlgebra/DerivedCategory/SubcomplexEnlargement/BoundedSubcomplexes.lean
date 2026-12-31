/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/BoundedSubcomplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Tactic.Basify

/-!
# Subcomplexes of bounded size

Let `A → B` be a homomorphism of commutative rings, `M` a complex of `A`-modules, `N` a complex of
`B`-modules and `B ⊗_A M ⟶ N` a morphism. Sets of elements of `M` and `N` of size at most an
infinite cardinal `κ` that bounds `A` and `B` lie in subcomplexes `M₂` and `N₂` of size at most `κ`
such that the morphism restricts to `B ⊗_A M₂ ⟶ N₂`.

A subcomplex is a complex with a monomorphism to `M`. Its size is the cardinality of the disjoint
union of its terms.

## Main definitions

* `DCAG.SubcomplexEnlargement.complexOfSubmodules`: the subcomplex given by submodules of the terms
  that are stable under the differential.

## Main results

* `DCAG.SubcomplexEnlargement.exists_lift_of_range_subset`: a morphism factors through a
  monomorphism of complexes if its image lies in the image of the monomorphism.
* `DCAG.SubcomplexEnlargement.exists_compatible_enlargement_cardinal_le`: the compatible
  subcomplexes `M₂` and `N₂`.

## References

* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

namespace DCAG.SubcomplexEnlargement

universe u v w

/-- Let `κ` be infinite. A quotient of the set of lists in a set of size at most `κ` has size at
most `κ`. -/
private lemma mk_le_of_surjective_list
    {α β : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (g : List α → β) (hg : Function.Surjective g) (hα : #α ≤ κ) : #β ≤ κ :=
  (mk_le_of_surjective hg).trans ((mk_list_le_max _).trans (max_le hκ hα))

/-- A sum of countably many copies of an infinite cardinal `κ` is at most `κ`. -/
lemma sum_const_int_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Cardinal.sum (fun _ : ℤ ↦ κ) ≤ κ := by
  rw [sum_const, lift_uzero, mk_int, lift_aleph0]
  exact mul_le_of_le hκ hκ le_rfl

/-- The set of finitely supported functions between two sets of size at most `κ`, with `κ` infinite,
has size at most `κ`. -/
lemma mk_finsupp_le_of_le
    {α : Type u} {β : Type v} [Zero β] {κ : Cardinal.{max u v}}
    (hκ : ℵ₀ ≤ κ) (hα : lift.{v} #α ≤ κ) (hβ : lift.{u} #β ≤ κ) :
    #(α →₀ β) ≤ κ := by
  classical
  refine (mk_le_of_injective (Finsupp.graph_injective α β)).trans
    (mk_le_of_surjective_list hκ List.toFinset (fun s ↦ ⟨s.toList, by simp⟩) ?_)
  rw [mk_prod]
  exact mul_le_of_le hκ hα hβ

/-- The span of at most `κ` elements over a ring of size at most `κ`, with `κ` infinite, has size at
most `κ`. -/
private lemma mk_span_le_of_le
    {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Set M) {κ : Cardinal.{max u v}}
    (hκ : ℵ₀ ≤ κ) (hR : lift.{v} #R ≤ κ) (hs : lift.{u} #s ≤ κ) :
    lift.{u} #(Submodule.span R s) ≤ κ := by
  rw [Finsupp.span_eq_range_linearCombination]
  calc
    _ ≤ #(s →₀ R) := by
      have h := lift_mk_le_lift_mk_of_surjective
        (Finsupp.linearCombination R (Subtype.val : s → M)).surjective_rangeRestrict
      rw [lift_umax.{v, u}, lift_id'.{v, u}] at h
      exact h
    _ ≤ κ := mk_finsupp_le_of_le hκ hs hR

/-- The submodule of `M_i` spanned by `s_i` and the images of all `s_j` under the differentials. -/
private abbrev differentialSpan
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c) (s : ∀ i, Set (M.X i))
    (i : ι) : Submodule R (M.X i) :=
  Submodule.span R (s i ∪ ⋃ j, (M.d j i) '' s j)

/-- The set `s_i` lies in `differentialSpan M s i`. -/
private lemma subset_differentialSpan
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c) (s : ∀ i, Set (M.X i))
    (i : ι) : s i ⊆ differentialSpan M s i :=
  fun _ hx ↦ Submodule.subset_span (Or.inl hx)

/-- The submodules `differentialSpan M s i` are stable under the differential. -/
private lemma differentialSpan_d_mem
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c) (s : ∀ i, Set (M.X i))
    (i j : ι) (x : M.X i) (hx : x ∈ differentialSpan M s i) :
    (M.d i j) x ∈ differentialSpan M s j := by
  change x ∈ (differentialSpan M s j).comap (M.d i j).hom
  apply (Submodule.span_le.mpr ?_) hx
  rintro y (hy | hy)
  · exact Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩))
  · rcases Set.mem_iUnion.mp hy with ⟨k, z, hz, rfl⟩
    change (M.d i j) ((M.d k i) z) ∈ differentialSpan M s j
    have he : (M.d i j) ((M.d k i) z) = 0 :=
      congrArg (fun f : M.X k ⟶ M.X j ↦ f z) (M.d_comp_d k i j)
    rw [he]
    exact Submodule.zero_mem _

/-- The subcomplex of `M` with the terms `P_i`, for submodules stable under the differential. -/
def complexOfSubmodules
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c)
    (P : ∀ i, Submodule R (M.X i))
    (hP : ∀ i j x, x ∈ P i → (M.d i j) x ∈ P j) :
    HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (P i)
  d i j := ModuleCat.ofHom ((M.d i j).hom.restrict (hP i j))
  shape i j hij := by
    ext x
    exact congrArg (fun f : M.X i ⟶ M.X j ↦ f x) (M.shape i j hij)
  d_comp_d' i j k _ _ := by
    ext x
    exact congrArg (fun f : M.X i ⟶ M.X k ↦ f x) (M.d_comp_d i j k)

/-- The inclusion of `complexOfSubmodules` in `M`. -/
def complexOfSubmodulesι
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c)
    (P : ∀ i, Submodule R (M.X i))
    (hP : ∀ i j x, x ∈ P i → (M.d i j) x ∈ P j) :
    complexOfSubmodules M P hP ⟶ M where
  f i := ModuleCat.ofHom (P i).subtype
  comm' _ _ _ := rfl

/-- The inclusion of `complexOfSubmodules` is a monomorphism. -/
lemma complexOfSubmodulesι_mono
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (M : HomologicalComplex (ModuleCat.{v} R) c)
    (P : ∀ i, Submodule R (M.X i))
    (hP : ∀ i j x, x ∈ P i → (M.d i j) x ∈ P j) :
    Mono (complexOfSubmodulesι M P hP) := by
  have : ∀ i, Mono ((complexOfSubmodulesι M P hP).f i) := fun i ↦
    (ModuleCat.mono_iff_injective ((complexOfSubmodulesι M P hP).f i)).mpr
      Subtype.val_injective
  exact HomologicalComplex.mono_of_mono_f (complexOfSubmodulesι M P hP) this

/-- If the sets `s_i` and the ring have size at most `κ`, with `κ` infinite, then so has
`differentialSpan M s i`. -/
private lemma mk_differentialSpan_le
    {R : Type u} [Ring R]
    (M : CochainComplex (ModuleCat.{max u v} R) ℤ) (s : ∀ i, Set (M.X i))
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ) (hR : lift.{v} #R ≤ κ)
    (hs : ∀ i, #(s i) ≤ κ) (i : ℤ) : #(differentialSpan M s i) ≤ κ := by
  have hgen : #((s i ∪ ⋃ j, (M.d j i) '' s j) : Set (M.X i)) ≤ κ := by
    apply (mk_union_le _ _).trans
    apply add_le_of_le hκ (hs i)
    have hu := mk_iUnion_le_sum_mk_lift (f := fun j ↦ (M.d j i) '' s j)
    rw [lift_uzero] at hu
    exact hu.trans ((sum_le_sum _ _ (fun j ↦
      (mk_image_le (f := M.d j i)).trans (hs j))).trans (sum_const_int_le hκ))
  have h := mk_span_le_of_le (R := R) (s i ∪ ⋃ j, (M.d j i) '' s j)
    (κ := κ) hκ (by rwa [lift_umax.{u, v}]) (by rwa [lift_id'.{u, v}])
  rwa [lift_id'.{u, v}] at h

/-- If the sets `s_i` and the ring have size at most `κ`, with `κ` infinite, then so has the
disjoint union of the `differentialSpan M s i`. -/
private lemma mk_sigma_differentialSpan_le
    {R : Type u} [Ring R]
    (M : CochainComplex (ModuleCat.{max u v} R) ℤ) (s : ∀ i, Set (M.X i))
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ) (hR : lift.{v} #R ≤ κ)
    (hs : ∀ i, #(s i) ≤ κ) : #(Σ i, differentialSpan M s i) ≤ κ := by
  rw [mk_sigma]
  exact (sum_le_sum _ _ (mk_differentialSpan_le M s hκ hR hs)).trans (sum_const_int_le hκ)

/-- A morphism with values in the submodules `P_i` factors through `complexOfSubmodules`. -/
private lemma exists_lift_complexOfSubmodules
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K M : HomologicalComplex (ModuleCat.{v} R) c}
    (P : ∀ i, Submodule R (M.X i))
    (hP : ∀ i j x, x ∈ P i → (M.d i j) x ∈ P j)
    (φ : K ⟶ M) (hφ : ∀ i x, (φ.f i) x ∈ P i) :
    ∃ ψ : K ⟶ complexOfSubmodules M P hP,
      ψ ≫ complexOfSubmodulesι M P hP = φ := by
  refine ⟨{
    f := fun i ↦ ModuleCat.ofHom ((φ.f i).hom.codRestrict (P i) (hφ i))
    comm' := fun i j _ ↦ ?_ }, ?_⟩
  · ext x
    exact Subtype.ext (congrArg (fun f : K.X i ⟶ M.X j ↦ f x) (φ.comm i j))
  · ext i x
    rfl

/-- A subcomplex and sets `s_i` that contain its terms lie in a subcomplex of size at most `κ`, if
the `s_i` and the ring have size at most the infinite cardinal `κ`. -/
private lemma exists_enlargement_cardinal_le
    {R : Type u} [Ring R]
    {K M : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (φ : K ⟶ M) [Mono φ] (s : ∀ i, Set (M.X i))
    (hφ : ∀ i x, (φ.f i) x ∈ s i)
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ) (hR : lift.{v} #R ≤ κ)
    (hs : ∀ i, #(s i) ≤ κ) :
    ∃ (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
      (ι : P ⟶ M) (ψ : K ⟶ P),
      Mono ι ∧ Mono ψ ∧ ψ ≫ ι = φ ∧
      (∀ i, s i ⊆ Set.range (ι.f i)) ∧ #(Σ i, P.X i) ≤ κ := by
  obtain ⟨ψ, hψ⟩ := exists_lift_complexOfSubmodules
    (differentialSpan M s) (differentialSpan_d_mem M s) φ
    (fun i x ↦ subset_differentialSpan M s i (hφ i x))
  refine ⟨_, complexOfSubmodulesι M (differentialSpan M s)
    (differentialSpan_d_mem M s), ψ, complexOfSubmodulesι_mono _ _ _,
    mono_of_mono_fac hψ, hψ, ?_, ?_⟩
  · intro i x hx
    exact ⟨⟨x, subset_differentialSpan M s i hx⟩, rfl⟩
  · exact mk_sigma_differentialSpan_le M s hκ hR hs

/-- A natural transformation `T ⟶ F ⋙ Q` carries a square with the sides `F m`, `b₁`, `b` and `n` to
a square with the sides `T m` and `Q n`. -/
lemma comparison_square
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {T : C ⥤ E} {Q : D ⥤ E} (α : T ⟶ F ⋙ Q)
    {M₁ M : C} {N₁ N : D} (m : M₁ ⟶ M) (n : N₁ ⟶ N)
    (b₁ : F.obj M₁ ⟶ N₁) (b : F.obj M ⟶ N)
    (h : F.map m ≫ b = b₁ ≫ n) :
    T.map m ≫ (α.app M ≫ Q.map b) = (α.app M₁ ≫ Q.map b₁) ≫ Q.map n := by
  rw [← Category.assoc, α.naturality]
  change (α.app M₁ ≫ Q.map (F.map m)) ≫ Q.map b = _
  rw [Category.assoc, ← Q.map_comp, h, Q.map_comp, ← Category.assoc]

/-- The tensor product of two modules of size at most an infinite cardinal `κ` has size at most `κ`.
-/
private lemma mk_tensorProduct_le_of_le
    {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {κ : Cardinal.{max v w}} (hκ : ℵ₀ ≤ κ)
    (hM : lift.{w} #M ≤ κ) (hN : lift.{v} #N ≤ κ) :
    #(TensorProduct R M N) ≤ κ := by
  let g : List (M × N) → TensorProduct R M N :=
    fun l ↦ (l.map (fun p ↦ TensorProduct.tmul R p.1 p.2)).sum
  have hg : Function.Surjective g := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m n => exact ⟨[(m, n)], by simp [g]⟩
    | add x y hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := hy
      exact ⟨l ++ k, by simp [g]⟩
  refine mk_le_of_surjective_list hκ g hg ?_
  rw [mk_prod]
  exact mul_le_of_le hκ hM hN

/-- The extension of scalars of a module of size at most `κ` to a ring of size at most `κ`, with `κ`
infinite, has size at most `κ`. -/
private lemma mk_extendScalars_obj_le
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P : ModuleCat.{max u v w} A) {κ : Cardinal.{max u v w}}
    (hκ : ℵ₀ ≤ κ) (hB : lift.{max u w} #B ≤ κ) (hP : #P ≤ κ) :
    #((ModuleCat.extendScalars f).obj P) ≤ κ := by
  change #(TensorProduct A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) P) ≤ κ
  apply mk_tensorProduct_le_of_le hκ
  · change lift.{max u v w} #B ≤ κ
    rwa [lift_umax.{v, max u w}]
  · rwa [lift_id'.{v, max u w}]

/-- A morphism `φ` of complexes factors through a monomorphism `ψ` if the image of `φ` lies in the
image of `ψ` in each degree. -/
lemma exists_lift_of_range_subset
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    {K L M : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ M) (ψ : L ⟶ M) [Mono ψ]
    (h : ∀ i, Set.range (φ.f i) ⊆ Set.range (ψ.f i)) :
    ∃ χ : K ⟶ L, χ ≫ ψ = φ := by
  classical
  have hψ : ∀ i, Function.Injective (ψ.f i) := fun i ↦
    (ModuleCat.mono_iff_injective (ψ.f i)).mp inferInstance
  let g (i : ι) : K.X i ⟶ L.X i := ModuleCat.ofHom
    ((φ.f i).hom.codLift (ψ.f i).hom (hψ i) (fun x ↦ h i ⟨x, rfl⟩))
  have hg (i : ι) : g i ≫ ψ.f i = φ.f i :=
    ModuleCat.hom_ext (LinearMap.comp_codLift (φ.f i).hom (ψ.f i).hom (hψ i)
      (fun x ↦ h i ⟨x, rfl⟩))
  refine ⟨{ f := g, comm' := fun i j _ ↦ ?_ }, ?_⟩
  · rw [← cancel_mono (ψ.f j), Category.assoc, ← ψ.comm,
      ← Category.assoc, hg, φ.comm, Category.assoc, hg]
  · exact HomologicalComplex.Hom.ext (funext hg)

/-- A term of a family has at most the size of the disjoint union. -/
lemma mk_term_le_mk_sigma
    {ι : Type} {X : ι → Type v} (i : ι) : #(X i) ≤ #(Σ j, X j) :=
  mk_le_of_injective (f := Sigma.mk i) (by intro x y h; simpa using h)

/-- Extension of scalars carries zero morphisms to zero morphisms. -/
private lemma extendScalars_preservesZeroMorphisms
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) :
    (ModuleCat.extendScalars.{u, v, w} f).PreservesZeroMorphisms := by
  constructor
  intro M N
  apply ModuleCat.hom_ext
  dsimp [ModuleCat.extendScalars, ModuleCat.ExtendScalars.map']
  let := ((algebraMap B B).comp f).toAlgebra
  exact LinearMap.baseChange_zero

attribute [local instance] extendScalars_preservesZeroMorphisms

/-- Let `M₁ ⊆ M` and `N₁ ⊆ N` be subcomplexes, and `s_i ⊆ M_i` and `t_i ⊆ N_i` sets that contain
their terms. If the sets and the rings have size at most an infinite cardinal `κ`, then there are
subcomplexes `M₂ ⊇ M₁` and `N₂ ⊇ N₁` that contain the sets, have together size at most `κ`, and are
such that `b` restricts to `B ⊗_A M₂ ⟶ N₂`. -/
lemma exists_compatible_enlargement_cardinal_le
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (M M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
    (N N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
    (b : ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    (s : ∀ i, Set (M.X i)) (t : ∀ i, Set (N.X i))
    (hm₁ : ∀ i x, (m₁.f i) x ∈ s i) (hn₁ : ∀ i x, (n₁.f i) x ∈ t i)
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hA : lift.{max v w} #A ≤ κ) (hB : lift.{max u w} #B ≤ κ)
    (hs : ∀ i, #(s i) ≤ κ) (ht : ∀ i, #(t i) ≤ κ) :
    let E := (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
      (ComplexShape.up ℤ)
    ∃ (M₂ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
      (N₂ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
      (m₂ : M₂ ⟶ M) (n₂ : N₂ ⟶ N)
      (_ : Mono m₂) (_ : Mono n₂)
      (m₁₂ : M₁ ⟶ M₂) (n₁₂ : N₁ ⟶ N₂) (_ : Mono m₁₂) (_ : Mono n₁₂)
      (b₂ : E.obj M₂ ⟶ N₂),
      m₁₂ ≫ m₂ = m₁ ∧ n₁₂ ≫ n₂ = n₁ ∧ E.map m₂ ≫ b = b₂ ≫ n₂ ∧
      (∀ i, s i ⊆ Set.range (m₂.f i)) ∧ (∀ i, t i ⊆ Set.range (n₂.f i)) ∧
      #((Σ i, M₂.X i) ⊕ (Σ i, N₂.X i)) ≤ κ := by
  classical
  let E := (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  obtain ⟨M₂, m₂, m₁₂, hm₂, hm₁₂, hmf, hms, hMc⟩ :=
    exists_enlargement_cardinal_le m₁ s hm₁ hκ hA hs
  let φ : E.obj M₂ ⟶ N := E.map m₂ ≫ b
  let t' (i : ℤ) : Set (N.X i) := t i ∪ Set.range (φ.f i)
  have ht' (i : ℤ) : #(t' i) ≤ κ := by
    exact (mk_union_le _ _).trans (add_le_of_le hκ (ht i) ((mk_range_le (f := φ.f i)).trans
      (mk_extendScalars_obj_le f (M₂.X i) hκ hB ((mk_term_le_mk_sigma i).trans hMc))))
  obtain ⟨N₂, n₂, n₁₂, hn₂, hn₁₂, hnf, hns, hNc⟩ :=
    exists_enlargement_cardinal_le n₁ t' (fun i x ↦ Or.inl (hn₁ i x)) hκ hB ht'
  let := hn₂
  obtain ⟨b₂, hb₂⟩ := exists_lift_of_range_subset φ n₂
    (fun i x hx ↦ hns i (Or.inr hx))
  refine ⟨M₂, N₂, m₂, n₂, hm₂, hn₂, m₁₂, n₁₂, hm₁₂, hn₁₂, b₂,
    hmf, hnf, hb₂.symm, hms, fun i x hx ↦ hns i (Or.inl hx), ?_⟩
  rw [mk_sum, lift_id, lift_id]
  exact add_le_of_le hκ hMc hNc

/-- A direct sum has size at most `κ` if the disjoint union of its summands has, for `κ` infinite.
-/
private lemma mk_directSum_le_of_le
    {ι : Type v} {X : ι → Type w} [∀ i, AddCommMonoid (X i)]
    {κ : Cardinal.{max v w}} (hκ : ℵ₀ ≤ κ) (hX : #(Σ i, X i) ≤ κ) :
    #(DirectSum ι X) ≤ κ := by
  classical
  let g : List (Σ i, X i) → DirectSum ι X :=
    fun l ↦ (l.map (fun p ↦ DirectSum.of X p.1 p.2)).sum
  have hg : Function.Surjective g := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨[], rfl⟩
    | of i x => exact ⟨[⟨i, x⟩], by simp [g]⟩
    | add x y hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := hy
      exact ⟨l ++ k, by simp [g]⟩
  exact mk_le_of_surjective_list hκ g hg hX

/-- A countable coproduct of modules of size at most an infinite cardinal `κ` has size at most `κ`.
-/
private lemma mk_countable_coproduct_le
    {R : Type u} [Ring R] {ι : Type} [Countable ι]
    (X : ι → ModuleCat.{v} R) [HasCoproduct X]
    {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hX : ∀ i, #(X i) ≤ κ) :
    #(∐ X : ModuleCat.{v} R) ≤ κ := by
  classical
  rw [mk_congr (ModuleCat.coprodIsoDirectSum X).toLinearEquiv.toEquiv]
  apply mk_directSum_le_of_le hκ
  rw [mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ι ↦ κ) := sum_le_sum _ _ hX
    _ ≤ κ := by
      rw [sum_const, lift_uzero]
      exact mul_le_of_le hκ ((lift_le.mpr mk_le_aleph0).trans (by simpa using hκ)) le_rfl

/-- The homology of a complex of modules in degree `i` has at most the size of its term of degree
`i`. -/
lemma mk_homology_le_mk_term
    {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    #(K.homology i) ≤ #(K.X i) := by
  calc
    _ ≤ #(K.cycles i) := mk_le_of_surjective
      ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance)
    _ ≤ #(K.X i) := mk_le_of_injective
      ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance)

/-- The terms of the tensor product of two complexes with terms of size at most an infinite cardinal
`κ` have size at most `κ`. -/
lemma mk_tensorRight_term_le
    {R : Type u} [CommRing R] (K P : CochainComplex (ModuleCat.{u} R) ℤ)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hK : ∀ i, #(K.X i) ≤ κ) (hP : ∀ i, #(P.X i) ≤ κ) (i : ℤ) :
    #(((CategoryTheory.MonoidalCategory.tensorRight P).obj K).X i) ≤ κ := by
  change #(∐ (fun p : {p : ℤ × ℤ // p.1 + p.2 = i} ↦
    ModuleCat.of R (TensorProduct R (K.X p.1.1) (P.X p.1.2))) : ModuleCat.{u} R) ≤ κ
  exact mk_countable_coproduct_le _ hκ fun p ↦
    mk_tensorProduct_le_of_le hκ (by simpa using hK p.1.1) (by simpa using hP p.1.2)

end DCAG.SubcomplexEnlargement
