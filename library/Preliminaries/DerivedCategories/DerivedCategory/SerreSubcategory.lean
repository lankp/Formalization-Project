/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedAboveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Subcategories of the derived category given by the cohomology objects

Let `B` be a weak Serre subcategory of an abelian category `A`.  The objects of `D(A)` whose
cohomology objects lie in `B` form a strictly full saturated triangulated subcategory `D_B(A)`, and
so do its bounded versions.  If `B` is a Serre subcategory and every epimorphism of `A` onto an
object of `B` can be restricted to an object of `B`, then `D⁻(B)` is `D⁻_B(A)`.

## Main definitions

* `WeakSerre.IsWeakSerre`: weak Serre subcategories, by the condition on five term exact sequences.
* `DerivedCategoryB.derivedCategoryB`, `derivedCategoryBPlus`, `derivedCategoryBMinus`,
  `derivedCategoryBBounded`: the subcategories `D_B(A)`, `D⁺_B(A)`, `D⁻_B(A)` and `Dᵇ_B(A)`.

## Main results

* `CategoryTheory.ObjectProperty.full_faithful_essImage_minus_mapDerivedCategory`: `D⁻(B)` is
  `D⁻_B(A)`.
* `DerivedCategoryB.derivedCategoryB_isTriangulated` and
  `DerivedCategoryB.derivedCategoryB_isStableUnderRetracts`: `D_B(A)` is a saturated triangulated
  subcategory; the statements for the bounded versions follow it.

## References

* [Stacks project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
* [Stacks project, Tag 0FCL](https://stacks.math.columbia.edu/tag/0FCL)
-/

universe w w' v v' u u'

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory.ObjectProperty

open _root_.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
  [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι]

omit [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι]
  [PreservesFiniteColimits P.ι] in
/-- A bounded above complex of `A` whose cohomology objects lie in `P` receives a
quasi-isomorphism from a bounded above complex of `P.FullSubcategory`. -/
private lemma exists_quasiIso_map
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f))
    (X : CochainComplex A ℤ) (a : ℤ) [X.IsStrictlyLE a] (hX : ∀ i, P (X.homology i)) :
    ∃ (K : CochainComplex P.FullSubcategory ℤ) (_ : K.IsStrictlyLE a)
      (f : (P.ι.mapHomologicalComplex (.up ℤ)).obj K ⟶ X), QuasiIso f := by
  obtain ⟨Y, hY, f, hf, hPY⟩ :=
    DCAG.Homology.BoundedAboveResolution.exists_quasiIso_isStrictlyLE_of_coversEpis P P X
      (fun V W f hf hW ↦ by
        obtain ⟨V', g, hV', hg⟩ := hP f hf hW
        exact ⟨V', g, hV', hV', hg⟩)
      P.prop_zero (fun _ _ h₁ h₂ ↦ P.prop_biprod h₁ h₂) (fun _ _ e _ ↦ P.prop_of_iso (asIso e)) a hX
  let K : CochainComplex P.FullSubcategory ℤ :=
    { X := fun i ↦ ⟨Y.X i, hPY i⟩
      d := fun i j ↦ homMk (Y.d i j)
      shape := fun i j h ↦ by ext; exact Y.shape i j h
      d_comp_d' := fun i j k _ _ ↦ by ext; simp }
  exact ⟨K, (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff K P.ι a).1 hY, f, hf⟩

/-- A complex of `A` with a quasi-isomorphism to a bounded above complex of `P.FullSubcategory`
receives a quasi-isomorphism from such a complex; the composite is the image of a
quasi-isomorphism of complexes of `P.FullSubcategory`. -/
private lemma exists_quasiIso_map_comp
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f))
    {Z : CochainComplex A ℤ} {K : CochainComplex P.FullSubcategory ℤ} (n : ℤ) [K.IsStrictlyLE n]
    (t : Z ⟶ (P.ι.mapHomologicalComplex (.up ℤ)).obj K) (ht : QuasiIso t) :
    ∃ (K' : CochainComplex P.FullSubcategory ℤ)
      (f : (P.ι.mapHomologicalComplex (.up ℤ)).obj K' ⟶ Z) (u : K' ⟶ K),
      QuasiIso f ∧ QuasiIso u ∧ (P.ι.mapHomologicalComplex (.up ℤ)).map u = f ≫ t := by
  have hK := (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff K P.ι n).2 inferInstance
  have hZ : CochainComplex.IsLE Z n := (CochainComplex.isLE_iff Z n).2 fun i hi ↦
    (Z.exactAt_iff_isZero_homology i).2 <| (CochainComplex.isZero_of_isLE _ n i hi).of_iso
      (asIso (HomologicalComplex.homologyMap t i))
  obtain ⟨K', _, f, hf⟩ := exists_quasiIso_map P hP (CochainComplex.truncLE Z n) n fun i ↦
    P.prop_of_iso (((P.ι.mapHomologicalComplexHomologyIso (.up ℤ) i).app K).symm ≪≫
      (asIso (HomologicalComplex.homologyMap (CochainComplex.ιTruncLE Z n ≫ t) i)).symm)
      (K.homology i).property
  obtain ⟨u, hu⟩ := (P.ι.mapHomologicalComplex (.up ℤ)).map_surjective
    ((f ≫ CochainComplex.ιTruncLE Z n) ≫ t)
  refine ⟨K', f ≫ CochainComplex.ιTruncLE Z n, u, inferInstance, ?_, hu⟩
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology u P.ι, hu]
  infer_instance

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} P.FullSubcategory]

omit [P.IsSerreClass] [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι]
  [PreservesFiniteColimits P.ι] [HasDerivedCategory.{w'} P.FullSubcategory] in
/-- A morphism of complexes which vanishes in the derived category is null-homotopic after
composition with a quasi-isomorphism. -/
private lemma exists_quasiIso_quotient_map_eq_zero {K L : CochainComplex A ℤ} (g : K ⟶ L)
    (hg : Q.map g = 0) : ∃ (Z : CochainComplex A ℤ) (s : Z ⟶ K), QuasiIso s ∧
      (HomotopyCategory.quotient A (.up ℤ)).map (s ≫ g) = 0 := by
  have h : Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map g) = Qh.map 0 := by
    rw [← cancel_mono ((quotientCompQhIso A).hom.app L), quotientCompQhIso_hom_naturality, hg,
      Functor.map_zero, comp_zero, zero_comp]
  obtain ⟨Z, s, hs, h⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso A (.up ℤ)) _ _).1 h
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
  exact ⟨Z, s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs,
    by rw [Functor.map_comp, h, comp_zero]⟩

omit [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι] [HasDerivedCategory.{w} A] in
/-- A morphism of complexes of `P.FullSubcategory` which is null-homotopic in `A` vanishes in the
derived category. -/
private lemma Q_map_eq_zero_of_quotient_map_eq_zero {K L : CochainComplex P.FullSubcategory ℤ}
    (g : K ⟶ L) (hg : (HomotopyCategory.quotient A (.up ℤ)).map
      ((P.ι.mapHomologicalComplex (.up ℤ)).map g) = 0) : Q.map g = 0 := by
  have h : (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).map g = 0 := by
    apply (P.ι.mapHomotopyCategory (.up ℤ)).map_injective
    rw [Functor.map_zero, ← cancel_mono ((P.ι.mapHomotopyCategoryFactors (.up ℤ)).hom.app L)]
    exact ((P.ι.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality g).trans
      ((congrArg (_ ≫ ·) hg).trans (comp_zero.trans zero_comp.symm))
  rw [← cancel_epi ((quotientCompQhIso _).hom.app K), ← quotientCompQhIso_hom_naturality, h,
    Functor.map_zero, zero_comp, comp_zero]

/-- A morphism of complexes of `P.FullSubcategory` with bounded above source vanishes in the
derived category if it vanishes in `D(A)`. -/
private lemma Q_map_eq_zero_of_map_eq_zero
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f))
    {K L : CochainComplex P.FullSubcategory ℤ} (n : ℤ) [K.IsStrictlyLE n] (g : K ⟶ L)
    (hg : P.ι.mapDerivedCategory.map (Q.map g) = 0) : Q.map g = 0 := by
  have hg' : Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g) = 0 := by
    rw [← cancel_epi (P.ι.mapDerivedCategoryFactors.hom.app K), comp_zero]
    exact (P.ι.mapDerivedCategoryFactors.hom.naturality g).symm.trans (by simp [hg])
  obtain ⟨Z, s, hs, h⟩ := exists_quasiIso_quotient_map_eq_zero _ hg'
  obtain ⟨K', f, u, _, hu', hu⟩ := exists_quasiIso_map_comp P hP n s hs
  have : IsIso (Q.map u) := (isIso_Q_map_iff_quasiIso _ _).2 hu'
  rw [← cancel_epi (Q.map u), ← Functor.map_comp, comp_zero]
  refine Q_map_eq_zero_of_quotient_map_eq_zero P _ ?_
  rw [Functor.map_comp, hu, Category.assoc, Functor.map_comp, h, comp_zero]

/-- The functor `D⁻(P.FullSubcategory) ⥤ D(A)` is faithful. -/
private lemma faithful_minus_mapDerivedCategory
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f)) :
    (Minus.ι ⋙ P.ι.mapDerivedCategory).Faithful where
  map_injective {X Y φ ψ} h := by
    obtain ⟨n, hn⟩ := X.2
    obtain ⟨K, _, ⟨e⟩⟩ := X.1.exists_iso_Q_obj_of_isLE n
    let e' := Q.objObjPreimageIso Y.1
    obtain ⟨K', _, s, hs, g, hg⟩ :=
      right_fac_of_isStrictlyLE (e.inv ≫ (Minus.ι.map φ - Minus.ι.map ψ) ≫ e'.inv) n
    have h0 : P.ι.mapDerivedCategory.map (Minus.ι.map φ - Minus.ι.map ψ) = 0 :=
      (Functor.map_sub _).trans (sub_eq_zero.2 h)
    have hg0 : Q.map g = 0 := by
      refine Q_map_eq_zero_of_map_eq_zero P hP n g ?_
      rw [← (IsIso.eq_inv_comp (Q.map s)).1 hg, Functor.map_comp, Functor.map_comp,
        Functor.map_comp, h0, zero_comp, comp_zero, comp_zero]
    rw [hg0, comp_zero, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero,
      Preadditive.IsIso.comp_left_eq_zero, sub_eq_zero] at hg
    exact Minus.ι.map_injective hg

/-- Every morphism in `D(A)` between complexes of `P.FullSubcategory`, the first bounded above,
comes from `D(P.FullSubcategory)`. -/
private lemma exists_map_eq
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f))
    {K L : CochainComplex P.FullSubcategory ℤ} (n : ℤ) [K.IsStrictlyLE n]
    (φ : P.ι.mapDerivedCategory.obj (Q.obj K) ⟶ P.ι.mapDerivedCategory.obj (Q.obj L)) :
    ∃ θ : Q.obj K ⟶ Q.obj L, P.ι.mapDerivedCategory.map θ = φ := by
  let e := P.ι.mapDerivedCategoryFactors
  obtain ⟨Z, t, ht, k, hφ⟩ := right_fac (e.inv.app K ≫ φ ≫ e.hom.app L)
  obtain ⟨K', f, u, _, hu', hu⟩ :=
    exists_quasiIso_map_comp P hP n t ((isIso_Q_map_iff_quasiIso _ t).1 ht)
  obtain ⟨v, hv⟩ := (P.ι.mapHomologicalComplex (.up ℤ)).map_surjective (f ≫ k)
  have : IsIso (Q.map u) := (isIso_Q_map_iff_quasiIso _ _).2 hu'
  refine ⟨inv (Q.map u) ≫ Q.map v, ?_⟩
  have h₁ : P.ι.mapDerivedCategory.map (Q.map u) ≫ e.hom.app K = e.hom.app K' ≫ Q.map (f ≫ t) :=
    (e.hom.naturality u).trans (by rw [Functor.comp_map, hu])
  have h₂ : P.ι.mapDerivedCategory.map (Q.map v) ≫ e.hom.app L = e.hom.app K' ≫ Q.map (f ≫ k) :=
    (e.hom.naturality v).trans (by rw [Functor.comp_map, hv])
  have h₃ : φ ≫ e.hom.app L = e.hom.app K ≫ inv (Q.map t) ≫ Q.map k := by
    rw [← hφ, Iso.hom_inv_id_app_assoc]
  rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq, ← cancel_mono (e.hom.app L), h₂,
    Category.assoc, h₃, reassoc_of% h₁, Functor.map_comp, Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- The functor `D⁻(P.FullSubcategory) ⥤ D(A)` is full. -/
private lemma full_minus_mapDerivedCategory
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f)) :
    (Minus.ι ⋙ P.ι.mapDerivedCategory).Full where
  map_surjective {X Y} ψ := by
    obtain ⟨n, hn⟩ := X.2
    obtain ⟨K, _, ⟨e⟩⟩ := X.1.exists_iso_Q_obj_of_isLE n
    let e' := Q.objObjPreimageIso Y.1
    obtain ⟨θ, hθ⟩ := exists_map_eq P hP n
      (P.ι.mapDerivedCategory.map e.inv ≫ ψ ≫ P.ι.mapDerivedCategory.map e'.inv)
    refine ⟨Minus.ι.preimage (e.hom ≫ θ ≫ e'.hom), ?_⟩
    rw [Functor.comp_map, Functor.map_preimage, Functor.map_comp, Functor.map_comp, hθ,
      Category.assoc, Category.assoc, Iso.inv_hom_id_map, Iso.hom_inv_id_map_assoc]
    exact Category.comp_id ψ

/-- Let `P` be a Serre class of the abelian category `A`, such that for every epimorphism
`f : X ⟶ Y` with `Y` in `P` there are an object `X'` in `P` and a morphism `g : X' ⟶ X` such that
`g ≫ f` is an epimorphism.  Then the canonical functor `D⁻(P.FullSubcategory) ⥤ D(A)` is fully
faithful, and its essential image consists of the bounded above objects whose cohomology objects
lie in `P`.

In the source `X'` is a subobject of `X`; the image of `g` is one. -/
@[stacks 0FCL]
public theorem full_faithful_essImage_minus_mapDerivedCategory
    {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    [P.IsClosedUnderFiniteProducts] [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} P.FullSubcategory]
    (hP : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), Epi f → P Y → ∃ (X' : A) (g : X' ⟶ X), P X' ∧ Epi (g ≫ f)) :
    (Minus.ι ⋙ P.ι.mapDerivedCategory).Full ∧
      (Minus.ι ⋙ P.ι.mapDerivedCategory).Faithful ∧
      ∀ X : DerivedCategory A, (Minus.ι ⋙ P.ι.mapDerivedCategory).essImage X ↔
        ((∃ n : ℤ, X.IsLE n) ∧ ∀ i : ℤ, P ((homologyFunctor A i).obj X)) := by
  refine ⟨full_minus_mapDerivedCategory P hP, faithful_minus_mapDerivedCategory P hP,
    fun X ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    obtain ⟨n, hn⟩ := Y.2
    have : Y.1.IsLE n := hn
    have := DCAG.Homology.isLE_mapDerivedCategory_obj P.ι Y.1 n
    exact ⟨⟨n, TStructure.t.isLE_of_iso (X := P.ι.mapDerivedCategory.obj Y.1) e n⟩,
      fun i ↦ P.prop_of_iso
        (((P.ι.mapDerivedCategoryHomologyIso i).app Y.1).symm ≪≫ (homologyFunctor A i).mapIso e)
        ((homologyFunctor _ i).obj Y.1).property⟩
  · rintro ⟨⟨n, hn⟩, hX⟩
    obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isLE n
    obtain ⟨K', _, f, hf⟩ := exists_quasiIso_map P hP K n fun i ↦ P.prop_of_iso
      ((homologyFunctor A i).mapIso e ≪≫ (homologyFunctorFactors A i).app K) (hX i)
    have : IsIso (Q.map f) := (isIso_Q_map_iff_quasiIso _ _).2 hf
    exact ⟨⟨Q.obj K', ⟨n, inferInstance⟩⟩,
      ⟨P.ι.mapDerivedCategoryFactors.app K' ≪≫ asIso (Q.map f) ≪≫ e.symm⟩⟩

end CategoryTheory.ObjectProperty

@[expose] public section

namespace WeakSerre

variable {A : Type*} [Category A] [Abelian A]

/-- A sequence `A₀ →(f₀) A₁ →(f₁) A₂ →(f₂) A₃ →(f₃) A₄` of length five in `A`, exact at
`A₁`, `A₂` and `A₃`. -/
structure Exact5 (A : Type*) [Category A] [Abelian A] where
  /-- The object `A₀`. -/
  obj₀ : A
  /-- The object `A₁`. -/
  obj₁ : A
  /-- The object `A₂`. -/
  obj₂ : A
  /-- The object `A₃`. -/
  obj₃ : A
  /-- The object `A₄`. -/
  obj₄ : A
  /-- The map `f₀ : A₀ ⟶ A₁`. -/
  f₀ : obj₀ ⟶ obj₁
  /-- The map `f₁ : A₁ ⟶ A₂`. -/
  f₁ : obj₁ ⟶ obj₂
  /-- The map `f₂ : A₂ ⟶ A₃`. -/
  f₂ : obj₂ ⟶ obj₃
  /-- The map `f₃ : A₃ ⟶ A₄`. -/
  f₃ : obj₃ ⟶ obj₄
  /-- The composition `f₀ ≫ f₁` vanishes. -/
  zero₀ : f₀ ≫ f₁ = 0 := by aesop_cat
  /-- The composition `f₁ ≫ f₂` vanishes. -/
  zero₁ : f₁ ≫ f₂ = 0 := by aesop_cat
  /-- The composition `f₂ ≫ f₃` vanishes. -/
  zero₂ : f₂ ≫ f₃ = 0 := by aesop_cat
  /-- Exactness at `obj₁`. -/
  exact₁ : (ShortComplex.mk f₀ f₁ zero₀).Exact
  /-- Exactness at `obj₂`. -/
  exact₂ : (ShortComplex.mk f₁ f₂ zero₁).Exact
  /-- Exactness at `obj₃`. -/
  exact₃ : (ShortComplex.mk f₂ f₃ zero₂).Exact

/-- A weak Serre subcategory of `A`: a nonempty strictly full subcategory which contains the middle
term of every exact sequence `A₀ → A₁ → A₂ → A₃ → A₄` whose other terms it contains
([Stacks, Tag 02MO]). -/
structure IsWeakSerre (B : ObjectProperty A) : Prop where
  /-- The subcategory is strictly full. -/
  isClosedUnderIsomorphisms : B.IsClosedUnderIsomorphisms
  /-- The subcategory is nonempty. -/
  nonempty : ∃ X, B X
  /-- The middle term of an exact sequence of length five lies in `B` if the others do. -/
  mem_of_exact5 : ∀ (E : Exact5 A), B E.obj₀ → B E.obj₁ → B E.obj₃ → B E.obj₄ → B E.obj₂

/-- The two definitions of a weak Serre subcategory agree. -/
theorem isWeakSerre_iff_isWeakSerreClass (B : ObjectProperty A) :
    IsWeakSerre B ↔ B.IsWeakSerreClass := by
  refine ⟨fun hB ↦ B.isWeakSerreClass_iff_prop_obj₂_of_exact.2 ⟨hB.nonempty, fun S hS ↦ ?_⟩,
    fun _ ↦ ⟨inferInstance, B.exists_prop_of_isWeakSerreClass, fun E ↦
      ObjectProperty.prop_mid_of_exact₄ B.prop_obj₂_of_exact
        E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃⟩⟩
  exact hB.mem_of_exact5
    { obj₀ := S.obj' 0, obj₁ := S.obj' 1, obj₂ := S.obj' 2, obj₃ := S.obj' 3, obj₄ := S.obj' 4
      f₀ := S.map' 0 1, f₁ := S.map' 1 2, f₂ := S.map' 2 3, f₃ := S.map' 3 4
      zero₀ := hS.toIsComplex.zero' 0 1 2
      zero₁ := hS.toIsComplex.zero' 1 2 3
      zero₂ := hS.toIsComplex.zero' 2 3 4
      exact₁ := hS.exact' 0 1 2
      exact₂ := hS.exact' 1 2 3
      exact₃ := hS.exact' 2 3 4 }

/-- A class of objects containing zero and closed under isomorphisms, kernels, cokernels and
extensions is a weak Serre subcategory. -/
theorem isWeakSerre_of_isWeakSerreClass (B : ObjectProperty A) [B.IsWeakSerreClass] :
    IsWeakSerre B :=
  (isWeakSerre_iff_isWeakSerreClass B).2 inferInstance

end WeakSerre

namespace DerivedCategoryB

open WeakSerre DerivedCategory

variable {A : Type*} [Category A] [Abelian A]

/-- A zero object of `A` lies in any weak Serre subcategory. -/
theorem zero_mem_of_isWeakSerre (B : ObjectProperty A) (hB : IsWeakSerre B)
    (O : A) (hO : IsZero O) : B O :=
  have := (isWeakSerre_iff_isWeakSerreClass B).1 hB
  B.prop_of_isZero hO

/-- A weak Serre subcategory is closed under retracts. -/
theorem retract_mem_of_isWeakSerre (B : ObjectProperty A) (hB : IsWeakSerre B)
    {X Y : A} (h : Retract X Y) (hY : B Y) : B X := by
  have := (isWeakSerre_iff_isWeakSerreClass B).1 hB
  have hz : h.i ≫ (𝟙 Y - h.r ≫ h.i) = 0 := by simp [Preadditive.comp_sub]
  have hk : IsLimit (KernelFork.ofι h.i hz) := KernelFork.IsLimit.ofι' _ _ fun k hk ↦
    ⟨k ≫ h.r, (sub_eq_zero.1 (by simpa [Preadditive.comp_sub] using hk)).symm⟩
  exact B.prop_of_isLimit_kernelFork hk hY hY

variable [HasDerivedCategory A]

/-- The subcategory `D_B(A)` of `D(A)`: the objects whose cohomology objects lie in `B`. -/
@[stacks 06UP, sga "5 I App.1.2", sga "6 IV 1.6"]
def derivedCategoryB (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X ↦ ∀ n : ℤ, B ((homologyFunctor A n).obj X)

/-- `X` is cohomologically bounded below: `Hⁿ(X) = 0` for `n ≪ 0`. -/
@[sga "4 Vbis 2.4.1", sga "4½ Etat_0 1.2.3", sga "4½ Etat_0 3.1.3"]
def IsBoundedBelow (X : DerivedCategory A) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → IsZero ((homologyFunctor A n).obj X)

/-- `X` is cohomologically bounded above: `Hⁿ(X) = 0` for `n ≫ 0`. -/
@[sga "4½ Etat_0 1.2.3", sga "4½ Etat_0 3.1.3", sga "4½ Rapport 4.1"]
def IsBoundedAbove (X : DerivedCategory A) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n₀ < n → IsZero ((homologyFunctor A n).obj X)

/-- `X` is cohomologically bounded: `Hⁿ(X) = 0` for `|n| ≫ 0`. -/
@[sga "4½ Etat_0 1.2.3", sga "4½ Etat_0 3.1.3", sga "4½ Rapport 4.1"]
def IsBounded (X : DerivedCategory A) : Prop :=
  IsBoundedBelow X ∧ IsBoundedAbove X

/-- `D⁺_B(A)`, the intersection of `D⁺(A)` and `D_B(A)`. -/
@[sga "4 Vbis 2.4.1"]
def derivedCategoryBPlus (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X ↦ IsBoundedBelow X ∧ derivedCategoryB B X

/-- `D⁻_B(A)`, the intersection of `D⁻(A)` and `D_B(A)`. -/
def derivedCategoryBMinus (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X ↦ IsBoundedAbove X ∧ derivedCategoryB B X

/-- `Dᵇ_B(A)`, the intersection of `Dᵇ(A)` and `D_B(A)`. -/
@[sga "6 IV 1.6"]
def derivedCategoryBBounded (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun X ↦ IsBounded X ∧ derivedCategoryB B X

/-! ### Boundedness -/

/-- `X` is cohomologically bounded below if and only if it is `≥ n` for some `n`. -/
theorem isBoundedBelow_iff_exists_isGE (X : DerivedCategory A) :
    IsBoundedBelow X ↔ ∃ n : ℤ, X.IsGE n :=
  exists_congr fun n ↦ (isGE_iff X n).symm

/-- `X` is cohomologically bounded above if and only if it is `≤ n` for some `n`. -/
theorem isBoundedAbove_iff_exists_isLE (X : DerivedCategory A) :
    IsBoundedAbove X ↔ ∃ n : ℤ, X.IsLE n :=
  exists_congr fun n ↦ (isLE_iff X n).symm

private theorem isBoundedBelow_iff (X : DerivedCategory A) :
    IsBoundedBelow X ↔ TStructure.t.plus X :=
  isBoundedBelow_iff_exists_isGE X

private theorem isBoundedAbove_iff (X : DerivedCategory A) :
    IsBoundedAbove X ↔ TStructure.t.minus X :=
  isBoundedAbove_iff_exists_isLE X

private theorem isBounded_iff (X : DerivedCategory A) :
    IsBounded X ↔ TStructure.t.bounded X :=
  and_congr (isBoundedBelow_iff X) (isBoundedAbove_iff X)

/-- `IsBoundedBelow` is invariant under isomorphisms. -/
theorem isBoundedBelow_of_iso {X Y : DerivedCategory A} (e : X ≅ Y) (hX : IsBoundedBelow X) :
    IsBoundedBelow Y :=
  (isBoundedBelow_iff Y).2 (ObjectProperty.prop_of_iso _ e ((isBoundedBelow_iff X).1 hX))

/-- `IsBoundedAbove` is invariant under isomorphisms. -/
theorem isBoundedAbove_of_iso {X Y : DerivedCategory A} (e : X ≅ Y) (hX : IsBoundedAbove X) :
    IsBoundedAbove Y :=
  (isBoundedAbove_iff Y).2 (ObjectProperty.prop_of_iso _ e ((isBoundedAbove_iff X).1 hX))

/-- `IsBounded` is invariant under isomorphisms. -/
theorem isBounded_of_iso {X Y : DerivedCategory A} (e : X ≅ Y) (hX : IsBounded X) : IsBounded Y :=
  ⟨isBoundedBelow_of_iso e hX.1, isBoundedAbove_of_iso e hX.2⟩

/-- A zero object is bounded below. -/
theorem isBoundedBelow_of_isZero {X : DerivedCategory A} (hX : IsZero X) : IsBoundedBelow X :=
  ⟨0, fun n _ ↦ (homologyFunctor A n).map_isZero hX⟩

/-- A zero object is bounded above. -/
theorem isBoundedAbove_of_isZero {X : DerivedCategory A} (hX : IsZero X) : IsBoundedAbove X :=
  ⟨0, fun n _ ↦ (homologyFunctor A n).map_isZero hX⟩

/-- A zero object is bounded. -/
theorem isBounded_of_isZero {X : DerivedCategory A} (hX : IsZero X) : IsBounded X :=
  ⟨isBoundedBelow_of_isZero hX, isBoundedAbove_of_isZero hX⟩

/-- `X⟦a⟧` is bounded below if `X` is. -/
theorem isBoundedBelow_shift (a : ℤ) {X : DerivedCategory A} (hX : IsBoundedBelow X) :
    IsBoundedBelow ((shiftFunctor (DerivedCategory A) a).obj X) :=
  (isBoundedBelow_iff _).2 (ObjectProperty.le_shift _ a _ ((isBoundedBelow_iff X).1 hX))

/-- `X⟦a⟧` is bounded above if `X` is. -/
theorem isBoundedAbove_shift (a : ℤ) {X : DerivedCategory A} (hX : IsBoundedAbove X) :
    IsBoundedAbove ((shiftFunctor (DerivedCategory A) a).obj X) :=
  (isBoundedAbove_iff _).2 (ObjectProperty.le_shift _ a _ ((isBoundedAbove_iff X).1 hX))

/-- In a distinguished triangle whose first and third objects are bounded below, so is the
second. -/
theorem isBoundedBelow_mem_obj₂_of_distinguished (T : Triangle (DerivedCategory A))
    (hT : T ∈ distinguishedTriangles) (h₁ : IsBoundedBelow T.obj₁) (h₃ : IsBoundedBelow T.obj₃) :
    IsBoundedBelow T.obj₂ :=
  (isBoundedBelow_iff _).2 (ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT
    ((isBoundedBelow_iff _).1 h₁) ((isBoundedBelow_iff _).1 h₃))

/-- In a distinguished triangle whose first and third objects are bounded, so is the second. -/
theorem isBounded_mem_obj₂_of_distinguished (T : Triangle (DerivedCategory A))
    (hT : T ∈ distinguishedTriangles) (h₁ : IsBounded T.obj₁) (h₃ : IsBounded T.obj₃) :
    IsBounded T.obj₂ :=
  (isBounded_iff _).2 (ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT
    ((isBounded_iff _).1 h₁) ((isBounded_iff _).1 h₃))

/-! ### The subcategory of all objects with cohomology in `B` -/

/-- `D_B(A)` is closed under isomorphisms. -/
theorem derivedCategoryB_isClosedUnderIsomorphisms (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsClosedUnderIsomorphisms where
  of_iso e hX n := hB.isClosedUnderIsomorphisms.of_iso ((homologyFunctor A n).mapIso e) (hX n)

/-- In a distinguished triangle whose first and third objects lie in `D_B(A)`, so does the
second. -/
theorem derivedCategoryB_mem_obj₂_of_distinguished (B : ObjectProperty A)
    (hB : IsWeakSerre B) (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    (h₁ : derivedCategoryB B T.obj₁) (h₃ : derivedCategoryB B T.obj₃) :
    derivedCategoryB B T.obj₂ := by
  intro n
  let F := homologyFunctor A 0
  refine hB.mem_of_exact5
    { obj₀ := (F.shift (n - 1)).obj T.obj₃
      obj₁ := (F.shift n).obj T.obj₁
      obj₂ := (F.shift n).obj T.obj₂
      obj₃ := (F.shift n).obj T.obj₃
      obj₄ := (F.shift (n + 1)).obj T.obj₁
      f₀ := F.homologySequenceδ T (n - 1) n (by lia)
      f₁ := (F.shift n).map T.mor₁
      f₂ := (F.shift n).map T.mor₂
      f₃ := F.homologySequenceδ T n (n + 1) (by lia)
      zero₀ := F.homologySequenceδ_comp T hT (n - 1) n (by lia)
      zero₁ := by
        rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
      zero₂ := F.comp_homologySequenceδ T hT n (n + 1) (by lia)
      exact₁ := F.homologySequence_exact₁ T hT (n - 1) n (by lia)
      exact₂ := F.homologySequence_exact₂ T hT n
      exact₃ := F.homologySequence_exact₃ T hT n (n + 1) (by lia) }
    (h₃ (n - 1)) (h₁ n) (h₃ n) (h₁ (n + 1))

/-- An object of `B`, placed in degree `q`, lies in `D_B(A)`. -/
theorem derivedCategoryB_singleFunctor_obj (B : ObjectProperty A) (hB : IsWeakSerre B) (q : ℤ)
    {M : A} (hM : B M) : derivedCategoryB B ((singleFunctor A q).obj M) := by
  intro n
  rcases lt_trichotomy n q with h | rfl | h
  · exact zero_mem_of_isWeakSerre B hB _ (isZero_of_isGE _ q n h)
  · exact hB.isClosedUnderIsomorphisms.of_iso
      ((singleFunctorCompHomologyFunctorIso A n).app M).symm hM
  · exact zero_mem_of_isWeakSerre B hB _ (isZero_of_isLE _ q n h)

/-- `D_B(A)` contains `X⟦a⟧` if it contains `X`. -/
theorem derivedCategoryB_shift_mem (B : ObjectProperty A) (hB : IsWeakSerre B) (a : ℤ)
    {X : DerivedCategory A} (hX : derivedCategoryB B X) :
    derivedCategoryB B ((shiftFunctor (DerivedCategory A) a).obj X) := fun n ↦
  hB.isClosedUnderIsomorphisms.of_iso
    (((homologyFunctor A 0).shiftIso a n (a + n) rfl).app X).symm (hX (a + n))

/-- `D_B(A)` is stable under the shift. -/
theorem derivedCategoryB_isStableUnderShift (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun _ ↦ derivedCategoryB_shift_mem B hB a⟩

/-- For a weak Serre subcategory `B` of `A`, `D_B(A)` is a triangulated subcategory of `D(A)`. -/
@[stacks 06UQ, sga "6 IV 1.6"]
theorem derivedCategoryB_isTriangulated (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsTriangulated :=
  have := derivedCategoryB_isStableUnderShift B hB
  have := derivedCategoryB_isClosedUnderIsomorphisms B hB
  { exists_zero := ⟨0, isZero_zero _, fun n ↦
      zero_mem_of_isWeakSerre B hB _ ((homologyFunctor A n).map_isZero (isZero_zero _))⟩
    toIsTriangulatedClosed₂ := .mk' (derivedCategoryB_mem_obj₂_of_distinguished B hB) }

/-- `D_B(A)` is closed under retracts. -/
@[stacks 06UQ "saturated"]
theorem derivedCategoryB_isStableUnderRetracts (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryB B).IsStableUnderRetracts where
  of_retract r hY n := retract_mem_of_isWeakSerre B hB (r.map (homologyFunctor A n)) (hY n)

/-! ### The bounded versions -/

/-- `D⁺_B(A)` is an intersection of two triangulated subcategories. -/
private theorem derivedCategoryBPlus_eq (B : ObjectProperty A) :
    derivedCategoryBPlus B = TStructure.t.plus ⊓ derivedCategoryB B :=
  funext fun X ↦ propext (and_congr (isBoundedBelow_iff X) Iff.rfl)

/-- `D⁺_B(A)` is closed under isomorphisms. -/
theorem derivedCategoryBPlus_isClosedUnderIsomorphisms (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsClosedUnderIsomorphisms := by
  have := derivedCategoryB_isClosedUnderIsomorphisms B hB
  rw [derivedCategoryBPlus_eq]
  infer_instance

/-- `D⁺_B(A)` is stable under the shift. -/
theorem derivedCategoryBPlus_isStableUnderShift (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsStableUnderShift ℤ := by
  have := derivedCategoryB_isStableUnderShift B hB
  rw [derivedCategoryBPlus_eq]
  infer_instance

/-- For a weak Serre subcategory `B` of `A`, `D⁺_B(A)` is a triangulated subcategory of `D(A)`. -/
theorem derivedCategoryBPlus_isTriangulated (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBPlus B).IsTriangulated := by
  have := derivedCategoryB_isTriangulated B hB
  rw [derivedCategoryBPlus_eq]
  infer_instance

/-- `D⁻_B(A)` is an intersection of two triangulated subcategories. -/
private theorem derivedCategoryBMinus_eq (B : ObjectProperty A) :
    derivedCategoryBMinus B = TStructure.t.minus ⊓ derivedCategoryB B :=
  funext fun X ↦ propext (and_congr (isBoundedAbove_iff X) Iff.rfl)

/-- `D⁻_B(A)` is closed under isomorphisms. -/
theorem derivedCategoryBMinus_isClosedUnderIsomorphisms (B : ObjectProperty A)
    (hB : IsWeakSerre B) : (derivedCategoryBMinus B).IsClosedUnderIsomorphisms := by
  have := derivedCategoryB_isClosedUnderIsomorphisms B hB
  rw [derivedCategoryBMinus_eq]
  infer_instance

/-- For a weak Serre subcategory `B` of `A`, `D⁻_B(A)` is a triangulated subcategory of `D(A)`. -/
theorem derivedCategoryBMinus_isTriangulated (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBMinus B).IsTriangulated := by
  have := derivedCategoryB_isTriangulated B hB
  rw [derivedCategoryBMinus_eq]
  infer_instance

/-- `Dᵇ_B(A)` is an intersection of two triangulated subcategories. -/
private theorem derivedCategoryBBounded_eq (B : ObjectProperty A) :
    derivedCategoryBBounded B = TStructure.t.bounded ⊓ derivedCategoryB B :=
  funext fun X ↦ propext (and_congr (isBounded_iff X) Iff.rfl)

/-- `Dᵇ_B(A)` is closed under isomorphisms. -/
theorem derivedCategoryBBounded_isClosedUnderIsomorphisms (B : ObjectProperty A)
    (hB : IsWeakSerre B) : (derivedCategoryBBounded B).IsClosedUnderIsomorphisms := by
  have := derivedCategoryB_isClosedUnderIsomorphisms B hB
  rw [derivedCategoryBBounded_eq]
  infer_instance

/-- `Dᵇ_B(A)` is stable under the shift. -/
theorem derivedCategoryBBounded_isStableUnderShift (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBBounded B).IsStableUnderShift ℤ := by
  have := derivedCategoryB_isStableUnderShift B hB
  rw [derivedCategoryBBounded_eq]
  infer_instance

/-- For a weak Serre subcategory `B` of `A`, `Dᵇ_B(A)` is a triangulated subcategory of `D(A)`. -/
theorem derivedCategoryBBounded_isTriangulated (B : ObjectProperty A) (hB : IsWeakSerre B) :
    (derivedCategoryBBounded B).IsTriangulated := by
  have := derivedCategoryB_isTriangulated B hB
  rw [derivedCategoryBBounded_eq]
  infer_instance

/-- `Dᵇ_B(A)` is closed under retracts. -/
@[stacks 06UQ "saturated, bounded version"]
theorem derivedCategoryBBounded_isStableUnderRetracts (B : ObjectProperty A)
    (hB : IsWeakSerre B) : (derivedCategoryBBounded B).IsStableUnderRetracts where
  of_retract r := by
    rintro ⟨⟨⟨a, ha⟩, b, hb⟩, hY⟩
    have hr n := r.map (homologyFunctor A n)
    exact ⟨⟨⟨a, fun n hn ↦ (IsZero.iff_id_eq_zero _).2
        (by rw [← (hr n).retract, (ha n hn).eq_zero_of_tgt (hr n).i, zero_comp])⟩,
      b, fun n hn ↦ (IsZero.iff_id_eq_zero _).2
        (by rw [← (hr n).retract, (hb n hn).eq_zero_of_tgt (hr n).i, zero_comp])⟩,
      (derivedCategoryB_isStableUnderRetracts B hB).of_retract r hY⟩

end DerivedCategoryB

end
