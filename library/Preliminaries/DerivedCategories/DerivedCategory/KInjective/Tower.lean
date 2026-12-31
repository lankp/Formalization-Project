/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationTowerConvergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.Limits.InverseSystemProjection
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
public import Preliminaries.DerivedCategories.Embedding.ExtendMap

/-!
# Inverse systems of K-injective complexes

Let `A` be an abelian category with enough injectives and `F` an additive functor on `A`.

## Main results

* `DCAG.KInjectiveTower.exists_isKInjective_tower`: an inverse system of bounded below objects of
  `D(A)` is the image of an inverse system of K-injective complexes in `K(A)`.
* `DCAG.KInjectiveTower.exists_distTriang_homotopySequence`: every derived limit in `D(A)` of such a
  system is the image of a derived limit in `K(A)`.
* `DCAG.KInjectiveTower.isIso_homology_map_of_truncGETower`: for the truncations `τ_{≥ -n} E`, the
  transition maps are isomorphisms on the cohomology of `F` in the degrees in which the derived
  functors of `F` vanish on `H^{-n-1}(E)`.
* `DCAG.KInjectiveTower.mono_homology_map_comp_π`: then the projection of the derived limit to a
  term of the system is injective on this cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.KInjectiveTower

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B] [Abelian B]

/-- Two K-injective complexes that are isomorphic in `D(A)` are so in `K(A)`. -/
theorem nonempty_iso_of_iso_Qh (K L : CochainComplex A ℤ) [K.IsKInjective] [L.IsKInjective]
    (e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)) :
    Nonempty ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ≅
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L) := by
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ L).surjective e.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ K).surjective e.inv
  exact ⟨f, g, (CochainComplex.IsKInjective.Qh_map_bijective _ K).injective (by simp [hf, hg]),
    (CochainComplex.IsKInjective.Qh_map_bijective _ L).injective (by simp [hf, hg])⟩

section Homology

variable [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

/-- Let `K` be a K-injective complex isomorphic in `D(A)` to an object `M` placed in degree `a`.
Then `H^r(F(K))` is `Rⁿ F(M)`, where `r = a + n`. -/
theorem nonempty_homology_iso_rightDerived (K : CochainComplex A ℤ) [K.IsKInjective] (M : A)
    (a r : ℤ) (n : ℕ) (hr : a + n = r)
    (e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≅
      (DerivedCategory.singleFunctor A a).obj M) :
    Nonempty ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≅ (F.rightDerived n).obj M) := by
  let R := injectiveResolution M
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let e₀ : (DerivedCategory.singleFunctor A 0).obj M ≅
      DerivedCategory.Qh.obj (q.obj R.cochainComplex) :=
    (DerivedCategory.singleFunctorIsoCompQ A 0).app M ≪≫ asIso (DerivedCategory.Q.map R.ι') ≪≫
      ((DerivedCategory.quotientCompQhIso A).app _).symm
  let e₁ : (DerivedCategory.singleFunctor A a).obj M ≅
      DerivedCategory.Qh.obj (q.obj (R.cochainComplex⟦-a⟧)) :=
    ((DerivedCategory.singleFunctors A).shiftIso (-a) a 0 (by lia)).symm.app M ≪≫
      (shiftFunctor _ (-a)).mapIso e₀ ≪≫ (DerivedCategory.Qh.commShiftIso (-a)).symm.app _ ≪≫
      DerivedCategory.Qh.mapIso ((q.commShiftIso (-a)).symm.app _)
  have : R.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  obtain ⟨f⟩ := nonempty_iso_of_iso_Qh K (R.cochainComplex⟦-a⟧) (e ≪≫ e₁)
  let H := HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ)
  let FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
  exact ⟨(FH ⋙ H r).mapIso (f ≪≫ (q.commShiftIso (-a)).app _) ≪≫
    (H r).mapIso ((FH.commShiftIso (-a)).app _) ≪≫
    ((H 0).shiftIso (-a) r n (by lia)).app _ ≪≫
    (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) n).app _ ≪≫
    (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) n).mapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso F R.cocomplex
        ComplexShape.embeddingUpNat).symm ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl) ≪≫ (R.isoRightDerivedObj F n).symm⟩

/-- Let `g : K ⟶ L` be a map of K-injective complexes whose fibre in `D(A)` is an object `M` placed
in degree `a`, and `r = a + n`.  If `Rⁿ F(M)` and `Rⁿ⁺¹ F(M)` vanish, then `H^r(F(g))` is an
isomorphism. -/
theorem isIso_homology_map_of_distTriang {K L : CochainComplex A ℤ} [K.IsKInjective]
    [L.IsKInjective] (g : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)
    (M : A) (a r : ℤ) (n : ℕ) (hr : a + n = r)
    {f : (DerivedCategory.singleFunctor A a).obj M ⟶ DerivedCategory.Qh.obj _}
    {δ : DerivedCategory.Qh.obj _ ⟶ ((DerivedCategory.singleFunctor A a).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f (DerivedCategory.Qh.map g) δ ∈ distTriang _)
    (h₀ : IsZero ((F.rightDerived n).obj M)) (h₁ : IsZero ((F.rightDerived (n + 1)).obj M)) :
    IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r).map g) := by
  obtain ⟨X, i, d, hX⟩ := distinguished_cocone_triangle₁ g
  obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have : CochainComplex.IsKInjective X :=
    (CochainComplex.isKInjective_two_out_of_three_of_distTriang i g d hX).1 ‹_› ‹_›
  obtain ⟨φ, hφ, hφ'⟩ := complete_distinguished_triangle_morphism₁ _ _
    (DerivedCategory.Qh.map_distinguished _ hX) hT (𝟙 _) (𝟙 _) (by simp)
  have : IsIso φ := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ φ (𝟙 _) (𝟙 _) hφ (by simp) hφ')
    (DerivedCategory.Qh.map_distinguished _ hX) hT (IsIso.id _) (IsIso.id _)
  obtain ⟨e₀⟩ := nonempty_homology_iso_rightDerived F X M a r n hr (asIso φ)
  obtain ⟨e₁⟩ := nonempty_homology_iso_rightDerived F X M a (r + 1) (n + 1) (by lia) (asIso φ)
  let H := HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) 0
  let FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
  have hFX := FH.map_distinguished _ hX
  have : Mono ((H.shift r).map (FH.map g)) :=
    (H.homologySequence_mono_shift_map_mor₂_iff _ hFX r).2 ((h₀.of_iso e₀).eq_of_src _ _)
  have : Epi ((H.shift r).map (FH.map g)) :=
    (H.homologySequence_epi_shift_map_mor₂_iff _ hFX r (r + 1) rfl).2
      ((h₁.of_iso e₁).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((H.shift r).map (FH.map g))

end Homology

section Tower

/-- The sequence of objects of `K(A)` that a sequence of complexes gives. -/
abbrev homotopySequence (J : ℕ → CochainComplex A ℤ) (n : ℕ) :
    HomotopyCategory A (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (J n)

/-- Let `T` be an inverse system in `D(A)` of objects that are bounded below.  If `A` has enough
injectives, then `T` is the image of an inverse system in `K(A)` of K-injective complexes. -/
theorem exists_isKInjective_tower [EnoughInjectives A] (T : ℕᵒᵖ ⥤ DerivedCategory A)
    (hT : ∀ n : ℕ, ∃ a : ℤ, (T.obj ⟨n⟩).IsGE a) :
    ∃ (J : ℕ → CochainComplex A ℤ) (t : ∀ n, homotopySequence J (n + 1) ⟶ homotopySequence J n)
      (e : ∀ n, DerivedCategory.Qh.obj (homotopySequence J n) ≅ T.obj ⟨n⟩),
      (∀ n, (J n).IsKInjective) ∧ ∀ n, DerivedCategory.Qh.map (t n) ≫ (e n).hom =
        (e (n + 1)).hom ≫ T.map (homOfLE (Nat.le_succ n)).op := by
  have h (n : ℕ) : ∃ J : CochainComplex A ℤ, J.IsKInjective ∧ Nonempty (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj J) ≅ T.obj ⟨n⟩) := by
    obtain ⟨a, _⟩ := hT n
    obtain ⟨K, _, ⟨e⟩⟩ := (T.obj ⟨n⟩).exists_iso_Q_obj_of_isGE a
    obtain ⟨J, i, _, _, _⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K a
    exact ⟨J, CochainComplex.isKInjective_of_injective J a,
      ⟨(DerivedCategory.quotientCompQhIso A).app J ≪≫ (asIso (DerivedCategory.Q.map i)).symm ≪≫
        e.symm⟩⟩
  choose J hJ e using h
  choose t ht using fun n ↦ (CochainComplex.IsKInjective.Qh_map_bijective _ (J n)).surjective
    ((e (n + 1)).some.hom ≫ T.map (homOfLE (Nat.le_succ n)).op ≫ (e n).some.inv)
  exact ⟨J, t, fun n ↦ (e n).some, hJ, fun n ↦ by simp [ht]⟩

variable [HasProductsOfShape ℕ A] (J : ℕ → CochainComplex A ℤ)

omit [HasDerivedCategory A] in
/-- A sequence of complexes has a product in `K(A)`. -/
instance hasProduct_homotopySequence : HasProduct (homotopySequence J) :=
  ⟨_, DCAG.Injectives.KInjectiveProduct.productHomotopyIsLimit J⟩

omit [HasDerivedCategory A] in
/-- If the composite of `G : K(A) ⥤ B` with the functor from complexes to `K(A)` preserves the
product of a sequence of complexes, then so does `G`. -/
theorem preservesLimit_homotopySequence {B : Type*} [Category* B]
    (G : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [PreservesLimit (Discrete.functor J) (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ G)] :
    PreservesLimit (Discrete.functor (homotopySequence J)) G :=
  preservesLimit_of_preserves_limit_cone
    (DCAG.Injectives.KInjectiveProduct.productHomotopyIsLimit J)
    ((Fan.isLimitMapConeEquiv G _ _).symm
      ((Fan.isLimitMapConeEquiv (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ G) J
        (Fan.mk (∏ᶜ J) (Pi.π J))) (isLimitOfPreserves _ (productIsProduct J))))

/-- The functor `K(A) ⥤ D(A)` preserves the product of a sequence of K-injective complexes. -/
theorem preservesLimit_Qh (hJ : ∀ n, (J n).IsKInjective) :
    PreservesLimit (Discrete.functor (homotopySequence J)) DerivedCategory.Qh := by
  have : PreservesLimit (Discrete.functor J) (DerivedCategory.Q (C := A)) :=
    preservesLimit_of_preserves_limit_cone (productIsProduct J)
      ((Fan.isLimitMapConeEquiv DerivedCategory.Q J (Fan.mk (∏ᶜ J) (Pi.π J))).symm
        (DCAG.Injectives.KInjectiveProduct.productDerivedIsLimit J hJ))
  have : PreservesLimit (Discrete.functor J)
      (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
    preservesLimit_of_natIso _ (DerivedCategory.quotientCompQhIso A).symm
  exact preservesLimit_homotopySequence J DerivedCategory.Qh

/-- Let `T` be an inverse system in `D(A)` that is the image of an inverse system in `K(A)` of
K-injective complexes `Jₙ`.  Every derived limit `L` of `T` is the image of a derived limit `M` in
`K(A)` of the complexes `Jₙ`, compatibly with the projections. -/
theorem exists_distTriang_homotopySequence {T : ℕᵒᵖ ⥤ DerivedCategory A}
    [HasProduct fun n : ℕ ↦ T.obj ⟨n⟩] (hJ : ∀ n, (J n).IsKInjective)
    (t : ∀ n, homotopySequence J (n + 1) ⟶ homotopySequence J n)
    (e : ∀ n, DerivedCategory.Qh.obj (homotopySequence J n) ≅ T.obj ⟨n⟩)
    (he : ∀ n, DerivedCategory.Qh.map (t n) ≫ (e n).hom =
      (e (n + 1)).hom ≫ T.map (homOfLE (Nat.le_succ n)).op)
    {L : DerivedCategory A} {q : L ⟶ ∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩}
    {δ : (∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk q (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang _) :
    ∃ (M : HomotopyCategory A (ComplexShape.up ℤ)) (p : M ⟶ ∏ᶜ homotopySequence J)
      (d : ∏ᶜ homotopySequence J ⟶ M⟦(1 : ℤ)⟧) (a : DerivedCategory.Qh.obj M ≅ L),
      Triangle.mk p (Pi.lift fun n ↦ Pi.π _ n - Pi.π _ (n + 1) ≫ t n) d ∈ distTriang _ ∧
        ∀ n, DerivedCategory.Qh.map (p ≫ Pi.π _ n) ≫ (e n).hom = a.hom ≫ q ≫ Pi.π _ n := by
  obtain ⟨M, p, d, hM⟩ := distinguished_cocone_triangle₁
    (Pi.lift fun n ↦ Pi.π (homotopySequence J) n - Pi.π _ (n + 1) ≫ t n)
  have := preservesLimit_Qh J hJ
  have : HasProduct fun n ↦ DerivedCategory.Qh.obj (homotopySequence J n) :=
    ⟨_, isLimitFanMkObjOfIsLimit DerivedCategory.Qh _ _ (productIsProduct _)⟩
  let w : Discrete.functor (fun n ↦ DerivedCategory.Qh.obj (homotopySequence J n)) ≅
      Discrete.functor fun n : ℕ ↦ T.obj ⟨n⟩ := Discrete.natIso fun n ↦ e n.as
  let c : DerivedCategory.Qh.obj (∏ᶜ homotopySequence J) ≅ ∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩ :=
    asIso (piComparison DerivedCategory.Qh (homotopySequence J)) ≪≫
      HasLimit.isoOfNatIso w
  have hc (n : ℕ) : c.hom ≫ Pi.π _ n = DerivedCategory.Qh.map (Pi.π _ n) ≫ (e n).hom := by
    have h : (HasLimit.isoOfNatIso w).hom ≫ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n =
        Pi.π (fun n ↦ DerivedCategory.Qh.obj (homotopySequence J n)) n ≫ (e n).hom :=
      HasLimit.isoOfNatIso_hom_π w ⟨n⟩
    rw [Iso.trans_hom, Category.assoc, h, asIso_hom, piComparison_comp_π_assoc]
  have hw : DerivedCategory.Qh.map (Pi.lift fun n ↦ Pi.π (homotopySequence J) n -
      Pi.π _ (n + 1) ≫ t n) ≫ c.hom = c.hom ≫ Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n - Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) (n + 1) ≫
          T.map (homOfLE (Nat.le_succ n)).op := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp only [Category.assoc, hc, Pi.lift_comp_π, Preadditive.comp_sub, reassoc_of% hc (n + 1),
      ← he, ← Functor.map_comp_assoc, Functor.map_sub, Preadditive.sub_comp]
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _
    (DerivedCategory.Qh.map_distinguished _ hM) hL c.hom c.hom hw
  have : IsIso a := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ a c.hom c.hom ha hw ha')
    (DerivedCategory.Qh.map_distinguished _ hM) hL c.isIso_hom c.isIso_hom
  refine ⟨M, p, d, asIso a, hM, fun n ↦ ?_⟩
  have ha : DerivedCategory.Qh.map p ≫ c.hom = a ≫ q := ha
  rw [asIso_hom, ← reassoc_of% ha, hc, Functor.map_comp_assoc]

omit [HasDerivedCategory A] in
/-- If countable products are exact in `B` and `F : A ⥤ B` preserves them, then the functor
`K ↦ H^r(F(K))` on `K(A)` preserves the product of a sequence of complexes. -/
theorem preservesLimit_homologyFunctor [HasProductsOfShape ℕ B]
    [HasExactLimitsOfShape (Discrete ℕ) B] (F : A ⥤ B) [F.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) F] (r : ℤ) :
    PreservesLimit (Discrete.functor (homotopySequence J))
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r) := by
  have := CochainComplex.preservesLimitsOfShape_homologyFunctor (A := B) (J := Discrete ℕ) r
  let e : HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) r :=
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
        (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r) ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) r)
  have := preservesLimit_of_natIso (Discrete.functor J) e.symm
  exact preservesLimit_homotopySequence J _

omit [HasDerivedCategory A] in
/-- Let `M` be a derived limit in `K(A)` of an inverse system of complexes `Jₙ`, and let `F` be an
additive functor that preserves countable products, with values in a category in which they are
exact.  If the maps `H^r(F(Jₙ₊₁)) ⟶ H^r(F(Jₙ))` are isomorphisms for `n ≥ N` and `r = m - 1`,
`m`, then `H^m(F(M)) ⟶ H^m(F(J_N))` is a monomorphism. -/
theorem mono_homology_map_comp_π [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
    (F : A ⥤ B) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    {t : ∀ n, homotopySequence J (n + 1) ⟶ homotopySequence J n}
    {M : HomotopyCategory A (ComplexShape.up ℤ)} {p : M ⟶ ∏ᶜ homotopySequence J}
    {d : ∏ᶜ homotopySequence J ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk p (Pi.lift fun n ↦ Pi.π _ n - Pi.π _ (n + 1) ≫ t n) d ∈ distTriang _)
    (m : ℤ) (N : ℕ) (ht : ∀ r : ℤ, m - 1 ≤ r → r ≤ m → ∀ n, N ≤ n →
      IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r).map (t n))) :
    Mono ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) m).map (p ≫ Pi.π _ N)) := by
  let H := HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) 0
  let FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let G (r : ℤ) := FH ⋙ HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r
  have hF := FH.map_distinguished _ hT
  have := preservesLimit_homologyFunctor J F
  let s := Pi.lift fun n ↦ Pi.π (homotopySequence J) n - Pi.π _ (n + 1) ≫ t n
  have : IsSplitEpi ((G (m - 1)).map s) :=
    isSplitEpi_map_inverseSystemDifference N (G (m - 1)) fun n hn ↦
      have := ht (m - 1) le_rfl (by lia) n hn
      inferInstance
  have hδ := (H.homologySequence_epi_shift_map_mor₂_iff _ hF (m - 1) m (by lia)).1
    (IsSplitEpi.epi ((G (m - 1)).map s))
  have : Mono ((G m).map p) :=
    (H.homologySequence_mono_shift_map_mor₁_iff _ hF (m - 1) m (by lia)).2 hδ
  exact mono_map_comp_π_of_comp_eq_zero p (comp_distTriang_mor_zero₁₂ _ hT) (G m) N fun n hn ↦
    have := ht m (by lia) le_rfl n hn
    inferInstance

end Tower

section Truncation

/-- Let `Jₙ` be an inverse system of K-injective complexes that represents the truncations
`τ^{≥ -n} E`, and let `r + n + 1 = k` with `k ≥ 0`.  If `Rᵏ F` and `Rᵏ⁺¹ F` vanish on
`H^{-n-1}(E)`, then `H^r(F(Jₙ₊₁)) ⟶ H^r(F(Jₙ))` is an isomorphism. -/
theorem isIso_homology_map_of_truncGETower [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    (E : DerivedCategory A) {J : ℕ → CochainComplex A ℤ} (hJ : ∀ n, (J n).IsKInjective)
    {t : ∀ n, homotopySequence J (n + 1) ⟶ homotopySequence J n}
    {e : ∀ n, DerivedCategory.Qh.obj (homotopySequence J n) ≅
      (DCAG.DerivedLimit.truncGETower A E).obj ⟨n⟩}
    (n : ℕ) (he : DerivedCategory.Qh.map (t n) ≫ (e n).hom =
      (e (n + 1)).hom ≫ (DCAG.DerivedLimit.truncGETower A E).map (homOfLE (Nat.le_succ n)).op)
    (r : ℤ) (k : ℕ) (hk : r + n + 1 = k)
    (h₀ : IsZero ((F.rightDerived k).obj
      ((DerivedCategory.homologyFunctor A (-((n + 1 : ℕ) : ℤ))).obj E)))
    (h₁ : IsZero ((F.rightDerived (k + 1)).obj
      ((DerivedCategory.homologyFunctor A (-((n + 1 : ℕ) : ℤ))).obj E))) :
    IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) r).map (t n)) := by
  have := hJ n
  have := hJ (n + 1)
  have h (a b : ℤ) (hab : a + 1 = b) : ∃ (f : (DerivedCategory.singleFunctor A a).obj
      ((DerivedCategory.homologyFunctor A a).obj E) ⟶ _) (δ : _ ⟶ _), Triangle.mk f
      ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b (by lia)).app E) δ ∈ distTriang _ := by
    subst hab
    exact DerivedCategory.exists_truncGESucc_triangle E a
  obtain ⟨f, δ, hT⟩ := h (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia)
  rw [DCAG.DerivedLimit.truncGETower_map_homOfLE_succ] at he
  obtain ⟨δ', hT'⟩ := exists_distinguished_of_iso (f ≫ (e (n + 1)).inv)
    (DerivedCategory.Qh.map (t n)) _ hT (Iso.refl _) (e (n + 1)) (e n)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (e (n + 1)).inv_hom_id).trans
      ((Category.comp_id f).trans (Category.id_comp f).symm))) he
  exact isIso_homology_map_of_distTriang F (t n) _ _ r k (by lia) hT' h₀ h₁

end Truncation

end DCAG.KInjectiveTower
