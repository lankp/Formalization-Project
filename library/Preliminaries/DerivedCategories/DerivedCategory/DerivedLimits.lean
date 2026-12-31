/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Preliminaries.Categories.Limits.InverseSystemDifference
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.Products
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.HomotopyLimit

/-!
# Derived limits and K-injective resolutions

Let `A` be an abelian category with countable products.  An inverse system of K-injective complexes
whose transition maps are split epimorphisms in each degree has a K-injective limit, which is a
derived limit in `D(A)`.  If the system resolves the truncations `τ_{≥ -n} K` of a complex `K` and
countable products are exact in `A`, then `K` is quasi-isomorphic to its limit.

## Main results

* `DerivedCategory.exists_isDerivedLimit_of_forall_isGE`: an inverse system of bounded below objects
  of `D(A)` has a derived limit, if `A` has enough injectives.
* `CochainComplex.isKInjective_limit_and_isDerivedLimit_of_isSplitEpi`: the limit of an inverse
  system as above.
* `CochainComplex.isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap`: an inverse system that
  is almost constant in each cohomological degree has this constant as its derived limit.
* `CochainComplex.exists_quasiIso_isKInjective`: K-injective resolutions exist if `A` has enough
  injectives and exact countable products.

## References

* [Stacks Project, Tag 0BK7](https://stacks.math.columbia.edu/tag/0BK7)
* [Stacks Project, Tag 070M](https://stacks.math.columbia.edu/tag/070M)
* [Stacks Project, Tag 090Y](https://stacks.math.columbia.edu/tag/090Y)
* [N. Spaltenstein, *Resolutions of unbounded complexes*][spaltenstein1998]
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ZeroObject DCAG.Injectives

universe w v u w₁ v₁ u₁

/-- An abelian category with countable products has limits of inverse systems. -/
private lemma hasLimitsOfShape_natOp (A : Type*) [Category* A] [Abelian A]
    [HasProductsOfShape ℕ A] : HasLimitsOfShape ℕᵒᵖ A := by
  have h (J : Type) [Countable J] : HasProductsOfShape J A := by
    rcases finite_or_infinite J with _ | _
    · infer_instance
    · exact hasLimitsOfShape_of_equivalence
        (Discrete.equivalence (nonempty_equiv_of_countable.some : J ≃ ℕ)).symm
  have : Countable ℕᵒᵖ := Countable.of_equiv ℕ Opposite.equivToOpposite
  have := h ℕᵒᵖ
  have := h (Σ p : ℕᵒᵖ × ℕᵒᵖ, p.1 ⟶ p.2)
  exact ⟨fun F ↦ hasLimit_of_equalizer_and_product F⟩

section Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : ℕᵒᵖ ⥤ D}
  [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩]

/-- A triangle on the difference map of an inverse system, formed with any product of its objects,
is the triangle of a derived limit. -/
private lemma exists_distTriang_of_isLimit {K P : D} {p : ∀ n : ℕ, P ⟶ F.obj ⟨n⟩}
    (hP : IsLimit (Fan.mk P p)) {a : K ⟶ P} {b : ∀ n : ℕ, K ⟶ F.obj ⟨n⟩} {d : P ⟶ P}
    {δ : P ⟶ K⟦(1 : ℤ)⟧} (ha : ∀ n, a ≫ p n = b n)
    (hd : ∀ n : ℕ, d ≫ p n = p n - p (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)
    (h : Triangle.mk a d δ ∈ distTriang D) :
    ∃ δ', Triangle.mk (Pi.lift b) (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n - Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫
        F.map (homOfLE (Nat.le_succ n)).op) δ' ∈ distTriang D := by
  let e : P ≅ ∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩ := hP.conePointUniqueUpToIso (productIsProduct _)
  have he (n : ℕ) : e.hom ≫ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n = p n :=
    hP.conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨n⟩
  refine ⟨e.inv ≫ δ, isomorphic_distinguished _ h _ (Iso.symm
    (Triangle.isoMk _ _ (Iso.refl _) e e (Pi.hom_ext _ _ fun n ↦ ?_)
      (Pi.hom_ext _ _ fun n ↦ ?_) ?_))⟩
  · simp [he, ha]
  · simp [he, hd, Preadditive.comp_sub, reassoc_of% he]
  · simp

/-- Two derived limits of an inverse system are isomorphic over the product of its objects. -/
private lemma exists_isIso_of_distTriang {K L P : D} {d : P ⟶ P} {p : K ⟶ P} {q : L ⟶ P}
    {δ : P ⟶ K⟦(1 : ℤ)⟧} {ε : P ⟶ L⟦(1 : ℤ)⟧} (hK : Triangle.mk p d δ ∈ distTriang D)
    (hL : Triangle.mk q d ε ∈ distTriang D) : ∃ φ : K ⟶ L, IsIso φ ∧ φ ≫ q = p := by
  obtain ⟨φ, h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hK hL (𝟙 _) (𝟙 _) (by simp)
  exact ⟨φ, isIso₁_of_isIso₂₃ (Triangle.homMk _ _ φ (𝟙 _) (𝟙 _) h₁ (by simp) h₂) hK hL
    (IsIso.id P) (IsIso.id P),
    h₁.symm.trans (Category.comp_id _)⟩

end Pretriangulated

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasProductsOfShape ℕ A] [EnoughInjectives A]
  [HasDerivedCategory A]

/-- A sequence of bounded below objects of `D(A)` has a product, if `A` has enough injectives and
countable products. -/
private lemma hasProduct_of_forall_isGE (X : ℕ → DerivedCategory A)
    (hX : ∀ n, ∃ a : ℤ, (X n).IsGE a) : HasProduct X := by
  have h (n : ℕ) : ∃ M : CochainComplex A ℤ, M.IsKInjective ∧ Nonempty (Q.obj M ≅ X n) := by
    obtain ⟨a, _⟩ := hX n
    obtain ⟨K, _, ⟨e⟩⟩ := (X n).exists_iso_Q_obj_of_isGE a
    obtain ⟨M, i, _, _, _⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K a
    exact ⟨M, CochainComplex.isKInjective_of_injective M a, ⟨(asIso (Q.map i)).symm ≪≫ e.symm⟩⟩
  choose M hM e using h
  have : HasProduct fun n ↦ Q.obj (M n) :=
    ⟨_, KInjectiveProduct.productDerivedIsLimit M hM⟩
  exact hasLimit_of_iso (F := Discrete.functor fun n ↦ Q.obj (M n))
    (Discrete.natIso fun n ↦ (e n.as).some)

/-- Let `A` be an abelian category with countable products and enough injectives.  An inverse system
of objects of `D(A)`, each of them bounded below, has a product and a derived limit in `D(A)`. -/
@[stacks 0BK7]
theorem exists_isDerivedLimit_of_forall_isGE (F : ℕᵒᵖ ⥤ DerivedCategory A)
    (hF : ∀ n : ℕ, ∃ a : ℤ, (F.obj ⟨n⟩).IsGE a) :
    ∃ (_ : HasProduct fun n : ℕ => F.obj ⟨n⟩) (K : DerivedCategory A), IsDerivedLimit F K :=
  have := hasProduct_of_forall_isGE (fun n : ℕ ↦ F.obj ⟨n⟩) hF
  ⟨this, exists_isDerivedLimit F⟩

end DerivedCategory

namespace CochainComplex

open DerivedCategory

/-! ### The limit of an inverse system of K-injective complexes -/

section Limit

variable {A : Type u} [Category.{v} A] [Abelian A] [HasProductsOfShape ℕ A]

/-- For an inverse system of complexes whose transition maps are split epimorphisms in each degree,
the sequence `0 ⟶ lim 𝓘ₙ ⟶ ∏ 𝓘ₙ ⟶ ∏ 𝓘ₙ ⟶ 0` with the difference map is exact. -/
private lemma shortExact_limit_product (𝓘 : ℕᵒᵖ ⥤ CochainComplex A ℤ) [HasLimit 𝓘]
    (hsplit : ∀ (n : ℕ) (i : ℤ), IsSplitEpi ((𝓘.map (homOfLE (Nat.le_succ n)).op).f i)) :
    (ShortComplex.mk _ _ (inverseSystemLimitKernelFork 𝓘).condition).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit
    (inverseSystemLimitKernelForkIsLimit 𝓘) (Fork.ext (Iso.refl _)))
  mono_f := mono_of_isLimit_fork (inverseSystemLimitKernelForkIsLimit 𝓘)
  epi_g := HomologicalComplex.epi_of_epi_f _ fun i ↦
    (isSplitEpi_map_inverseSystemDifference (X := fun n ↦ 𝓘.obj ⟨n⟩) 0
      (HomologicalComplex.eval A (.up ℤ) i) fun n _ ↦ hsplit n i).exists_splitEpi.some.epi

variable [HasDerivedCategory.{w} A]

/-- The limit of an inverse system of K-injective complexes whose transition maps are split
epimorphisms in each degree is a derived limit, with its projections. -/
private lemma exists_distTriang_limit (𝓘 : ℕᵒᵖ ⥤ CochainComplex A ℤ) [HasLimit 𝓘]
    (h𝓘 : ∀ n : ℕ, (𝓘.obj ⟨n⟩).IsKInjective)
    (hsplit : ∀ (n : ℕ) (i : ℤ), IsSplitEpi ((𝓘.map (homOfLE (Nat.le_succ n)).op).f i)) :
    ∃ (_ : HasProduct fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩)
      (δ : (∏ᶜ fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) ⟶ (Q.obj (limit 𝓘))⟦(1 : ℤ)⟧),
      Triangle.mk (Pi.lift (f := fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) fun n ↦ Q.map (limit.π 𝓘 ⟨n⟩))
        (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) (n + 1) ≫ (𝓘 ⋙ Q).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory A) := by
  have hP := KInjectiveProduct.productDerivedIsLimit (fun n : ℕ ↦ 𝓘.obj ⟨n⟩) h𝓘
  have : HasProduct fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩ := ⟨_, hP⟩
  obtain ⟨δ, hδ⟩ := exists_distTriang_of_isLimit (F := 𝓘 ⋙ Q) hP
    (fun n ↦ (Q.map_comp (Pi.lift fun n : ℕ ↦ limit.π 𝓘 ⟨n⟩) (Pi.π _ n)).symm.trans
      (congrArg Q.map (Pi.lift_comp_π _ n)))
    (fun n ↦ by rw [← Q.map_comp, Pi.lift_comp_π, Q.map_sub, Q.map_comp]; rfl)
    (triangleOfSES_distinguished (shortExact_limit_product 𝓘 hsplit))
  exact ⟨this, δ, hδ⟩

end Limit

section Truncation

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {K J : CochainComplex A ℤ} {m r : ℤ} (f : K.truncGE m ⟶ J) [QuasiIso f]
include f

/-- The morphism `K ⟶ J` that a quasi-isomorphism `τ_{≥ m} K ⟶ J` induces is an isomorphism on
cohomology in degrees `≥ m`. -/
private lemma isIso_homologyFunctor_map_πTruncGE_comp (hr : m ≤ r) :
    IsIso ((DerivedCategory.homologyFunctor A r).map (Q.map (K.πTruncGE m ≫ f))) := by
  have h₁ := (quasiIsoAt_iff_isIso_homologyMap f r).1 inferInstance
  have h₂ := (quasiIsoAt_iff_isIso_homologyMap _ r).1 (K.quasiIsoAt_πTruncGE m r hr)
  refine (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A r) _).2 ?_
  change IsIso (HomologicalComplex.homologyMap (K.πTruncGE m ≫ f) r)
  rw [HomologicalComplex.homologyMap_comp]
  infer_instance

/-- A complex quasi-isomorphic to `τ_{≥ m} K` has no cohomology in degrees `< m`. -/
private lemma isZero_homologyFunctor_obj_of_quasiIso (hr : r < m) :
    IsZero ((DerivedCategory.homologyFunctor A r).obj (Q.obj J)) :=
  have := (quasiIsoAt_iff_isIso_homologyMap f r).1 inferInstance
  ((CochainComplex.isZero_of_isGE (K.truncGE m) m r hr).of_iso
    (asIso (HomologicalComplex.homologyMap f r)).symm).of_iso
      ((DerivedCategory.homologyFunctorFactors A r).app J)

omit f [QuasiIso f] in
/-- Let `L` and `L'` be derived limits of an inverse system, and let `c : Y ⟶ L` and `c' : Y ⟶ L'`
be morphisms with the same components `Y ⟶ Xₙ`.  If in every cohomological degree one of these
components is an isomorphism, then `c` is an isomorphism if and only if `c'` is. -/
private lemma isIso_iff_of_distTriang {X : ℕ → DerivedCategory A} [HasProduct X]
    {Y L L' : DerivedCategory A} {d : (∏ᶜ X) ⟶ ∏ᶜ X} {p : L ⟶ ∏ᶜ X} {p' : L' ⟶ ∏ᶜ X}
    {δ : (∏ᶜ X) ⟶ L⟦(1 : ℤ)⟧} {δ' : (∏ᶜ X) ⟶ L'⟦(1 : ℤ)⟧}
    (h : Triangle.mk p d δ ∈ distTriang _) (h' : Triangle.mk p' d δ' ∈ distTriang _)
    (c : Y ⟶ L) (c' : Y ⟶ L') (hc : ∀ n, c ≫ p ≫ Pi.π X n = c' ≫ p' ≫ Pi.π X n)
    (hiso : ∀ i : ℤ, ∃ n, IsIso ((DerivedCategory.homologyFunctor A i).map (c ≫ p ≫ Pi.π X n))) :
    IsIso c ↔ IsIso c' := by
  obtain ⟨φ, _, hφ⟩ := exists_isIso_of_distTriang h h'
  rw [DerivedCategory.isIso_iff, DerivedCategory.isIso_iff]
  refine forall_congr' fun i ↦ ?_
  obtain ⟨n, hn⟩ := hiso i
  let H := DerivedCategory.homologyFunctor A i
  have key {Z Z' : DerivedCategory A} (u : Y ⟶ Z) (v : Z ⟶ Z') (hu : IsIso (H.map (u ≫ v))) :
      IsIso (H.map u) ↔ IsIso (H.map v) := by
    rw [H.map_comp] at hu
    exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (H.map u) _,
      fun _ ↦ IsIso.of_isIso_comp_right _ (H.map v)⟩
  rw [key c _ hn, key c' _ (by rwa [← hc]), ← hφ, Category.assoc, H.map_comp,
    isIso_comp_left_iff]

end Truncation

section Limit

variable {A : Type u} [Category.{v} A] [Abelian A] [HasProductsOfShape ℕ A]
  [HasDerivedCategory.{w} A]

/-- Let `A` be an abelian category with countable products and `𝓘` an inverse system of K-injective
complexes whose transition maps are split epimorphisms in each degree.  Then the limit of `𝓘`
exists, is K-injective, and is a derived limit of `𝓘`.

Let `K` be a complex with quasi-isomorphisms `fₙ : τ_{≥ -n} K ⟶ 𝓘ₙ` compatible with the transition
maps.  Then the morphism `γ : K ⟶ lim 𝓘` that they induce is a quasi-isomorphism if and only if
every morphism from `K` to a derived limit of `𝓘` that is compatible with the projections is an
isomorphism in `D(A)`. -/
@[stacks 070M]
theorem isKInjective_limit_and_isDerivedLimit_of_isSplitEpi
    (𝓘 : ℕᵒᵖ ⥤ CochainComplex A ℤ) (h𝓘 : ∀ n : ℕ, (𝓘.obj ⟨n⟩).IsKInjective)
    (hsplit : ∀ (n : ℕ) (i : ℤ), IsSplitEpi ((𝓘.map (homOfLE (Nat.le_succ n)).op).f i)) :
    ∃ (_ : HasLimit 𝓘) (_ : HasProduct fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩),
      (limit 𝓘).IsKInjective ∧ IsDerivedLimit (𝓘 ⋙ Q) (Q.obj (limit 𝓘)) ∧
        ∀ (K : CochainComplex A ℤ) (f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ 𝓘.obj ⟨n⟩),
          (∀ n : ℕ, QuasiIso (f n)) →
          (∀ n : ℕ, K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫
              𝓘.map (homOfLE (Nat.le_succ n)).op = K.πTruncGE (-(n : ℤ)) ≫ f n) →
          ∃ γ : K ⟶ limit 𝓘, (∀ n : ℕ, γ ≫ limit.π 𝓘 ⟨n⟩ = K.πTruncGE (-(n : ℤ)) ≫ f n) ∧
            (QuasiIso γ ↔ ∀ (L : DerivedCategory A) (c : Q.obj K ⟶ L)
              (p : L ⟶ ∏ᶜ fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩)
              (δ : (∏ᶜ fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧),
              Triangle.mk p (Pi.lift fun n : ℕ =>
                  Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) n -
                    Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) (n + 1) ≫
                      (𝓘 ⋙ Q).map (homOfLE (Nat.le_succ n)).op) δ ∈
                distTriang (DerivedCategory A) →
              (∀ n : ℕ, c ≫ p ≫ Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) n =
                Q.map (K.πTruncGE (-(n : ℤ)) ≫ f n)) → IsIso c) := by
  have := hasLimitsOfShape_natOp A
  have hlim : HasLimit 𝓘 := inferInstance
  obtain ⟨hprod, δ₀, h₀⟩ := exists_distTriang_limit 𝓘 h𝓘 hsplit
  refine ⟨hlim, hprod, isKInjective_limit_of_inverseSystem 𝓘 h𝓘 hsplit, ⟨_, δ₀, h₀⟩,
    fun K f hf hladder ↦ ?_⟩
  let γ : K ⟶ limit 𝓘 := limit.lift 𝓘 ⟨K, NatTrans.ofOpSequence
    (fun n ↦ K.πTruncGE (-(n : ℤ)) ≫ f n) fun n ↦ by simpa using (hladder n).symm⟩
  have hγ (n : ℕ) : γ ≫ limit.π 𝓘 ⟨n⟩ = K.πTruncGE (-(n : ℤ)) ≫ f n := limit.lift_π _ _
  have hγ' (n : ℕ) : Q.map γ ≫
      (Pi.lift (f := fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) fun n ↦ Q.map (limit.π 𝓘 ⟨n⟩)) ≫
      Pi.π (fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) n = Q.map (K.πTruncGE (-(n : ℤ)) ≫ f n) := by
    rw [Pi.lift_comp_π, ← Q.map_comp, hγ]
  refine ⟨γ, hγ, ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨fun h L c p δ hT hc ↦ (isIso_iff_of_distTriang h₀ hT (Q.map γ) c
    (fun n ↦ (hγ' n).trans (hc n).symm) fun i ↦ ⟨(-i).toNat, ?_⟩).1 h, fun h ↦ h _ _ _ δ₀ h₀ hγ'⟩
  have := hf (-i).toNat
  rw [hγ']
  exact isIso_homologyFunctor_map_πTruncGE_comp _ (by lia)

end Limit

/-! ### Existence of K-injective resolutions -/

section DerivedLimit

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasProductsOfShape ℕ A]
  [HasExactLimitsOfShape (Discrete ℕ) A] [HasDerivedCategory.{w₁} A]

/-- The cohomology of a sequence of objects of `D(A)` in degree `r` commutes with its product. -/
private lemma preservesLimit_homologyFunctor (X : ℕ → DerivedCategory A) [HasProduct X] (r : ℤ) :
    PreservesLimit (Discrete.functor X) (DerivedCategory.homologyFunctor A r) :=
  have := DerivedCategory.hasProductsOfShape (A := A) (I := ℕ)
  have := DerivedCategory.isIso_piComparison_homologyFunctor X r
  PreservesProduct.of_iso_comparison (DerivedCategory.homologyFunctor A r) X

omit [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A] [HasDerivedCategory.{w₁} A] in
/-- Let `V` be an inverse system with `Vₙ = 0` for `n < N` whose transition maps are monomorphisms
for `n ≥ N`.  A compatible family of morphisms `T ⟶ Vₙ` vanishes if its member of index `N` does. -/
private lemma eq_zero_of_comp_eq {V : ℕ → A} {t : ∀ n, V (n + 1) ⟶ V n} {N : ℕ}
    (hV : ∀ n < N, IsZero (V n)) (ht : ∀ n, N ≤ n → Mono (t n)) {T : A} {y : ∀ n, T ⟶ V n}
    (hy : ∀ n, y (n + 1) ≫ t n = y n) (h : y N = 0) (n : ℕ) : y n = 0 := by
  obtain hn | hn := lt_or_ge n N
  · exact (hV n hn).eq_of_tgt _ _
  · induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      have := ht n hn
      rw [← cancel_mono (t n), hy, ih, zero_comp]

/-- Let `L` be a derived limit of an inverse system `Xₙ` of `D(A)`, where countable products are
exact in `A`, and suppose that for every `r` there is an `N` such that `Hʳ(Xₙ) = 0` for `n < N` and
`Hʳ(Xₙ₊₁) ⟶ Hʳ(Xₙ)` is an isomorphism for `n ≥ N`.  Then `Hʳ(L) ⟶ Hʳ(X_N)` is a monomorphism. -/
private lemma mono_homologyFunctor_map_comp_π {X : ℕ → DerivedCategory A} [HasProduct X]
    {τ : ∀ n, X (n + 1) ⟶ X n} {L : DerivedCategory A} {p : L ⟶ ∏ᶜ X} {δ : (∏ᶜ X) ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk p (Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ τ n) δ ∈
      distTriang (DerivedCategory A)) (N : ℤ → ℕ)
    (hzero : ∀ (r : ℤ) (n : ℕ), n < N r →
      IsZero ((DerivedCategory.homologyFunctor A r).obj (X n)))
    (hτ : ∀ (r : ℤ) (n : ℕ), N r ≤ n → IsIso ((DerivedCategory.homologyFunctor A r).map (τ n)))
    (r : ℤ) : Mono ((DerivedCategory.homologyFunctor A r).map (p ≫ Pi.π X (N r))) := by
  let H := DerivedCategory.homologyFunctor A
  have := preservesLimit_homologyFunctor X r
  have := preservesLimit_homologyFunctor X (r - 1)
  have hsplit := isSplitEpi_map_inverseSystemDifference (f := τ) (N (r - 1)) (H (r - 1))
    fun n hn ↦ have := hτ _ n hn; inferInstance
  have : Mono ((H r).map p) := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (r - 1) r).2
    ((HomologySequence.epi_homologyMap_mor₂_iff _ hT (r - 1) r).1 hsplit.exists_splitEpi.some.epi)
  have hp (n : ℕ) : p ≫ Pi.π X n = p ≫ Pi.π X (n + 1) ≫ τ n := by
    have := comp_distTriang_mor_zero₁₂ _ hT =≫ Pi.π X n
    simpa [Preadditive.comp_sub, sub_eq_zero] using this
  refine Preadditive.mono_of_cancel_zero _ fun y hy ↦ ?_
  rw [← cancel_mono ((H r).map p), zero_comp]
  refine Fan.IsLimit.hom_ext (isLimitFanMkObjOfIsLimit (H r) _ _ (productIsProduct X)) _ _
    fun n ↦ Eq.trans ?_ ((eq_zero_of_comp_eq (t := fun n ↦ (H r).map (τ n)) (hzero r)
      (fun n hn ↦ have := hτ r n hn; inferInstance)
      (y := fun n ↦ y ≫ (H r).map (p ≫ Pi.π X n)) (fun n ↦ ?_) hy n).trans zero_comp.symm)
  · simp [Fan.proj]
  · rw [Category.assoc, ← Functor.map_comp, Category.assoc, ← hp]

/-- Let `L` be a derived limit of an inverse system `Xₙ` of `D(A)`, where countable products are
exact in `A`, and let `c : Y ⟶ L` have the components `vₙ : Y ⟶ Xₙ`.  Suppose that in every degree
`r` there is an `N` such that `Hʳ(Xₙ) = 0` for `n < N` and `Hʳ(vₙ)` is an isomorphism for `n ≥ N`.
Then `c` is an isomorphism. -/
theorem isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap
    (X : ℕ → DerivedCategory A) [HasProduct X] (τ : ∀ n, X (n + 1) ⟶ X n)
    {Y : DerivedCategory A} (v : ∀ n, Y ⟶ X n) (hv : ∀ n, v (n + 1) ≫ τ n = v n)
    {L : DerivedCategory A} (c : Y ⟶ L) (p : L ⟶ ∏ᶜ X) (δ : (∏ᶜ X) ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk p (Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ τ n) δ ∈
      distTriang (DerivedCategory A))
    (hcp : c ≫ p = Pi.lift v) (N : ℤ → ℕ)
    (hzero : ∀ (r : ℤ) (n : ℕ), n < N r →
      IsZero ((DerivedCategory.homologyFunctor A r).obj (X n)))
    (hiso : ∀ (r : ℤ) (n : ℕ), N r ≤ n →
      IsIso ((DerivedCategory.homologyFunctor A r).map (v n))) :
    IsIso c := by
  rw [DerivedCategory.isIso_iff]
  intro q
  let H := DerivedCategory.homologyFunctor A
  have hτ (r : ℤ) (n : ℕ) (hn : N r ≤ n) : IsIso ((H r).map (τ n)) := by
    have := hiso r (n + 1) (by lia)
    have : IsIso ((H r).map (v (n + 1)) ≫ (H r).map (τ n)) := by
      rw [← Functor.map_comp, hv]
      exact hiso r n hn
    exact IsIso.of_isIso_comp_left ((H r).map (v (n + 1))) _
  have := mono_homologyFunctor_map_comp_π hT N hzero hτ q
  have hc : (H q).map c ≫ (H q).map (p ≫ Pi.π X (N q)) = (H q).map (v (N q)) := by
    rw [← Functor.map_comp, reassoc_of% hcp, Pi.lift_comp_π]
  have := hiso q (N q) le_rfl
  have : IsIso ((H q).map c ≫ (H q).map (p ≫ Pi.π X (N q))) := by rwa [hc]
  have := epi_of_epi_fac hc
  have := isIso_of_mono_of_epi ((H q).map (p ≫ Pi.π X (N q)))
  exact IsIso.of_isIso_comp_right _ ((H q).map (p ≫ Pi.π X (N q)))

/-- Let `K` be a complex and `𝓘` an inverse system of complexes with compatible quasi-isomorphisms
`τ_{≥ -n} K ⟶ 𝓘ₙ`, where countable products are exact in `A`.  Then every morphism from `K` to a
derived limit of `𝓘` that is compatible with the projections is an isomorphism in `D(A)`. -/
theorem isIso_of_isDerivedLimit_of_quasiIso_truncGE
    (𝓘 : ℕᵒᵖ ⥤ CochainComplex A ℤ) [HasProduct fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩]
    (K : CochainComplex A ℤ) (f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ 𝓘.obj ⟨n⟩)
    (hf : ∀ n : ℕ, QuasiIso (f n))
    (hladder : ∀ n : ℕ, K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫
        𝓘.map (homOfLE (Nat.le_succ n)).op = K.πTruncGE (-(n : ℤ)) ≫ f n)
    (L : DerivedCategory A) (c : Q.obj K ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk p (Pi.lift fun n : ℕ =>
        Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) (n + 1) ≫
            (𝓘 ⋙ Q).map (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang (DerivedCategory A))
    (hc : ∀ n : ℕ, c ≫ p ≫ Pi.π (fun n : ℕ => (𝓘 ⋙ Q).obj ⟨n⟩) n =
        Q.map (K.πTruncGE (-(n : ℤ)) ≫ f n)) :
    IsIso c :=
  isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap
    (fun n : ℕ ↦ (𝓘 ⋙ Q).obj ⟨n⟩) (fun n ↦ (𝓘 ⋙ Q).map (homOfLE (Nat.le_succ n)).op)
    (fun n : ℕ ↦ Q.map (K.πTruncGE (-(n : ℤ)) ≫ f n))
    (fun n ↦ by rw [Functor.comp_map, ← Functor.map_comp, Category.assoc, hladder n]) c p δ hT
    (Pi.hom_ext _ _ fun n ↦ by rw [Category.assoc, Pi.lift_comp_π]; exact hc n)
    (fun r ↦ (-r).toNat)
    (fun r n hn ↦ have := hf n; isZero_homologyFunctor_obj_of_quasiIso (f n) (by lia))
    fun r n hn ↦ have := hf n; isIso_homologyFunctor_map_πTruncGE_comp (f n) (by lia)

end DerivedLimit

/-- Let `A` be an abelian category with enough injectives and exact countable products.  Then every
complex of objects of `A` has a quasi-isomorphism to a K-injective complex. -/
@[stacks 090Y]
theorem exists_quasiIso_isKInjective {A : Type u} [Category.{v} A] [Abelian A]
    [EnoughInjectives A] [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A]
    (K : CochainComplex A ℤ) :
    ∃ (I : CochainComplex A ℤ) (f : K ⟶ I) (_ : QuasiIso f), I.IsKInjective := by
  let _ : HasDerivedCategory.{max u v} A := HasDerivedCategory.standard A
  have : ObjectProperty.ContainsZero (C := A) (fun X ↦ Injective X) :=
    ⟨⟨0, isZero_zero _, inferInstance⟩⟩
  obtain ⟨I, f, g, hf, -, hGE, hinj, hsplit, hladder⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncGE (fun X : A ↦ Injective X)
      (fun X Y hX hY ↦ by have := hX; have := hY; infer_instance)
      (fun X ↦ ⟨Injective.under X, inferInstance, Injective.ι X, inferInstance⟩) K
  let 𝓘 := Functor.ofOpSequence g
  have hg (n : ℕ) : 𝓘.map (homOfLE (Nat.le_succ n)).op = g n :=
    Functor.ofOpSequence_map_homOfLE_succ g n
  have hladder' (n : ℕ) : K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫
      𝓘.map (homOfLE (Nat.le_succ n)).op = K.πTruncGE (-(n : ℤ)) ≫ f n := by
    rw [hg n]
    exact hladder n
  obtain ⟨_, _, hI, -, H⟩ := isKInjective_limit_and_isDerivedLimit_of_isSplitEpi 𝓘
    (fun n ↦ have := hGE n; have := hinj n; isKInjective_of_injective (I n) (-(n : ℤ)))
    fun n i ↦ by
      obtain ⟨C, -, e, he⟩ := hsplit n i
      have : IsSplitEpi ((g n).f i) := .mk' ⟨biprod.inl ≫ e.inv, by rw [Category.assoc, he]; simp⟩
      rwa [hg n]
  obtain ⟨γ, -, hγ⟩ := H K f hf hladder'
  exact ⟨_, γ, hγ.2 (isIso_of_isDerivedLimit_of_quasiIso_truncGE 𝓘 K f hf hladder'), hI⟩

end CochainComplex
