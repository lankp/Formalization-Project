/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/NormalizedRegularQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedFiniteMap
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
public import Preliminaries.DerivedCategories.Functor

/-!
# Normalized dualizing complexes and a regular element

Let `A` be a Noetherian local ring with a normalized dualizing complex `ω_A`, and let `f` be a
nonzerodivisor in the maximal ideal of `A`.  Then `B = A ⧸ (f)` has a normalized dualizing complex
`ω_B = RHom_A(B, ω_A)`, and over `A` there is a distinguished triangle
`ω_B → ω_A → ω_A → ω_B[1]` whose middle map is multiplication by `f`.

If `I` is a bounded complex of injective modules representing `ω_A`, the triangle is that of the
short exact sequence of complexes `0 → Hom_A(B, I) → I → I → 0`.

## Main results

* `Dualizing.exists_distinguishedTriangle_quotient_nonZeroDivisor`: the triangle.

## References

* [Stacks Project, Tag 0A7T](https://stacks.math.columbia.edu/tag/0A7T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {A : Type u} [CommRing A]

/-- Multiplication by a nonzerodivisor is surjective on an injective module. -/
private lemma smul_surjective_of_injective {M : Type (max v u)} [AddCommGroup M] [Module A M]
    [Module.Injective A M] {f : A} (hf : f ∈ nonZeroDivisors A) :
    Function.Surjective fun x : M ↦ f • x := by
  intro y
  obtain ⟨h, hh⟩ := Module.Injective.extension_property A M A A (LinearMap.lsmul A A f)
    (fun _ _ hxy ↦ (mul_cancel_left_mem_nonZeroDivisors hf).mp hxy)
    (LinearMap.toSpanSingleton A M y)
  refine ⟨h 1, ?_⟩
  simpa [← h.map_smul] using LinearMap.congr_fun hh 1

section Counit

variable (f : A) (M : ModuleCat.{max v u} A)

/-- The projection `A → A ⧸ (f)`. -/
private abbrev proj : A →+* A ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f})

/-- The `A`-module `Hom_A(A ⧸ (f), M)`. -/
private noncomputable abbrev quotientHom : ModuleCat.{max v u} A :=
  (ModuleCat.restrictScalars (proj f)).obj
    ((ModuleCat.coextendScalars.{u, u, max v u} (proj f)).obj M)

/-- The counit `Hom_A(A ⧸ (f), M) → M`, `φ ↦ φ(1)`. -/
private noncomputable abbrev quotientCounit : quotientHom.{u, v} f M ⟶ M :=
  (ModuleCat.RestrictionCoextensionAdj.counit' (proj f)).app M

/-- An `A`-linear map `A ⧸ (f) → M` with value `y` at `1` has value `a • y` at the class of `a`. -/
private lemma equiv_apply_mk (x : quotientHom.{u, v} f M) (a : A) :
    ModuleCat.CoextendScalars.equiv (proj f) M x (proj f a) = a • quotientCounit f M x := by
  refine Eq.trans ?_
    ((ModuleCat.CoextendScalars.equiv (proj f) M x).map_smul a (1 : A ⧸ Ideal.span {f}))
  exact congrArg (ModuleCat.CoextendScalars.equiv (proj f) M x) (mul_one (proj f a)).symm

/-- The value at `1` of an `A`-linear map `A ⧸ (f) → M` is killed by `f`. -/
private lemma quotientCounit_comp_smul : quotientCounit.{u, v} f M ≫ (f • 𝟙 M) = 0 := by
  ext x
  refine (equiv_apply_mk f M x f).symm.trans ?_
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
  exact map_zero (ModuleCat.CoextendScalars.equiv (proj f) M x)

/-- An element of `M` killed by `f` is the value at `1` of an `A`-linear map `A ⧸ (f) → M`. -/
private lemma exists_quotientCounit_eq (y : M) (hy : f • y = 0) :
    ∃ x, quotientCounit.{u, v} f M x = y := by
  have hker : (Ideal.span {f} : Submodule A A) ≤ LinearMap.ker (LinearMap.toSpanSingleton A M y) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hy)
  refine ⟨(ModuleCat.CoextendScalars.equiv (proj f) M).symm (Submodule.liftQ _ _ hker), ?_⟩
  exact (Submodule.liftQ_apply (h := hker) _ _ (1 : A)).trans (one_smul A y)

/-- For a nonzerodivisor `f` and an injective module `M`, the sequence
`0 → Hom_A(A ⧸ (f), M) → M → M → 0` with second map multiplication by `f` is exact. -/
private lemma shortExact_quotientCounit (hf : f ∈ nonZeroDivisors A) [Injective M] :
    (ShortComplex.mk _ _ (quotientCounit_comp_smul.{u, v} f M)).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · refine fun y ↦ ⟨exists_quotientCounit_eq f M y, ?_⟩
    rintro ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (quotientCounit_comp_smul f M) x
  · refine fun x y hxy ↦ (ModuleCat.CoextendScalars.equiv (proj f) M).injective
      (LinearMap.ext fun b ↦ ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (equiv_apply_mk f M x a).trans
      ((congrArg (a • ·) hxy).trans (equiv_apply_mk f M y a).symm)
  · have : Module.Injective A M := (Module.injective_iff_injective_object A M).mpr ‹_›
    exact smul_surjective_of_injective.{u, v} hf

end Counit

/-- For a complex `K` of `A`-modules of finite injective dimension and a nonzerodivisor `f`, there
is a distinguished triangle `RHom_A(A ⧸ (f), K) → K → K` with second map multiplication by `f`. -/
private lemma exists_distinguishedTriangle_nonZeroDivisor
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K)
    {f : A} (hf : f ∈ nonZeroDivisors A) :
    ∃ (i : (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategory.obj
          ((derivedHom.{u, v} (Ideal.Quotient.mk (Ideal.span {f}))).obj K) ⟶ K)
        (δ : K ⟶ (_)⟦(1 : ℤ)⟧), Triangle.mk i (f • 𝟙 K) δ ∈ distTriang _ := by
  obtain ⟨a, b, I, hGE, -, hI, ⟨e⟩⟩ := hK
  let q := Ideal.Quotient.mk (Ideal.span {f})
  let c : ((ModuleCat.restrictScalars q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((coextendComplex.{u, u, v} q).obj I) ⟶ I := (NatTrans.mapHomologicalComplex
    (ModuleCat.RestrictionCoextensionAdj.counit' q) (ComplexShape.up ℤ)).app I
  have w : c ≫ (f • 𝟙 I) = 0 := by
    ext1 n
    exact quotientCounit_comp_smul f (I.X n)
  have hS : (ShortComplex.mk c (f • 𝟙 I) w).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      shortExact_quotientCounit f (I.X n) hf
  let T := DerivedCategory.triangleOfSES hS
  let e₁ : _ ≅ T.obj₁ := restrictScalarsDerivedHomModelIso.{u, v} q I a hGE hI e
  let e₂ : K ≅ T.obj₂ := e
  let e₃ : K ≅ T.obj₃ := e
  have h₂ : (f • 𝟙 K) ≫ e₃.hom = e₂.hom ≫ T.mor₂ := by
    change (f • 𝟙 K) ≫ e.hom = e.hom ≫ DerivedCategory.Q.map (f • 𝟙 I)
    rw [Functor.map_smul, DerivedCategory.Q.map_id]
    simp
  exact ⟨e₁.hom ≫ T.mor₁ ≫ e₂.inv, e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished T (DerivedCategory.triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ e₁ e₂ e₃ (by simp) h₂ (by simp [← Functor.map_comp]))⟩

/-- **Stacks Project, Tag 0A7T.**  Let `A` be a Noetherian local ring with a normalized dualizing
complex `K` and let `f` be a nonzerodivisor in the maximal ideal.  Then `A ⧸ (f)` has a normalized
dualizing complex which over `A` is the first vertex of a distinguished triangle on
multiplication by `f` on `K`. -/
@[stacks 0A7T]
theorem exists_distinguishedTriangle_quotient_nonZeroDivisor
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K)
    (f : A) (hf : f ∈ IsLocalRing.maximalIdeal A)
    (hfreg : f ∈ nonZeroDivisors A) :
    letI : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr
      (lt_of_le_of_lt (Ideal.span_le.2 (Set.singleton_subset_iff.mpr hf))
        (inferInstance : (IsLocalRing.maximalIdeal A).IsMaximal).lt_top).ne
    letI : IsLocalRing (A ⧸ Ideal.span {f}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f}))
        Ideal.Quotient.mk_surjective
    ∃ (KB : DerivedCategory (ModuleCat.{max v u} (A ⧸ Ideal.span {f}))),
      IsNormalizedDualizingComplex.{u, v} KB ∧
        ∃ (i : ((ModuleCat.restrictScalars
              (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategory).obj KB ⟶ K)
          (δ : K ⟶ (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (1 : ℤ)).obj
            (((ModuleCat.restrictScalars
              (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategory).obj KB)),
          Triangle.mk i (f • 𝟙 K) δ ∈ distTriang (DerivedCategory (ModuleCat.{max v u} A)) := by
  let _ : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr
    (lt_of_le_of_lt (Ideal.span_le.2 (Set.singleton_subset_iff.mpr hf))
      (inferInstance : (IsLocalRing.maximalIdeal A).IsMaximal).lt_top).ne
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ : IsLocalRing (A ⧸ Ideal.span {f}) := IsLocalRing.of_surjective' q hq
  let _ : IsLocalHom q := IsLocalHom.of_surjective q hq
  exact ⟨(derivedHom.{u, v} q).obj K,
    isNormalizedDualizingComplex_derivedHom q (RingHom.Finite.of_surjective q hq) K hK,
    exists_distinguishedTriangle_nonZeroDivisor.{u, v} K hK.1.finiteInjectiveDimension hfreg⟩

end Dualizing

end
