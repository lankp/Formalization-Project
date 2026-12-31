/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/CartanEilenbergResolutions/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The horseshoe lemma

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in an abelian category. Given injective
resolutions `T₁` of `X₁` and `T₃` of `X₃`, there is an injective resolution of `X₂` which is an
extension of `T₃` by `T₁`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_quasiIso_shortExact`: the horseshoe lemma.

## References

* [Stacks, Tag 013T]
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex

variable {T₁ T₃ : CochainComplex C ℤ}

/-- The sequence `0 ⟶ T₁ ⟶ T ⟶ T₃ ⟶ 0` of the twist `T` of `T₁` by `T₃` is short exact. -/
@[sga "4 XVII 5.5.25.2" "more general"]
private lemma shortExact_twist (φ : T₃ ⟶ T₁⟦(1 : ℤ)⟧) :
    (ShortComplex.mk _ _ (twistι_comp_twistπ φ)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun _ ↦ ShortComplex.Splitting.shortExact
    { r := biprod.fst, s := biprod.inr, f_r := by simp, s_g := by simp, id := by simp }

private lemma isStrictlyGE_twist (φ : T₃ ⟶ T₁⟦(1 : ℤ)⟧) (n : ℤ) [T₁.IsStrictlyGE n]
    [T₃.IsStrictlyGE n] : (twist φ).IsStrictlyGE n :=
  (isStrictlyGE_iff _ _).2 fun i hi ↦ (biprod_isZero_iff _ _).2
    ⟨T₁.isZero_of_isStrictlyGE n i hi, T₃.isZero_of_isStrictlyGE n i hi⟩

/-- Let `ι : X[0] ⟶ T₃` be a quasi-isomorphism and `T₁` a complex of injective objects in degrees
`≥ 0`. A cocycle `v : X ⟶ T₁¹` is, up to sign and a coboundary, the restriction to `X` of a morphism
`T₃ ⟶ T₁⟦1⟧`. -/
private lemma exists_hom_shift [T₁.IsStrictlyGE 0] [∀ q, Injective (T₁.X q)] {X : C}
    (ι : (single C (ComplexShape.up ℤ) 0).obj X ⟶ T₃) [QuasiIso ι] (v : X ⟶ T₁.X 1)
    (hv : v ≫ T₁.d 1 2 = 0) :
    ∃ (φ : T₃ ⟶ T₁⟦(1 : ℤ)⟧) (k : X ⟶ T₁.X 0),
      (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ ι.f 0 ≫ φ.f 0 = k ≫ T₁.d 0 1 - v := by
  have (n : ℤ) : Injective ((T₁⟦(1 : ℤ)⟧).X n) := inferInstanceAs (Injective (T₁.X (n + 1)))
  have : (T₁⟦(1 : ℤ)⟧).IsStrictlyGE (-1) := T₁.isStrictlyGE_shift 0 1 (-1) (by ring)
  have : (T₁⟦(1 : ℤ)⟧).IsKInjective := isKInjective_of_injective _ (-1)
  obtain ⟨φ, ⟨h⟩⟩ := (IsKInjective.exists_factorization_of_quasiIso ι
    (mkHomFromSingle (K := T₁⟦(1 : ℤ)⟧) (j := (0 : ℤ)) (-v) fun m hm ↦ by
      obtain rfl : m = 1 := by simpa using hm.symm
      simp [shiftFunctor_obj_d', hv])).1
  refine ⟨φ, -((singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ h.hom 0 (-1)), ?_⟩
  have hc := h.comm 0
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp), single_obj_d, zero_comp, zero_add,
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), mkHomFromSingle_f, comp_f] at hc
  rw [hc]
  simp [shiftFunctor_obj_d', sub_eq_add_neg]

/-- A pair `a : X ⟶ T₁⁰`, `b : X ⟶ T₃⁰` with `d a + φ b = 0` and `d b = 0` is a morphism from `X[0]`
to the twist of `T₁` by `T₃` along `φ`. -/
private lemma exists_hom_twist (φ : T₃ ⟶ T₁⟦(1 : ℤ)⟧) {X : C} (a : X ⟶ T₁.X 0) (b : X ⟶ T₃.X 0)
    (ha : a ≫ T₁.d 0 1 + (b ≫ φ.f 0 : X ⟶ T₁.X 1) = 0) (hb : b ≫ T₃.d 0 1 = 0) :
    ∃ ι : (single C (ComplexShape.up ℤ) 0).obj X ⟶ twist φ,
      ι.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫ biprod.lift a b :=
  ⟨mkHomFromSingle _ fun m hm ↦ by
    obtain rfl : m = 0 + 1 := hm.symm
    rw [twist_d]
    refine biprod.hom_ext _ _ ?_ ?_
    · simpa using ha
    · simpa using hb, mkHomFromSingle_f _ _⟩

end CochainComplex

namespace CategoryTheory.ShortComplex.ShortExact

open CochainComplex

variable {S : ShortComplex C} (hS : S.ShortExact) {T₁ T₃ : CochainComplex C ℤ}
  [T₁.IsStrictlyGE 0] [∀ q, Injective (T₁.X q)]
  (ι₁ : (single C (ComplexShape.up ℤ) 0).obj S.X₁ ⟶ T₁)
  (ι₃ : (single C (ComplexShape.up ℤ) 0).obj S.X₃ ⟶ T₃)

include hS

/-- The twist `T₃ ⟶ T₁⟦1⟧` of the horseshoe lemma, with the component `X₂ ⟶ T₁⁰` of the
augmentation. -/
private lemma exists_hom_shift_of_quasiIso [_root_.QuasiIso ι₃] :
    ∃ (φ : T₃ ⟶ T₁⟦(1 : ℤ)⟧) (a : S.X₂ ⟶ T₁.X 0),
      S.f ≫ a = (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).inv ≫ ι₁.f 0 ∧
      a ≫ T₁.d 0 1 + ((S.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₃).inv ≫ ι₃.f 0) ≫
        φ.f 0 : S.X₂ ⟶ T₁.X 1) = 0 := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨α, hα⟩ := Injective.factors
    ((singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) S.X₁).inv ≫ ι₁.f 0) S.f
  obtain ⟨v, hv⟩ : ∃ v : S.X₃ ⟶ T₁.X 1, S.g ≫ v = α ≫ T₁.d 0 1 :=
    hS.exact.desc' _ (by rw [reassoc_of% hα, ι₁.comm, single_obj_d, zero_comp, comp_zero])
  obtain ⟨φ, k, hk⟩ := exists_hom_shift ι₃ v <| by
    rw [← cancel_epi S.g, comp_zero, reassoc_of% hv, d_comp_d, comp_zero]
  refine ⟨φ, α - S.g ≫ k, by simp [hα], ?_⟩
  simp only [Category.assoc, hk, Preadditive.sub_comp, Preadditive.comp_sub, hv]
  abel

/-- **Horseshoe lemma**. Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in an abelian
category, and let `ι₁ : X₁[0] ⟶ T₁` and `ι₃ : X₃[0] ⟶ T₃` be quasi-isomorphisms to complexes of
injective objects in degrees `≥ 0`. There are such a quasi-isomorphism `ι₂ : X₂[0] ⟶ T₂` and a short
exact sequence `0 ⟶ T₁ ⟶ T₂ ⟶ T₃ ⟶ 0` that commutes with `ι₁`, `ι₂` and `ι₃`. -/
@[stacks 013T "for a short exact sequence of objects, with the outer resolutions given"]
theorem exists_quasiIso_shortExact [T₃.IsStrictlyGE 0] [∀ q, Injective (T₃.X q)]
    [_root_.QuasiIso ι₁] [_root_.QuasiIso ι₃] :
    ∃ (T₂ : CochainComplex C ℤ) (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (w : f ≫ g = 0)
      (ι₂ : (single C (ComplexShape.up ℤ) 0).obj S.X₂ ⟶ T₂),
      (ShortComplex.mk f g w).ShortExact ∧ T₂.IsStrictlyGE 0 ∧ (∀ q, Injective (T₂.X q)) ∧
        _root_.QuasiIso ι₂ ∧ ι₁ ≫ f = (single C (ComplexShape.up ℤ) 0).map S.f ≫ ι₂ ∧
        ι₂ ≫ g = (single C (ComplexShape.up ℤ) 0).map S.g ≫ ι₃ := by
  obtain ⟨φ, a, ha, hφ⟩ := hS.exists_hom_shift_of_quasiIso ι₁ ι₃
  obtain ⟨ι₂, hι₂⟩ := exists_hom_twist φ a _ hφ (by simp [ι₃.comm])
  have h₁ : ι₁ ≫ twistι φ = (single C (ComplexShape.up ℤ) 0).map S.f ≫ ι₂ := by
    apply from_single_hom_ext
    rw [comp_f, comp_f, hι₂, single_map_f_self]
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [ha]
  have h₂ : ι₂ ≫ twistπ φ = (single C (ComplexShape.up ℤ) 0).map S.g ≫ ι₃ := by
    apply from_single_hom_ext
    rw [comp_f, comp_f, hι₂, single_map_f_self]
    simp
  refine ⟨twist φ, twistι φ, twistπ φ, twistι_comp_twistπ φ, ι₂, shortExact_twist φ,
    isStrictlyGE_twist φ 0, fun q ↦ inferInstanceAs (Injective (T₁.X q ⊞ T₃.X q)), ?_, h₁, h₂⟩
  exact DCAG.TotalComplexQuasiIso.quasiIso_τ₂ (S₁ := S.map (single C (ComplexShape.up ℤ) 0))
    (S₂ := ShortComplex.mk _ _ (twistι_comp_twistπ φ))
    { τ₁ := ι₁, τ₂ := ι₂, τ₃ := ι₃, comm₁₂ := h₁, comm₂₃ := h₂ }
    (hS.map_of_exact _) (shortExact_twist φ)

end CategoryTheory.ShortComplex.ShortExact

end
