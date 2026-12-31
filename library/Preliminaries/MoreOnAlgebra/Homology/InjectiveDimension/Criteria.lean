/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/InjectiveDimension/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Detecting injective amplitude and finite injective dimension

An object of the derived category of modules has injective amplitude in `[a, b]` if and only if
its `Ext` groups vanish in the degrees outside `[a, b]`, and it is enough to test this on the
modules `R/I`. A bounded object has finite injective dimension if its cohomology modules have, or
the terms of a bounded complex that represents it.

## Main results

* `DerivedCategory.exists_injective_iso_Q_obj_of_isGE`: injective representatives.
* `DCAG.InjectiveDimension.hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing`: the
  criterion for injective amplitude.
* `DCAG.InjectiveDimension.hasFiniteInjectiveDimension_of_bounded`: the criteria for finite
  injective dimension.

## Implementation notes

The vanishing of `Ext` outside `[a, b]` is a right orthogonal, so it passes to extensions, finite
products and direct summands.

## References

* [Stacks Project, Tag 0A5T](https://stacks.math.columbia.edu/tag/0A5T)
* [Stacks Project, Tag 0A5V](https://stacks.math.columbia.edu/tag/0A5V)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object of `D(C)` without cohomology below `a` is represented by a complex of injective
objects in degrees `≥ a`, if `C` has enough injectives. -/
theorem exists_injective_iso_Q_obj_of_isGE [EnoughInjectives C] (K : DerivedCategory C) (a : ℤ)
    [K.IsGE a] :
    ∃ (I : CochainComplex C ℤ) (_ : I.IsStrictlyGE a),
      (∀ n, Injective (I.X n)) ∧ Nonempty (K ≅ Q.obj I) := by
  obtain ⟨L, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE K a
  obtain ⟨I, _, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective ⟨L, a, inferInstance⟩ a
  have : QuasiIso f.hom := hf
  exact ⟨((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj, inferInstance,
    fun n ↦ (I.obj.X n).property, ⟨e ≪≫ asIso (Q.map f.hom)⟩⟩

end DerivedCategory

namespace DCAG.InjectiveDimension

universe w v u

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The objects of `C`, placed in the degrees outside `[a, b]`. -/
private def outside (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (a b : ℤ) :
    ObjectProperty (DerivedCategory C) :=
  fun X ↦ ∃ (N : C) (i : ℤ), (i < a ∨ b < i) ∧ X = (DerivedCategory.singleFunctor C i).obj N

/-- `Extⁱ(N, K) = 0` if and only if every morphism to `K` from `N`, placed in degree `i`, is zero.
-/
private lemma subsingleton_ext_iff (N : C) (K : DerivedCategory C) (i : ℤ) :
    Subsingleton (DerivedCategory.Ext ((DerivedCategory.singleFunctor C 0).obj N) K i) ↔
      ∀ f : (DerivedCategory.singleFunctor C i).obj N ⟶ K, f = 0 := by
  let e := ((DerivedCategory.singleFunctors C).shiftIso i 0 i (by lia)).app N
  let E : ((DerivedCategory.singleFunctor C i).obj N ⟶ K) ≃
      ((DerivedCategory.singleFunctor C 0).obj N ⟶ K⟦i⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C) i)).homEquiv.trans
      (e.homCongr (Iso.refl _))
  exact E.subsingleton_congr.symm.trans
    ⟨fun _ f ↦ Subsingleton.elim f 0, fun h ↦ ⟨fun f g ↦ (h f).trans (h g).symm⟩⟩

/-- `K` is right orthogonal to the objects placed outside `[a, b]` if and only if `Extⁱ(N, K) = 0`
for all `N` and all `i ∉ [a, b]`. -/
private lemma rightOrthogonal_outside_iff (K : DerivedCategory C) (a b : ℤ) :
    (outside C a b).rightOrthogonal K ↔ ∀ (N : C) (i : ℤ), i < a ∨ b < i →
      Subsingleton (DerivedCategory.Ext ((DerivedCategory.singleFunctor C 0).obj N) K i) := by
  simp only [subsingleton_ext_iff]
  exact ⟨fun h N i hi f ↦ h f ⟨N, i, hi, rfl⟩, by
    rintro h _ f ⟨N, i, hi, rfl⟩
    exact h N i hi f⟩

/-- If `K` has injective amplitude in `[a, b]`, then `Extⁱ(N, K) = 0` for all `N` and all `i ∉ [a,
b]`. -/
private lemma rightOrthogonal_outside_of_hasInjectiveAmplitude {K : DerivedCategory C} {a b : ℤ}
    (hK : HasInjectiveAmplitude K a b) : (outside C a b).rightOrthogonal K := by
  obtain ⟨I, _, _, hI, ⟨e⟩⟩ := hK
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  rintro _ f ⟨N, i, hi, rfl⟩
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective
    ((CochainComplex.singleFunctor C i).obj N) I (f ≫ e.hom)
  have hg₀ : g = 0 := from_single_hom_ext (IsZero.eq_of_tgt
    (hi.elim (I.isZero_of_isStrictlyGE a i ·) (I.isZero_of_isStrictlyLE b i ·)) _ _)
  rw [← cancel_mono e.hom, zero_comp, ← hg, hg₀, Functor.map_zero]

/-- A morphism to a K-injective complex is homotopic to zero if it is zero in the derived category.
-/
private lemma homotopy_zero_of_Q_map_eq_zero {A B : CochainComplex C ℤ}
    [B.IsKInjective] (f : A ⟶ B) (hf : DerivedCategory.Q.map f = 0) :
    Nonempty (Homotopy f 0) := by
  apply (HomotopyCategory.quotient_map_eq_zero_iff f).1
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ B).injective
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app B)]
  simp only [DerivedCategory.quotientCompQhIso_hom_naturality,
    hf, comp_zero, zero_comp]

/-- If every morphism `N[-n] ⟶ I` in the derived category is zero, then every morphism from `N` to
the cocycles of `I` in degree `n` lifts along the differential. -/
private lemma exists_eq_comp_d_of_single_hom_eq_zero (I : CochainComplex C ℤ)
    [I.IsKInjective] (N : C) (n : ℤ)
    (h : ∀ f : (DerivedCategory.singleFunctor C n).obj N ⟶ DerivedCategory.Q.obj I,
      f = 0) (f : N ⟶ I.X n) (hf : f ≫ I.d n (n + 1) = 0) :
    ∃ g : N ⟶ I.X (n - 1), g ≫ I.d (n - 1) n = f := by
  let φ := mkHomFromSingle f (fun j hj => by
    obtain rfl : j = n + 1 := by simpa only [ComplexShape.up_Rel] using hj.symm
    exact hf)
  obtain ⟨H⟩ := homotopy_zero_of_Q_map_eq_zero φ (h (DerivedCategory.Q.map φ))
  refine ⟨(singleObjXSelf (.up ℤ) n N).inv ≫ H.hom n (n - 1), ?_⟩
  have hh := H.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at hh
  dsimp [φ] at hh
  simpa only [mkHomFromSingle_f, single_obj_d, zero_comp, zero_f, zero_add, add_zero,
    Iso.inv_hom_id_assoc, Category.assoc] using
      congrArg (fun g => (singleObjXSelf (.up ℤ) n N).inv ≫ g) hh.symm

/-- If `e : F ⋙ H ≅ H'` and `F.map f = 0`, then `H'.map f = 0`. -/
private lemma map_eq_zero_of_iso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [HasZeroMorphisms B] [HasZeroMorphisms D] {F : A ⥤ B} {H : B ⥤ D} [H.PreservesZeroMorphisms]
    {H' : A ⥤ D} (e : F ⋙ H ≅ H') {X Y : A} {f : X ⟶ Y} (h : F.map f = 0) : H'.map f = 0 := by
  rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, Functor.comp_map, h, Functor.map_zero,
    zero_comp, comp_zero]

private lemma hom_homology_eq_zero_of_single_hom_eq_zero (I : CochainComplex C ℤ)
    (P : C) [Projective P] (n : ℤ)
    (h : ∀ f : (DerivedCategory.singleFunctor C n).obj P ⟶ DerivedCategory.Q.obj I,
      f = 0) (f : P ⟶ I.homology n) : f = 0 := by
  let g := Projective.factorThru f (I.homologyπ n)
  let φ := mkHomFromSingle (g ≫ I.iCycles n) (fun j _ => by simp)
  have hφ : homologyMap φ n = 0 :=
    map_eq_zero_of_iso (DerivedCategory.homologyFunctorFactors C n) (h (DerivedCategory.Q.map φ))
  have hc : (singleObjCyclesSelfIso (.up ℤ) n P).inv ≫ cyclesMap φ n = g := by
    rw [← cancel_mono (I.iCycles n), Category.assoc, cyclesMap_i]
    dsimp [φ]
    simp only [mkHomFromSingle_f, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles,
      Iso.inv_hom_id, Category.id_comp]
  rw [← Projective.factorThru_comp f (I.homologyπ n)]
  change g ≫ I.homologyπ n = 0
  rw [← hc, Category.assoc, ← homologyπ_naturality, hφ, comp_zero, comp_zero]

omit [HasDerivedCategory C] in
/-- In a short exact sequence with injective middle term, `Ext¹(N, X₁) = 0` if every morphism `N ⟶
X₃` lifts to `X₂`. -/
private lemma ext_one_eq_zero_of_surjective (S : ShortComplex C) (hS : S.ShortExact)
    [HasExt C] [Injective S.X₂] (N : C)
    (h : ∀ f : N ⟶ S.X₃, ∃ g : N ⟶ S.X₂, g ≫ S.g = f)
    (x : Abelian.Ext N S.X₁ 1) : x = 0 := by
  obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ N hS x
    (Abelian.Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
  obtain ⟨g, hg⟩ := h (Abelian.Ext.addEquiv₀ y)
  rw [← Abelian.Ext.mk₀_addEquiv₀_apply y, ← hg, ← Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]

/-- If every morphism from `N`, placed in degree `b + 1`, to `I` is zero, then every morphism from
`N` to `Iᵇ/Zᵇ` lifts to `Iᵇ`. -/
private lemma exists_lift_cokernel_cycles (I : CochainComplex C ℤ) [I.IsKInjective]
    (N : C) (b : ℤ)
    (h : ∀ f : (DerivedCategory.singleFunctor C (b + 1)).obj N ⟶ DerivedCategory.Q.obj I,
      f = 0) (f : N ⟶ cokernel (I.iCycles b)) :
    ∃ g : N ⟶ I.X b, g ≫ cokernel.π (I.iCycles b) = f := by
  let c := cokernel.desc (I.iCycles b) (I.d b (b + 1)) (I.iCycles_d b (b + 1))
  have hc : cokernel.π (I.iCycles b) ≫ c = I.d b (b + 1) := cokernel.π_desc ..
  have : Mono c :=
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (I.iCycles b) (I.d b (b + 1)) (I.iCycles_d ..))
      (I.cyclesIsKernel b (b + 1) (by simp))).mono_cokernelDesc
  have hd : c ≫ I.d (b + 1) (b + 1 + 1) = 0 := by
    rw [← cancel_epi (cokernel.π (I.iCycles b)), ← Category.assoc, hc,
      I.d_comp_d, comp_zero]
  obtain ⟨g, hg⟩ := exists_eq_comp_d_of_single_hom_eq_zero I N (b + 1) h
    (f ≫ c) (by rw [Category.assoc, hd, comp_zero])
  have hbb : b + 1 - 1 = b := by lia
  refine ⟨g ≫ (I.XIsoOfEq hbb).hom, ?_⟩
  rw [← cancel_mono c, Category.assoc, Category.assoc, hc]
  simpa using hg

/-- A complex of injective objects in degrees `≥ a`, exact above `b`, has injective amplitude in
`[a, b]` if its cocycles in degree `b` are injective. -/
private lemma hasInjectiveAmplitude_of_injective_cycles (I : CochainComplex C ℤ)
    (a b : ℤ) [I.IsStrictlyGE a] [I.IsLE b] [∀ n, Injective (I.X n)]
    [Injective (I.cycles b)] :
    HasInjectiveAmplitude (DerivedCategory.Q.obj I) a b := by
  refine ⟨I.truncLE b, inferInstance, inferInstance, ?_,
    ⟨(asIso (DerivedCategory.Q.map (I.ιTruncLE b))).symm⟩⟩
  intro n
  rcases lt_trichotomy n b with hn | rfl | hn
  · exact Injective.of_iso (I.truncLEXIso b n hn).symm inferInstance
  · exact Injective.of_iso (I.truncLEXIsoCycles n).symm inferInstance
  · exact ((I.truncLE b).isZero_of_isStrictlyLE b n hn).injective


/-- If `M` has injective dimension at most `d` and is placed in a degree of `[a, b]`, then its `Ext`
groups vanish outside `[a, b + d]`. -/
private lemma rightOrthogonal_outside_singleFunctor_obj (M : C) (d : ℕ)
    [HasInjectiveDimensionLE M d] {i a b : ℤ}
    (hi : i ∈ Set.Icc a b) :
    (outside C a (b + d)).rightOrthogonal ((DerivedCategory.singleFunctor C i).obj M) := by
  obtain ⟨hai, hib⟩ := hi
  rintro _ f ⟨N, j, hj, rfl⟩
  rcases hj with hj | hj
  · exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f j i (by lia) inferInstance
      inferInstance
  · have : HasExt C := HasExt.standard C
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := j - i) (by lia)
    have := HasInjectiveDimensionLT.subsingleton M (d + 1) n (by lia) N
    let F := DerivedCategory.singleFunctors C
    let e : ((F.functor i).obj M)⟦j⟧ ≅ ((F.functor 0).obj M)⟦(n : ℤ)⟧ :=
      (F.shiftIso j (i - j) i (by lia)).app M ≪≫ ((F.shiftIso n (i - j) 0 (by lia)).app M).symm
    exact (subsingleton_ext_iff N _ j).1 (((Iso.refl _).homCongr e).subsingleton_congr.2
      (Abelian.Ext.homEquiv (X := N) (Y := M)).symm.subsingleton) f

/-- The vanishing of `Ext` outside `[a, b]` passes to finite products, extensions and direct
summands. -/
private lemma rightOrthogonal_outside_of_extension
    {P : ObjectProperty (DerivedCategory C)} {a b : ℤ}
    (hP : P ≤ (outside C a b).rightOrthogonal) (n : ℕ) :
    (P.binaryProductsClosure.extensionProductIter n).retractClosure ≤
      (outside C a b).rightOrthogonal := by
  have : (outside C a b).rightOrthogonal.IsClosedUnderBinaryProducts :=
    ObjectProperty.isClosedUnderBinaryProducts_of_prop_prod _ fun X Y hX hY Z f hZ ↦
      prod.hom_ext (by simp [hX (f ≫ prod.fst) hZ]) (by simp [hY (f ≫ prod.snd) hZ])
  have : (outside C a b).rightOrthogonal.IsStableUnderRetracts :=
    ⟨fun r hY Z f hZ ↦ by
      rw [← Category.comp_id f, ← r.retract, ← Category.assoc, hY (f ≫ r.i) hZ, zero_comp]⟩
  exact (ObjectProperty.retractClosure_le_iff _ _).2
    (ObjectProperty.extensionProductIter_le_of_isTriangulatedClosed₂ _
      ((ObjectProperty.binaryProductsClosure_le_iff ..).2 hP) n)

/-- An object of injective amplitude in `[a, b]` has no cohomology below `a`. -/
lemma isGE_of_hasInjectiveAmplitude (K : DerivedCategory C) (a b : ℤ)
    (hK : HasInjectiveAmplitude K a b) : K.IsGE a := by
  obtain ⟨I, _, _, _, ⟨e⟩⟩ := hK
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a

end

section Modules

variable {R : Type u} [CommRing R] [Small.{v} R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- If every morphism from `R`, placed in degree `n`, to `K` is zero, then `Hⁿ(K) = 0`. -/
private lemma isZero_homology_of_quotient_hom_eq_zero (K : DerivedCategory (ModuleCat.{v} R))
    (n : ℤ) (h : ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{v} R) n).obj
      (ModuleCat.of R (Shrink.{v} (R ⧸ (⊥ : Ideal R)))) ⟶ K, f = 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj K) := by
  let e := (Shrink.linearEquiv R (R ⧸ (⊥ : Ideal R))).trans (Submodule.quotEquivOfEqBot _ rfl)
  have : Module.Projective R (Shrink.{v} (R ⧸ (⊥ : Ideal R))) := .of_equiv e.symm
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let g := ModuleCat.ofHom ((LinearMap.toSpanSingleton R _ x).comp e.toLinearMap)
  have hg : g = 0 := (DerivedCategory.homologyFromSingleAddEquiv _ K n).symm.injective
    ((h _).trans (map_zero _).symm)
  simpa [g] using congr($hg (e.symm 1))

/-- Let `I` be a K-injective complex with `Iᵇ` injective. The cocycles in degree `b` are injective
if `Extᵇ⁺¹(R/J, I) = 0` for all ideals `J`. -/
private lemma injective_cycles_of_quotient_hom_eq_zero
    (I : CochainComplex (ModuleCat.{v} R) ℤ) [I.IsKInjective] (b : ℤ) [Injective (I.X b)]
    (h : ∀ (J : Ideal R) (f : (DerivedCategory.singleFunctor (ModuleCat.{v} R) (b + 1)).obj
        (ModuleCat.of R (Shrink.{v} (R ⧸ J))) ⟶ DerivedCategory.Q.obj I), f = 0) :
    Injective (I.cycles b) := by
  let S := ShortComplex.mk (I.iCycles b) (cokernel.π (I.iCycles b)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _) }
  exact (ModuleCat.injective_iff_subsingleton_ext_quotient_one _).2 fun J ↦
    subsingleton_of_forall_eq 0
      (ext_one_eq_zero_of_surjective S hS _ (exists_lift_cokernel_cycles I _ b (h J)))

/-- If `Extⁿ(R/J, K) = 0` for all ideals `J` and all `n ∉ [a, b]`, then `K` has injective amplitude
in `[a, b]`. -/
private lemma hasInjectiveAmplitude_of_quotient_hom_eq_zero (K : DerivedCategory (ModuleCat.{v} R))
    (a b : ℤ) (h : ∀ (J : Ideal R) (n : ℤ), n < a ∨ b < n →
      ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{v} R) n).obj
        (ModuleCat.of R (Shrink.{v} (R ⧸ J))) ⟶ K, f = 0) :
    HasInjectiveAmplitude K a b := by
  have hz (n : ℤ) (hn : n < a ∨ b < n) := isZero_homology_of_quotient_hom_eq_zero K n (h ⊥ n hn)
  have : K.IsGE a := (K.isGE_iff a).2 fun n hn ↦ hz n (.inl hn)
  have : K.IsLE b := (K.isLE_iff b).2 fun n hn ↦ hz n (.inr hn)
  obtain ⟨I, _, hI, ⟨e⟩⟩ := K.exists_injective_iso_Q_obj_of_isGE a
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  have : I.IsLE b := (DerivedCategory.isLE_Q_obj_iff ..).1
    (DerivedCategory.TStructure.t.isLE_of_iso e b)
  have : Injective (I.cycles b) := injective_cycles_of_quotient_hom_eq_zero I b fun J f ↦ by
    rw [← cancel_mono e.inv, zero_comp]
    exact h J (b + 1) (.inr (by lia)) _
  obtain ⟨T, hTa, hTb, hT, ⟨eT⟩⟩ := hasInjectiveAmplitude_of_injective_cycles I a b
  exact ⟨T, hTa, hTb, hT, ⟨e ≪≫ eT⟩⟩

/-- `K` has injective amplitude in `[a, b]` if and only if its `Ext` groups vanish outside `[a, b]`.
-/
private lemma hasInjectiveAmplitude_iff_rightOrthogonal (K : DerivedCategory (ModuleCat.{v} R))
    (a b : ℤ) :
    HasInjectiveAmplitude K a b ↔ (outside (ModuleCat.{v} R) a b).rightOrthogonal K :=
  ⟨rightOrthogonal_outside_of_hasInjectiveAmplitude, fun h ↦
    hasInjectiveAmplitude_of_quotient_hom_eq_zero K a b fun _ n hn f ↦ h f ⟨_, n, hn, rfl⟩⟩

/-- The following are equivalent for `K` in `D(R)`: `K` has injective amplitude in `[a, b]`;
`Extⁱ(N, K) = 0` for all modules `N` and all `i ∉ [a, b]`; the same for all `N = R/I`. -/
@[stacks 0A5T, ega "0 17.2.1" "partial"]
theorem hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) :
    (HasInjectiveAmplitude K a b ↔
      ∀ (N : ModuleCat.{v} R) (i : ℤ), i < a ∨ b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) K i)) ∧
    ((∀ (N : ModuleCat.{v} R) (i : ℤ), i < a ∨ b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) K i)) ↔
      ∀ (I : Ideal R) (i : ℤ), i < a ∨ b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
              (ModuleCat.of R (Shrink.{v} (R ⧸ I)))) K i)) := by
  rw [← rightOrthogonal_outside_iff, ← hasInjectiveAmplitude_iff_rightOrthogonal]
  refine ⟨Iff.rfl, fun h I ↦ (rightOrthogonal_outside_iff K a b).1
    ((hasInjectiveAmplitude_iff_rightOrthogonal K a b).1 h) _, fun h ↦ ?_⟩
  exact hasInjectiveAmplitude_of_quotient_hom_eq_zero K a b fun J n hn ↦
    (subsingleton_ext_iff _ K n).1 (h J n hn)

omit [Small.{v} R] [HasDerivedCategory (ModuleCat.{v} R)] in
/-- Finitely many modules of finite injective dimension have a common bound for it. -/
private lemma exists_injectiveDimensionLE_retractClosure (X : ℤ → ModuleCat.{v} R) (a b : ℤ)
    (hX : ∀ i, ∃ n : ℕ, HasInjectiveDimensionLE (X i) n) :
    ∃ d : ℕ, ∀ i ∈ Set.Icc a b, (ObjectProperty.binaryProductsClosure
      fun M : ModuleCat.{v} R ↦ HasInjectiveDimensionLE M d).retractClosure (X i) := by
  choose n hn using hX
  refine ⟨(Finset.Icc a b).sup n, fun i hi ↦ ObjectProperty.le_retractClosure _ _
    (ObjectProperty.le_limitsClosure _ _ _ ?_)⟩
  have := hn i
  exact hasInjectiveDimensionLT_of_ge (X i) (n i + 1) _
    (Nat.succ_le_succ (Finset.le_sup (f := n) (Finset.mem_Icc.2 hi)))

/-- An iterated extension of modules of injective dimension at most `d`, placed in the degrees `[a,
b]`, has injective amplitude in `[a, b + d]`. -/
private lemma hasInjectiveAmplitude_of_extension {K : DerivedCategory (ModuleCat.{v} R)}
    {a b : ℤ} {d n : ℕ}
    (hK : ((⨆ i ∈ Set.Icc a b, (ObjectProperty.map
      (fun M : ModuleCat.{v} R ↦ HasInjectiveDimensionLE M d) (DerivedCategory.singleFunctor
        (ModuleCat.{v} R) i))).binaryProductsClosure.extensionProductIter n).retractClosure K) :
    HasInjectiveAmplitude K a (b + d) := by
  refine (hasInjectiveAmplitude_iff_rightOrthogonal K a _).2
    (rightOrthogonal_outside_of_extension (iSup₂_le fun i hi ↦ ?_) n _ hK)
  rintro X ⟨M, hM, ⟨e⟩⟩
  exact ObjectProperty.prop_of_iso _ e (rightOrthogonal_outside_singleFunctor_obj M d hi)

/-- A bounded `K` in `D(R)` has finite injective dimension if each `Hⁱ(K)` has, or if `K` is
represented by a bounded complex whose terms have. -/
@[stacks 0A5V]
theorem hasFiniteInjectiveDimension_of_bounded (K : DerivedCategory (ModuleCat.{v} R)) :
    ((∃ a b : ℤ, K.IsGE a ∧ K.IsLE b) →
      (∀ i : ℤ, ∃ n : ℕ,
        HasInjectiveDimensionLE
          ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K) n) →
      HasFiniteInjectiveDimension K) ∧
    (∀ (L : CochainComplex (ModuleCat.{v} R) ℤ),
      Nonempty (DerivedCategory.Q.obj L ≅ K) →
      (∃ a b : ℤ, L.IsStrictlyGE a ∧ L.IsStrictlyLE b) →
      (∀ i : ℤ, ∃ n : ℕ, HasInjectiveDimensionLE (L.X i) n) →
      HasFiniteInjectiveDimension K) := by
  constructor
  · rintro ⟨a, b, _, _⟩ hH
    have : K.IsLE (max a b) :=
      DerivedCategory.TStructure.t.isLE_of_le K b _ (le_max_right _ _)
    obtain ⟨d, hd⟩ := exists_injectiveDimensionLE_retractClosure _ a (max a b) hH
    exact ⟨a, _, hasInjectiveAmplitude_of_extension
      ((DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
        _ (le_max_left a b)).1 K hd)⟩
  · rintro L ⟨e⟩ ⟨a, b, _, _⟩ hL
    have : L.IsStrictlyLE (max a b) := L.isStrictlyLE_of_le b _ (le_max_right _ _)
    obtain ⟨d, hd⟩ := exists_injectiveDimensionLE_retractClosure _ a (max a b) hL
    obtain ⟨I, hIa, hIb, hI, ⟨eI⟩⟩ := hasInjectiveAmplitude_of_extension
      ((DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
        _ (le_max_left a b)).2 L hd)
    exact ⟨a, _, I, hIa, hIb, hI, ⟨e.symm ≪≫ eI⟩⟩

end Modules

end DCAG.InjectiveDimension
