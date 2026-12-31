/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/NatHorseshoe.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
import Mathlib.CategoryTheory.Abelian.Exact
import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic

/-!
# The horseshoe lemma for injective resolutions indexed by `ℕ`

A short exact sequence of objects in an abelian category with enough injectives has a short exact
sequence of injective resolutions, split in each degree.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_injectiveResolution_shortExact`

## References

* [Stacks Project, Tag 013T](https://stacks.math.columbia.edu/tag/013T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- In degree zero, the isomorphism of a complex that vanishes in negative degrees with the
extension by zero of its restriction to `ℕ` is the inverse of the canonical isomorphism of the
extension. -/
theorem extendRestrictionUpNatIso_hom_f_zero (K : CochainComplex A ℤ) [K.IsStrictlyGE 0]
    (h : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ)) :
    K.extendRestrictionUpNatIso.hom.f 0 =
      (HomologicalComplex.restrictionXIso K ComplexShape.embeddingUpNat h).inv ≫
        (HomologicalComplex.extendXIso (K.restriction ComplexShape.embeddingUpNat)
          ComplexShape.embeddingUpNat h).inv := by
  have hh : h = rfl := rfl
  subst hh
  have hR : ComplexShape.embeddingUpNat.homRestrict K.toExtendRestrictionUpNat = 𝟙 _ :=
    ComplexShape.Embedding.homRestrict_liftExtend _ _ _
  have h1 := congrArg (fun ψ ↦ HomologicalComplex.Hom.f ψ 0) hR
  rw [ComplexShape.Embedding.homRestrict_f _ _
      (rfl : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ)), HomologicalComplex.id_f] at h1
  have h2 := (Iso.eq_inv_comp _).2 h1
  rw [Category.comp_id] at h2
  exact (Iso.eq_comp_inv _).2 h2

namespace InjectiveResolution

variable {X : A}

omit [Abelian A] in
private lemma inv_comp_comp_hom {E S₁ S₂ Y R E' : A} (e : E ≅ S₁) (s₁ : S₁ ≅ X) (s₂ : S₂ ≅ X)
    (r : S₂ ⟶ Y) (t : R ≅ Y) (e' : E' ≅ R) :
    e.inv ≫ ((e.hom ≫ s₁.hom ≫ s₂.inv) ≫ r ≫ t.inv ≫ e'.inv) ≫ e'.hom =
      s₁.hom ≫ s₂.inv ≫ r ≫ t.inv := by
  simp

/-- Restriction to `ℕ` does not change the augmentation `X ⟶ R⁰` of an injective resolution `R` of
`X[0]`. -/
theorem toNatResolution_ι_f_zero
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj X))
    [R.cocomplex.IsStrictlyGE 0] (h : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ)) :
    (toNatResolution R).ι.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ R.ι.f 0 ≫
          (HomologicalComplex.restrictionXIso R.cocomplex ComplexShape.embeddingUpNat h).inv := by
  have hι : (toNatResolution R).ι.f 0 =
      (HomologicalComplex.extendXIso
          ((HomologicalComplex.single A (ComplexShape.up ℕ) 0).obj X)
          ComplexShape.embeddingUpNat h).inv ≫
        ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 h).hom ≫
          R.ι ≫ R.cocomplex.extendRestrictionUpNatIso.hom).f 0 ≫
        (HomologicalComplex.extendXIso (R.cocomplex.restriction ComplexShape.embeddingUpNat)
          ComplexShape.embeddingUpNat h).hom := rfl
  rw [hι, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.extendSingleIso_hom_f _ _ _ _ h,
    CochainComplex.extendRestrictionUpNatIso_hom_f_zero _ h]
  exact inv_comp_comp_hom _ _ _ _ _ _

end InjectiveResolution

end CochainComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The isomorphism of the term of `X[0]` in degree zero with `X` is natural. -/
private theorem singleObjXSelf_naturality {X Y : A} (f : X ⟶ Y) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).hom ≫ f =
      f ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Y).hom := by
  have h := (HomologicalComplex.single_map_f_self (ComplexShape.up ℕ) 0 f).symm.trans
    (CochainComplex.single₀_map_f_zero f)
  rw [← Category.assoc] at h
  exact (Iso.comp_inv_eq _).1 h

/-- A morphism of injective resolutions of `X[0]` and `Y[0]` over `u : X ⟶ Y` restricts to a
morphism of the resolutions indexed by `ℕ` that commutes with the augmentations. -/
private theorem toNatResolution_ι_f_zero_comp {X Y : A} (u : X ⟶ Y)
    {R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj X)}
    {R' : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj Y)}
    [R.cocomplex.IsStrictlyGE 0] [R'.cocomplex.IsStrictlyGE 0] (φ : R.cocomplex ⟶ R'.cocomplex)
    (hf : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ))
    (h : R.ι ≫ φ = (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map u ≫ R'.ι) :
    (CochainComplex.InjectiveResolution.toNatResolution R).ι.f 0 ≫
        (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat).f 0 =
      u ≫ (CochainComplex.InjectiveResolution.toNatResolution R').ι.f 0 := by
  have h0 := congrArg (fun φ ↦ HomologicalComplex.Hom.f φ (0 : ℤ)) h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    Category.assoc] at h0
  rw [CochainComplex.InjectiveResolution.toNatResolution_ι_f_zero _ hf,
    CochainComplex.InjectiveResolution.toNatResolution_ι_f_zero _ hf,
    HomologicalComplex.restrictionMap_f' _ _ hf]
  dsimp only [CochainComplex.single₀, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors, CochainComplex.InjectiveResolution.toNatResolution_cocomplex]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (R.ι.f 0), h0]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 X).hom),
    singleObjXSelf_naturality u]
  exact Category.assoc _ _ _

/-- The restriction to `ℕ` of a short exact sequence of complexes is short exact in each degree. -/
private lemma shortExact_restriction {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    (w : HomologicalComplex.restrictionMap S.f ComplexShape.embeddingUpNat ≫
      HomologicalComplex.restrictionMap S.g ComplexShape.embeddingUpNat = 0) (n : ℕ) :
    (ShortComplex.mk ((HomologicalComplex.restrictionMap S.f ComplexShape.embeddingUpNat).f n)
      ((HomologicalComplex.restrictionMap S.g ComplexShape.embeddingUpNat).f n)
      (congrFun (congrArg HomologicalComplex.Hom.f w) n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS
    (ComplexShape.embeddingUpNat.f n)

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in an abelian category with enough
injectives. There are injective resolutions `J₁`, `J₂`, `J₃` of its terms and a short exact sequence
`0 ⟶ J₁ ⟶ J₂ ⟶ J₃ ⟶ 0` that commutes with the augmentations and splits in each degree. -/
@[stacks 013T "for a short exact sequence of objects, with splittings in each degree"]
theorem exists_injectiveResolution_shortExact [EnoughInjectives A]
    {S : ShortComplex A} (hS : S.ShortExact) :
    ∃ (J₁ : InjectiveResolution S.X₁) (J₂ : InjectiveResolution S.X₂)
      (J₃ : InjectiveResolution S.X₃) (f : J₁.cocomplex ⟶ J₂.cocomplex)
      (g : J₂.cocomplex ⟶ J₃.cocomplex) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      J₁.ι.f 0 ≫ f.f 0 = S.f ≫ J₂.ι.f 0 ∧ J₂.ι.f 0 ≫ g.f 0 = S.g ≫ J₃.ι.f 0 ∧
      ∀ n, ∃ _ : (ShortComplex.mk (f.f n) (g.f n)
        (congrFun (congrArg HomologicalComplex.Hom.f w) n)).Splitting, True := by
  have hf : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) := rfl
  obtain ⟨K₁⟩ := HasInjectiveResolution.out (Z := S.X₁)
  obtain ⟨K₃⟩ := HasInjectiveResolution.out (Z := S.X₃)
  obtain ⟨T₂, f', g', w', ι₂, hse', hge₂, hinj₂, hqi₂, hc₁, hc₂⟩ :=
    hS.exists_quasiIso_shortExact K₁.ι' K₃.ι'
  let R₁ := K₁.toCochainComplexResolution
  let R₃ := K₃.toCochainComplexResolution
  let R₂ : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj S.X₂) :=
    ⟨T₂, (CochainComplex.plus_iff A T₂).2 ⟨0, hge₂⟩, hinj₂, ι₂, hqi₂⟩
  have : R₂.cocomplex.IsStrictlyGE 0 := hge₂
  have hw : HomologicalComplex.restrictionMap f' ComplexShape.embeddingUpNat ≫
      HomologicalComplex.restrictionMap g' ComplexShape.embeddingUpNat = 0 :=
    HomologicalComplex.hom_ext _ _ fun n ↦
      congrFun (congrArg HomologicalComplex.Hom.f w') (ComplexShape.embeddingUpNat.f n)
  have hdeg := shortExact_restriction hse' hw
  refine ⟨R₁.toNatResolution, R₂.toNatResolution, R₃.toNatResolution, _, _, hw,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ hdeg,
    toNatResolution_ι_f_zero_comp S.f (R := R₁) (R' := R₂) f' hf hc₁,
    toNatResolution_ι_f_zero_comp S.g (R := R₂) (R' := R₃) g' hf hc₂, fun n ↦ ?_⟩
  exact ⟨@ShortComplex.ShortExact.splittingOfInjective _ _ _ _ (hdeg n)
    (R₁.toNatResolution.injective n) _, trivial⟩

end CategoryTheory.ShortComplex.ShortExact

end
