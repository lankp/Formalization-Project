/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/Homothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Biduality

/-!
# The homothety of a dualizing complex is an isomorphism

Let `R` be a commutative ring and `ω` an object of `D(R)` that is represented by a bounded below
complex `I` of injectives. If the map of complexes `R ⟶ Hom(I, I)` that sends `a` to `a • 𝟙` is a
quasi-isomorphism, the homothety `R ⟶ RHom_R(ω, ω)` is an isomorphism. So it is one for a dualizing
complex.

## Main definitions

* `Dualizing.homothetyModel` and `Dualizing.homothetyAddGrp`: the map of complexes, of modules and
  of abelian groups.

## Main results

* `Dualizing.quasiIso_homothetyModel_iff`: the first is a quasi-isomorphism if and only if the map
  of `Dualizing.IsDualizingComplex` is.
* `Dualizing.homothetyModel_precomp`: its composition with the restriction along `P ⟶ I`.
* `Dualizing.isIso_derivedHomothety_of_injectiveRepresentative`: the first statement above.
* `Dualizing.isIso_derivedHomothety_of_isDualizingComplex`: the statement for dualizing complexes.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A62](https://stacks.math.columbia.edu/tag/0A62)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

attribute [local instance] HasDerivedCategory.standard

universe w

namespace Dualizing

variable {R : Type w} [CommRing R]

/-- The morphism `R ⟶ Hom(I, I)` of complexes of modules that sends `a` to `a • 𝟙`. -/
def homothetyModel (I : CochainComplex (ModuleCat.{w} R) ℤ) :
    (CochainComplex.singleFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R) ⟶
      CochainComplex.HomComplexR R I I :=
  mkHomFromSingle
    (ModuleCat.ofHom
      { toFun := fun a ↦ a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)
        map_add' _ _ := by simp [add_smul]
        map_smul' _ _ := by simp [smul_smul] })
    (fun k hk ↦ by
      obtain rfl : (1 : ℤ) = k := by simpa using hk
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change CochainComplex.HomComplex.δ 0 1
        (a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) = 0
      simp)

/-- In degree zero the morphism `homothetyModel I` sends `a` to `a • 𝟙`. -/
@[simp]
theorem homothetyModel_f_zero_apply (I : CochainComplex (ModuleCat.{w} R) ℤ)
    (a : ((CochainComplex.singleFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)).X 0) :
    ((homothetyModel I).f 0).hom a =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).hom.hom a) •
        CochainComplex.HomComplex.Cochain.ofHom (𝟙 I) :=
  rfl

/-- The morphism `R ⟶ Hom(I, I)` of complexes of abelian groups that sends `a` to `a • 𝟙`. -/
def homothetyAddGrp (I : CochainComplex (ModuleCat.{w} R) ℤ) :
    (CochainComplex.singleFunctor AddCommGrpCat 0).obj (AddCommGrpCat.of R) ⟶
      CochainComplex.HomComplex I I :=
  mkHomFromSingle
    (AddCommGrpCat.ofHom
      { toFun := fun a ↦ a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)
        map_zero' := by ext; simp
        map_add' _ _ := by ext; simp [add_smul] })
    (fun k hk ↦ by
      obtain rfl : (1 : ℤ) = k := by simpa using hk
      ext a
      change CochainComplex.HomComplex.δ 0 1
        (a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) = 0
      simp)

/-- In degree zero the morphism `homothetyAddGrp I` sends `a` to `a • 𝟙`. -/
@[simp]
theorem homothetyAddGrp_f_zero_apply (I : CochainComplex (ModuleCat.{w} R) ℤ)
    (a : ((CochainComplex.singleFunctor AddCommGrpCat 0).obj (AddCommGrpCat.of R)).X 0) :
    ((homothetyAddGrp I).f 0).hom a =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (AddCommGrpCat.of R)).hom.hom a) •
        CochainComplex.HomComplex.Cochain.ofHom (𝟙 I) :=
  rfl

/-- Let `F` be a functor that preserves homology and reflects isomorphisms, and `s` a
quasi-isomorphism. Then `φ` is a quasi-isomorphism if and only if `s` followed by `F(φ)` is. -/
private theorem quasiIso_iff_of_comp_map {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    [F.ReflectsIsomorphisms]
    {K L : CochainComplex C ℤ} {A : CochainComplex D ℤ} (φ : K ⟶ L)
    (s : A ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) [QuasiIso s]
    (g : A ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (hg : s ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ = g) :
    QuasiIso φ ↔ QuasiIso g := by
  rw [← hg, quasiIso_iff_comp_left, quasiIso_map_iff_of_preservesHomology]

/-- The map `homothetyAddGrp I` is a quasi-isomorphism if and only if `homothety I`, its lift to a
larger universe, is. -/
theorem quasiIso_homothetyAddGrp_iff (I : CochainComplex (ModuleCat.{w} R) ℤ) :
    QuasiIso (homothetyAddGrp I) ↔ QuasiIso (homothety I) := by
  refine quasiIso_iff_of_comp_map AddCommGrpCat.uliftFunctor.{w, w} _
    (((Functor.mapCochainComplexSingleFunctor _ 0).app (AddCommGrpCat.of R)).inv) _ ?_
  apply from_single_hom_ext
  ext a
  rfl

/-- The map `homothetyModel I` is a quasi-isomorphism if and only if `homothety I` is. -/
theorem quasiIso_homothetyModel_iff (I : CochainComplex (ModuleCat.{w} R) ℤ) :
    QuasiIso (homothetyModel I) ↔ QuasiIso (homothety I) := by
  rw [← quasiIso_homothetyAddGrp_iff]
  refine quasiIso_iff_of_comp_map (forget₂ (ModuleCat.{w} R) AddCommGrpCat) _
    (((Functor.mapCochainComplexSingleFunctor _ 0).app (ModuleCat.of R R)).inv) _ ?_
  apply from_single_hom_ext
  ext a
  rfl

/-- The isomorphism of the tensor product of the unit and a complex with the complex sends `a ⊗ x`
to `a x`. -/
theorem singleUnitorTensor_apply (I : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ)
    (a : (𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)).X 0) (x : I.X n) :
    ((λ_ I).hom.f n).hom ((ιTensorObj _ I 0 n n (zero_add n)).hom (a ⊗ₜ[R] x)) =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{w} R))).hom.hom a) • x := by
  have h : (λ_ I).inv.f n = (λ_ (I.X n)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{w} R))).inv ▷ I.X n) ≫
        ιTensorObj (𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)) I 0 n n (zero_add n) :=
    leftUnitor'_inv I n
  have hh : ιTensorObj (𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)) I 0 n n (zero_add n) ≫
        (λ_ I).hom.f n =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{w} R))).hom ▷ I.X n) ≫
        (λ_ (I.X n)).hom := by
    apply (cancel_epi ((λ_ (I.X n)).inv ≫
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{w} R))).inv ▷ I.X n))).mp
    simp only [Category.assoc]
    rw [← reassoc_of% h]
    simp
  exact ConcreteCategory.congr_hom hh (a ⊗ₜ[R] x)

/-- Let `f : P ⟶ I`. The map `homothetyModel I`, followed by the restriction along `f`, sends `a` to
`a • f`. It is the transpose of the identity of `R ⊗ P`, followed by the morphism `R ⊗ P = P ⟶ I`.
-/
theorem homothetyModel_precomp {P I : CochainComplex (ModuleCat.{w} R) ℤ} (f : P ⟶ I) :
    homothetyModel I ≫ DCAG.HomComplex.TensorHomMap.precomp R P I I f =
      DCAG.HomComplex.TensorHomMap.Phi R (𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)) P ≫
        DCAG.HomComplex.TensorHomMap.postcomp R P ((𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)) ⊗ P)
          I
          ((λ_ P).hom ≫ f) := by
  apply from_single_hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (CochainComplex.HomComplex.Cochain.ofHom f).comp
      (((singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).hom.hom a) •
        CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) (zero_add 0) =
    (DCAG.HomComplex.TensorHomMap.Phiv R (𝟙_ (CochainComplex (ModuleCat.{w} R) ℤ)) P 0 a).comp
      (CochainComplex.HomComplex.Cochain.ofHom ((λ_ P).hom ≫ f)) (add_zero 0)
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add 0) n n n (by lia) (by lia),
    CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero 0) n n n (by lia) (by lia),
    CochainComplex.HomComplex.Cochain.ofHom_v, DCAG.HomComplex.TensorHomMap.Phiv_v]
  simp only [ModuleCat.comp_apply, comp_f, DCAG.HomComplex.TensorHomMap.tmulLeft_apply]
  rw [CochainComplex.HomComplex.Cochain.smul_v, CochainComplex.HomComplex.Cochain.ofHom_v,
    singleUnitorTensor_apply]
  exact ((f.f n).hom.map_smul _ _).symm

/-- Let the bounded below complex `I` of injectives represent `ω`. If `homothety I` is a
quasi-isomorphism, the homothety `R ⟶ RHom_R(ω, ω)` is an isomorphism. -/
theorem isIso_derivedHomothety_of_injectiveRepresentative
    (d : DCAG.DerivedHom.DerivedHomData R) (ω : DerivedCategory (ModuleCat.{w} R))
    (I : CochainComplex (ModuleCat.{w} R) ℤ) (a : ℤ) [I.IsStrictlyGE a]
    [∀ i : ℤ, Injective (I.X i)] (e : DerivedCategory.Q.obj I ≅ ω)
    (hI : QuasiIso (homothety I)) :
    IsIso (derivedHomothety d.toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (DCAG.DerivedHom.Model.Complex R)))
      d.tensorUnitLeft ω) := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  obtain ⟨L, g, hL, -, hg, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{w, w} I
  have : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).2 hg
  refine isIso_derivedHomothety_of_quasiIso d ω L I hL g (asIso (DerivedCategory.Q.map g) ≪≫ e)
    e (by simp) ?_
  have hprecomp : QuasiIso (DCAG.HomComplex.TensorHomMap.precomp R L I I g) :=
    DCAG.DerivedHom.Construction.precomp_quasiIso_of_isKInjective g
  have : QuasiIso (homothetyModel I) := (quasiIso_homothetyModel_iff I).2 hI
  rw [← homothetyModel_precomp g]
  exact quasiIso_comp (homothetyModel I) (DCAG.HomComplex.TensorHomMap.precomp R L I I g)

/-- The homothety `R ⟶ RHom_R(ω, ω)` of a dualizing complex is an isomorphism. -/
theorem isIso_derivedHomothety_of_isDualizingComplex [IsNoetherianRing R]
    (d : DCAG.DerivedHom.DerivedHomData R) (ω : DerivedCategory (ModuleCat.{w} R))
    (hω : IsDualizingComplex ω) :
    IsIso (derivedHomothety d.toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (DCAG.DerivedHom.Model.Complex R)))
      d.tensorUnitLeft ω) := by
  obtain ⟨a, b, I, hge, hle, hinj, ⟨e⟩⟩ := hω.finiteInjectiveDimension
  have : I.IsStrictlyGE a := hge
  have : ∀ i : ℤ, Injective (I.X i) := hinj
  exact isIso_derivedHomothety_of_injectiveRepresentative d ω I a e.symm
    (hω.homothetyQuasiIso I ⟨e.symm⟩ hinj ⟨a, b, hge, hle⟩)

end Dualizing
