/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerInput

/-!
# An object as the derived limit of its truncations

The derived category is any localization of the category of complexes at the quasi-isomorphisms.

## Main definitions

* `DCAG.TStructureTransport.truncGEComparison`: the morphism `τ_{≥n}(F X) ⟶ F(τ_{≥n} X)` of a
  functor `F` between categories with a t-structure.
* `DCAG.DerivedModel.modelHomologyIso`: the homology functors of two models of the derived category
  agree.

## Main results

* `DCAG.TStructureTransport.isIso_truncGEComparison`: the morphism is an isomorphism for a t-exact
  functor.
* `DCAG.TStructureTransport.exists_distinguished_truncGE`: such a functor which preserves countable
  products respects the derived limit of the truncations.
* `DCAG.TruncationTower.isIso_to_isDerivedLimit_truncGETower`: a criterion for an object to be the
  derived limit of its truncations.
* `DCAG.TruncationTower.isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent`: an object with
  quasi-coherent cohomology on a scheme is the derived limit of its truncations.

## References

* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
* [Stacks Project, Tag 0D6M](https://stacks.math.columbia.edu/tag/0D6M)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open DCAG.DerivedLimit

universe v u wRing wModule w z vC uC wR' wM'

/-! ### Transport of truncation along an exact functor respecting the t-structures -/

namespace DCAG.TStructureTransport
variable {D₁ D₂ : Type*} [Category* D₁] [Preadditive D₁] [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  [Category* D₂] [Preadditive D₂] [HasZeroObject D₂] [HasShift D₂ ℤ]
  [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]
  (t₁ : TStructure D₁) (t₂ : TStructure D₂) (F : D₁ ⥤ D₂) [F.CommShift ℤ] [F.IsTriangulated]
  (hGE : ∀ (n : ℤ) (X : D₁), t₁.IsGE X n → t₂.IsGE (F.obj X) n)

/-- The morphism `τ_{≥n}(F X) ⟶ F(τ_{≥n} X)` through which the image under `F` of `X ⟶ τ_{≥n} X`
factors. -/
def truncGEComparison (n : ℤ) (X : D₁) :
    (t₂.truncGE n).obj (F.obj X) ⟶ F.obj ((t₁.truncGE n).obj X) :=
  haveI := hGE n ((t₁.truncGE n).obj X) inferInstance
  t₂.descTruncGE (F.map ((t₁.truncGEπ n).app X)) n

omit [F.CommShift ℤ] [F.IsTriangulated] in
/-- The composite of `F X ⟶ τ_{≥n}(F X)` with `truncGEComparison` is the image under `F` of `X ⟶
τ_{≥n} X`. -/
@[reassoc (attr := simp)]
theorem π_truncGEComparison (n : ℤ) (X : D₁) :
    (t₂.truncGEπ n).app (F.obj X) ≫ truncGEComparison t₁ t₂ F hGE n X =
      F.map ((t₁.truncGEπ n).app X) :=
  have := hGE n ((t₁.truncGE n).obj X) inferInstance
  t₂.π_descTruncGE _ n

/-- If `F` maps `t₁.IsLE _ n` to `t₂.IsLE _ n`, then `τ_{≥n}(F X) ⟶ F(τ_{≥n} X)` is an isomorphism.
-/
theorem isIso_truncGEComparison
    (hLE : ∀ (n : ℤ) (X : D₁), t₁.IsLE X n → t₂.IsLE (F.obj X) n) (n : ℤ) (X : D₁) :
    IsIso (truncGEComparison t₁ t₂ F hGE n X) := by
  have h₃ := hGE n ((t₁.truncGE n).obj X) inferInstance
  have h₁ := hLE (n - 1) ((t₁.truncLT n).obj X) inferInstance
  obtain ⟨e, he⟩ := t₂.triangle_iso_exists
    (F.map_distinguished _ (t₁.triangleLTGE_distinguished n X))
    (t₂.triangleLTGE_distinguished n (F.obj X)) (Iso.refl (F.obj X)) (n - 1) n
    h₁ h₃ inferInstance inferInstance (by lia)
  have h1 : e.hom.hom₂ ≫ e.inv.hom₂ = 𝟙 _ := e.hom_inv_id_triangle_hom₂
  rw [he] at h1
  have hinv₂ : e.inv.hom₂ = 𝟙 _ := (Category.id_comp (e.inv.hom₂)).symm.trans h1
  have key : truncGEComparison t₁ t₂ F hGE n X = e.inv.hom₃ := by
    refine t₂.from_truncGE_obj_ext ?_
    rw [π_truncGEComparison]
    have hc := e.inv.comm₂
    rw [hinv₂] at hc
    exact (hc.trans (Category.id_comp _)).symm
  rw [key]
  exact ⟨e.hom.hom₃, e.inv_hom_id_triangle_hom₃, e.hom_inv_id_triangle_hom₃⟩

omit [F.CommShift ℤ] [F.IsTriangulated] in
/-- The morphisms `truncGEComparison` are compatible with `τ_{≥a} ⟶ τ_{≥b}` for `a ≤ b`. -/
theorem truncGEComparison_natTrans (a b : ℤ) (hab : a ≤ b) (X : D₁) :
    (t₂.natTransTruncGEOfLE a b hab).app (F.obj X) ≫ truncGEComparison t₁ t₂ F hGE b X =
      truncGEComparison t₁ t₂ F hGE a X ≫ F.map ((t₁.natTransTruncGEOfLE a b hab).app X) := by
  have hb := hGE b ((t₁.truncGE b).obj X) inferInstance
  have ha : t₂.IsGE (F.obj ((t₁.truncGE b).obj X)) a := t₂.isGE_of_ge _ a b hab
  refine t₂.from_truncGE_obj_ext ?_
  rw [← Category.assoc, t₂.π_natTransTruncGEOfLE_app a b hab, π_truncGEComparison,
    π_truncGEComparison_assoc, ← F.map_comp, t₁.π_natTransTruncGEOfLE_app a b hab]

/-- The image under a triangulated functor `Φ` of a derived limit of a sequence `f`, for a sequence
`g` isomorphic to the image of `f` under `Φ`. -/
theorem exists_distinguished_of_iso (Φ : D₁ ⥤ D₂) [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {f : ℕ → D₁} {g : ℕ → D₂} (a : ∀ n, f (n + 1) ⟶ f n) (b : ∀ n, g (n + 1) ⟶ g n)
    (ι : ∀ n, Φ.obj (f n) ≅ g n) (hι : ∀ n, (ι (n + 1)).hom ≫ b n = Φ.map (a n) ≫ (ι n).hom)
    [HasProduct f] [HasProduct g] [HasProduct fun n => Φ.obj (f n)]
    [PreservesLimit (Discrete.functor f) Φ] {L : D₁} (q : L ⟶ ∏ᶜ f) (δ : (∏ᶜ f) ⟶ L⟦(1 : ℤ)⟧)
    (h : Triangle.mk q (Pi.lift fun n => Pi.π f n - Pi.π f (n + 1) ≫ a n) δ ∈ distTriang D₁) :
    ∃ (q' : Φ.obj L ⟶ ∏ᶜ g) (δ' : (∏ᶜ g) ⟶ (Φ.obj L)⟦(1 : ℤ)⟧),
      Triangle.mk q' (Pi.lift fun n => Pi.π g n - Pi.π g (n + 1) ≫ b n) δ' ∈ distTriang D₂ ∧
        ∀ n, q' ≫ Pi.π g n = Φ.map (q ≫ Pi.π f n) ≫ (ι n).hom := by
  let e : Φ.obj (∏ᶜ f) ≅ ∏ᶜ g :=
    PreservesProduct.iso Φ f ≪≫ HasLimit.isoOfNatIso (Discrete.natIso fun j => ι j.as)
  have he (n : ℕ) : e.hom ≫ Pi.π g n = Φ.map (Pi.π f n) ≫ (ι n).hom := by
    refine (Category.assoc _ _ _).trans ?_
    rw [Pi.π, HasLimit.isoOfNatIso_hom_π, PreservesProduct.iso_hom]
    exact piComparison_comp_π_assoc Φ f n (ι n).hom
  have hm : (Pi.lift fun n => Pi.π g n - Pi.π g (n + 1) ≫ b n) ≫ e.inv =
      e.inv ≫ Φ.map (Pi.lift fun n => Pi.π f n - Pi.π f (n + 1) ≫ a n) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine Pi.hom_ext _ _ fun n => ?_
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, he, ← Φ.map_comp_assoc, Pi.lift_comp_π,
      Preadditive.comp_sub, he, reassoc_of% he, hι, Φ.map_sub, Φ.map_comp, Preadditive.sub_comp,
      Category.assoc]
  exact ⟨Φ.map q ≫ e.hom, e.inv ≫ Φ.map δ ≫ (Φ.commShiftIso (1 : ℤ)).hom.app L,
    isomorphic_distinguished _ (Φ.map_distinguished _ h) _ (Triangle.isoMk _ _ (Iso.refl _) e.symm
      e.symm (by simp) hm (by simp)), fun n => by simp [he]⟩

include hGE in
/-- Let `F` be a triangulated functor which respects the t-structures and countable products.  If
`L` is the derived limit of the truncations `τ_{≥ -n} X`, with a compatible morphism `c : X ⟶ L`,
then `F L` is the derived limit of the truncations `τ_{≥ -n}(F X)`, compatibly with `F c`. -/
theorem exists_distinguished_truncGE [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    (hLE : ∀ (n : ℤ) (X : D₁), t₁.IsLE X n → t₂.IsLE (F.obj X) n) {X L : D₁}
    [HasProduct fun n : ℕ => (t₁.truncGE (-(n : ℤ))).obj X]
    (a : ∀ n : ℕ, (t₁.truncGE (-((n + 1 : ℕ) : ℤ))).obj X ⟶ (t₁.truncGE (-(n : ℤ))).obj X)
    (ha : ∀ n, a n = (t₁.natTransTruncGEOfLE _ _ (by lia)).app X)
    (b : ∀ n : ℕ, (t₂.truncGE (-((n + 1 : ℕ) : ℤ))).obj (F.obj X) ⟶
      (t₂.truncGE (-(n : ℤ))).obj (F.obj X))
    (hb : ∀ n, b n = (t₂.natTransTruncGEOfLE _ _ (by lia)).app (F.obj X))
    (c : X ⟶ L) (q : L ⟶ ∏ᶜ fun n : ℕ => (t₁.truncGE (-(n : ℤ))).obj X)
    (δ : (∏ᶜ fun n : ℕ => (t₁.truncGE (-(n : ℤ))).obj X) ⟶ L⟦(1 : ℤ)⟧)
    (h : Triangle.mk q (Pi.lift fun n => Pi.π _ n - Pi.π _ (n + 1) ≫ a n) δ ∈ distTriang D₁)
    (hc : ∀ n : ℕ, c ≫ q ≫ Pi.π (fun n : ℕ => (t₁.truncGE (-(n : ℤ))).obj X) n =
      (t₁.truncGEπ (-(n : ℤ))).app X) :
    ∃ (_ : HasProduct fun n : ℕ => (t₂.truncGE (-(n : ℤ))).obj (F.obj X))
      (q' : F.obj L ⟶ ∏ᶜ fun n : ℕ => (t₂.truncGE (-(n : ℤ))).obj (F.obj X))
      (δ' : (∏ᶜ fun n : ℕ => (t₂.truncGE (-(n : ℤ))).obj (F.obj X)) ⟶ (F.obj L)⟦(1 : ℤ)⟧),
      Triangle.mk q' (Pi.lift fun n => Pi.π _ n - Pi.π _ (n + 1) ≫ b n) δ' ∈ distTriang D₂ ∧
        ∀ n : ℕ, F.map c ≫ q' ≫ Pi.π (fun n : ℕ => (t₂.truncGE (-(n : ℤ))).obj (F.obj X)) n =
          (t₂.truncGEπ (-(n : ℤ))).app (F.obj X) := by
  let f (n : ℕ) := (t₁.truncGE (-(n : ℤ))).obj X
  let g (n : ℕ) := (t₂.truncGE (-(n : ℤ))).obj (F.obj X)
  have := isIso_truncGEComparison t₁ t₂ F hGE hLE
  let ι (n : ℕ) : F.obj (f n) ≅ g n := (asIso (truncGEComparison t₁ t₂ F hGE (-(n : ℤ)) X)).symm
  have : HasProduct fun n => F.obj (f n) :=
    HasLimit.mk ⟨_, Limits.isLimitOfHasProductOfPreservesLimit F f⟩
  have : HasProduct g := hasLimit_of_iso
    (Discrete.natIso (F := Discrete.functor fun n => F.obj (f n)) (G := Discrete.functor g)
      fun j => ι j.as)
  have hι (n : ℕ) : (ι (n + 1)).hom ≫ b n = F.map (a n) ≫ (ι n).hom := by
    refine (Iso.inv_comp_eq _).mpr ((Iso.eq_comp_inv _).mpr ?_ |>.trans (Category.assoc _ _ _))
    rw [ha, hb]
    exact truncGEComparison_natTrans t₁ t₂ F hGE _ _ _ X
  obtain ⟨q', δ', h', hq'⟩ := exists_distinguished_of_iso F a b ι hι q δ h
  refine ⟨‹_›, q', δ', h', fun n => ?_⟩
  rw [hq', ← F.map_comp_assoc, hc n]
  exact (Iso.comp_inv_eq _).mpr (π_truncGEComparison t₁ t₂ F hGE (-(n : ℤ)) X).symm

end DCAG.TStructureTransport

/-! ### The two models of a derived category -/

namespace DCAG.DerivedModel
variable {C : Type u} [Category.{v} C] [Abelian C]
  (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)

/-- The homology functors of two models of the derived category agree along their equivalence. -/
def modelHomologyIso (n : ℤ) :
    (DCAG.Perfect.derivedEquivalence h₁ h₂).functor ⋙
        @DerivedCategory.homologyFunctor C _ _ h₂ n ≅
      @DerivedCategory.homologyFunctor C _ _ h₁ n := by
  letI := h₁
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      ((DCAG.Perfect.derivedEquivalence h₁ h₂).functor ⋙
        @DerivedCategory.homologyFunctor C _ _ h₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DCAG.Perfect.derivedEquivalenceCompQIso h₁ h₂) _ ≪≫
      @DerivedCategory.homologyFunctorFactors C _ _ h₂ n⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor C _ _ h₁ n) :=
    ⟨DerivedCategory.homologyFunctorFactors C n⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) _ _ (Iso.refl _)

/-- If `X ≅ Q K` in one model, then the image of `X` in the other model is `Q K`. -/
private def modelEquivObjIsoQ {X : @DerivedCategory C _ _ h₁}
    {K : CochainComplex C ℤ} (e : X ≅ (@DerivedCategory.Q C _ _ h₁).obj K) :
    (DCAG.Perfect.derivedEquivalence h₁ h₂).functor.obj X ≅
      (@DerivedCategory.Q C _ _ h₂).obj K :=
  (DCAG.Perfect.derivedEquivalence h₁ h₂).functor.mapIso e ≪≫
    (DCAG.Perfect.derivedEquivalenceCompQIso h₁ h₂).app K

/-- The equivalence of two models of the derived category maps the objects in degrees `≥ n` to
objects in degrees `≥ n`. -/
theorem isGE_modelEquiv_obj (n : ℤ) (X : @DerivedCategory C _ _ h₁)
    (hX : @DerivedCategory.IsGE C _ _ h₁ X n) :
    @DerivedCategory.IsGE C _ _ h₂
      ((DCAG.Perfect.derivedEquivalence h₁ h₂).functor.obj X) n := by
  obtain ⟨K, e, hK⟩ := hX.ge
  exact ⟨K, modelEquivObjIsoQ h₁ h₂ e, hK⟩

/-- The equivalence of two models of the derived category maps the objects in degrees `≤ n` to
objects in degrees `≤ n`. -/
theorem isLE_modelEquiv_obj (n : ℤ) (X : @DerivedCategory C _ _ h₁)
    (hX : @DerivedCategory.IsLE C _ _ h₁ X n) :
    @DerivedCategory.IsLE C _ _ h₂
      ((DCAG.Perfect.derivedEquivalence h₁ h₂).functor.obj X) n := by
  obtain ⟨K, e, hK⟩ := hX.le
  exact ⟨K, modelEquivObjIsoQ h₁ h₂ e, hK⟩

end DCAG.DerivedModel

/-! ### Cohomology over an object is invariant under isomorphism -/

namespace DCAG.Cohomology
/-- If `F ≅ G` and `Hᵖ(U, G) = 0`, then `Hᵖ(U, F) = 0`. -/
theorem isZero_moduleCohomology_of_iso {C : Type uC} [Category.{vC} C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{wR'})
    [HasSheafify J AddCommGrpCat.{wM'}] [J.WEqualsLocallyBijective AddCommGrpCat.{wM'}]
    [EnoughInjectives (SheafOfModules.{wM'} O)] (U : C) (p : ℕ)
    {F G : SheafOfModules.{wM'} O} (e : F ≅ G)
    (h : IsZero (moduleCohomology O U p G)) : IsZero (moduleCohomology O U p F) := by
  have : (_root_.SheafOfModules.evaluation.{wM'} O (.op U)).Additive := by
    dsimp [_root_.SheafOfModules.evaluation]
    infer_instance
  exact h.of_iso
    ((Functor.rightDerived (_root_.SheafOfModules.evaluation.{wM'} O (.op U)) p).mapIso e)

end DCAG.Cohomology

/-! ### Tag 0D6M at an arbitrary model -/

namespace DCAG.TruncationTower
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [EnoughInjectives (SheafOfModules.{wModule} O)]
  [hD : HasDerivedCategory.{w} (SheafOfModules.{wModule} O)]

/-- **Stacks 0D6M.** Let `E` be an object of the derived category of modules on a ringed site.
Suppose that every object of the site has a covering by objects of `B`, and that every `V ∈ B` has a
cofinal system of coverings with `Hᵖ(W, H^{m - p}(E)) = 0` for the members `W` and `p > degreeBound
V m`.  Then the canonical morphism from `E` to the derived limit `L` of the truncations `τ_{≥ -n} E`
is an isomorphism. -/
theorem isIso_to_isDerivedLimit_truncGETower
    (E : DerivedCategory (SheafOfModules.{wModule} O)) (B : Set C)
    (basisCover : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U,
      𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (degreeBound : ∀ V : C, B V → ℤ → ℤ)
    (Cov : ∀ V : C, B V → Set (PreZeroHypercover.{max u v} V))
    (Cov_isCover : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      Cov V hV 𝒰 → 𝒰.sieve₀ ∈ J V)
    (Cov_cofinal : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      𝒰.sieve₀ ∈ J V → ∃ 𝒱 : PreZeroHypercover.{max u v} V, Cov V hV 𝒱 ∧ Nonempty (𝒱.Hom 𝒰))
    (vanishing : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      Cov V hV 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ) (m : ℤ),
        degreeBound V hV m < (p : ℤ) →
          IsZero (DCAG.Cohomology.moduleCohomology O (𝒰.X i) p
            ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O)
              (m - (p : ℤ))).obj E)))
    [hP : HasProduct fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{wModule} O))
    (c : E ⟶ L)
    (q : L ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk q (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) (n + 1) ≫
            (truncGETower (SheafOfModules.{wModule} O) E).map (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang (DerivedCategory (SheafOfModules.{wModule} O)))
    (hc : ∀ n : ℕ, c ≫ q ≫
      Pi.π (fun n : ℕ ↦ (truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  have : HasProduct fun n : ℕ => (DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E := hP
  let h₂ : HasDerivedCategory (SheafOfModules.{wModule} O) :=
    HasDerivedCategory.standard (SheafOfModules.{wModule} O)
  let i1 : ∀ n : ℤ,
      (shiftFunctor (@DerivedCategory (SheafOfModules.{wModule} O) _ _ hD) n).Additive :=
    fun n => @DerivedCategory.instAdditiveShiftFunctorInt (SheafOfModules.{wModule} O) _ _ hD n
  let i2 : ∀ n : ℤ,
      (shiftFunctor (@DerivedCategory (SheafOfModules.{wModule} O) _ _ h₂) n).Additive :=
    fun n => @DerivedCategory.instAdditiveShiftFunctorInt (SheafOfModules.{wModule} O) _ _ h₂ n
  let Φ := (DCAG.Perfect.derivedEquivalence hD h₂).functor
  let : Φ.CommShift ℤ := DCAG.Perfect.derivedEquivalenceCommShift hD h₂
  have : Φ.IsTriangulated := DCAG.Perfect.derivedEquivalence_isTriangulated hD h₂
  have : Φ.Additive := DCAG.DerivedModel.modelEquiv_functor_additive hD h₂
  obtain ⟨hP', q', δ', hL', hc'⟩ := DCAG.TStructureTransport.exists_distinguished_truncGE
    (@DerivedCategory.TStructure.t (SheafOfModules.{wModule} O) _ _ hD)
    (@DerivedCategory.TStructure.t (SheafOfModules.{wModule} O) _ _ h₂) Φ
    (DCAG.DerivedModel.isGE_modelEquiv_obj hD h₂) (DCAG.DerivedModel.isLE_modelEquiv_obj hD h₂)
    _ (fun n => @truncGETower_map_homOfLE_succ _ _ _ hD E n)
    (fun n => (@truncGETower (SheafOfModules.{wModule} O) _ _ h₂ (Φ.obj E)).map
      (homOfLE (Nat.le_succ n)).op)
    (fun n => @truncGETower_map_homOfLE_succ _ _ _ h₂ (Φ.obj E) n) c q δ hL hc
  have : HasProduct fun n : ℕ => (@truncGETower (SheafOfModules.{wModule} O) _ _ h₂
      (Φ.obj E)).obj ⟨n⟩ := hP'
  have := DCAG.Cohomology.isIso_to_isDerivedLimit_truncationGETower O (Φ.obj E) B basisCover
    degreeBound Cov Cov_isCover Cov_cofinal (fun V hV 𝒰 h𝒰 i p m hm =>
      DCAG.Cohomology.isZero_moduleCohomology_of_iso O (𝒰.X i) p
        ((DCAG.DerivedModel.modelHomologyIso hD h₂ (m - (p : ℤ))).app E)
        (vanishing V hV 𝒰 h𝒰 i p m hm)) (Φ.obj L) (Φ.map c) q' δ' hL' hc'
  exact isIso_of_reflects_iso c Φ

end DCAG.TruncationTower

/-! ### The derived limit of the truncations over a scheme -/

namespace DCAG.TruncationTower

/-- Let `X` be a scheme and `E` an object of the derived category of `𝒪_X`-modules with
quasi-coherent cohomology. Then the canonical morphism from `E` to the derived limit `L` of the
truncations `τ_{≥ -n} E` is an isomorphism ([Stacks, Tag 08D3]). -/
theorem isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent
    (X : AlgebraicGeometry.Scheme.{u}) (E : DerivedCategory X.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent)
    [hprod : HasProduct fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩]
    (L : DerivedCategory X.Modules) (c : E ⟶ L)
    (q : L ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk q (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
            (truncGETower X.Modules E).map (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang (DerivedCategory X.Modules))
    (hc : ∀ n : ℕ, c ≫ q ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  refine isIso_to_isDerivedLimit_truncGETower
    (hD := AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X) (hP := hprod)
    X.ringCatSheaf E X.affineOpens
    (fun U => ⟨X.affineZeroHypercover U, X.affineZeroHypercover_sieve₀_mem U,
      fun i => X.isAffineOpen_affineZeroHypercover_X U i⟩)
    (fun _ _ _ => 0) (fun V _ => X.affineCoverings V)
    (fun _ _ _ hU => X.sieve₀_mem_of_mem_affineCoverings hU)
    (fun _ _ U hU => by
      obtain ⟨W, hW, hh⟩ := X.exists_mem_affineCoverings_nonempty_hom U hU
      exact ⟨W, hW, hh⟩)
    ?_ L c q δ hL hc
  intro V hV 𝒰 h𝒰 i p m hm
  exact DCAG.Cohomology.isZero_moduleCohomology_of_isAffineOpen X _ (hE (m - (p : ℤ)))
    (𝒰.X i) (X.isAffineOpen_of_mem_affineCoverings h𝒰 i) p (by exact_mod_cast hm)

end DCAG.TruncationTower

end
