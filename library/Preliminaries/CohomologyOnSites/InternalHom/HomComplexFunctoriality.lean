/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex

/-!
# Functoriality of the internal Hom complex on a ringed site

Let `(C, O)` be a ringed site. Morphisms `k : K' ⟶ K` and `m : M ⟶ M'` of complexes of `O`-modules
induce a morphism `SheafHom(K, M) ⟶ SheafHom(K', M')`, which on sections over `U` is precomposition
with `k|_U` and postcomposition with `m|_U`.

## Main definitions

* `AlgebraicGeometry.RingedSite.SheafHomComplex.sectionsEquiv`: the sections of `SheafHom(K, M)^n`
  over `U` are the cochains of degree `n` from `K|_U` to `M|_U`.
* `AlgebraicGeometry.RingedSite.homReindexMap`: the morphism of families of morphisms
  `K'^p ⟶ K^{σ p}` and `M^{τ q} ⟶ M'^q`.
* `AlgebraicGeometry.RingedSite.homDegreeMap`: the case where `σ` and `τ` are the identity.
* `AlgebraicGeometry.RingedSite.homMap`: the morphism of internal Hom complexes.

## Main results

* `AlgebraicGeometry.RingedSite.sectionsIso_homMap_v`: `homMap k m` on sections.
* `AlgebraicGeometry.RingedSite.homMap_id`, `AlgebraicGeometry.RingedSite.homMap_comp`:
  functoriality.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex DCAG.SheafOfModules.Tensor
  Opposite

universe m s u v w

namespace AlgebraicGeometry.RingedSite

/-! ### Values of morphisms of sheaves of modules -/

section Values

variable {C₀ : Type u} [Category.{v} C₀] {J : GrothendieckTopology C₀} {R : Sheaf J RingCat.{w}}
  {A B D : SheafOfModules.{s} R}

/-- The value of `φ ≫ ψ` at a section. -/
lemma comp_val_app_apply (φ : A ⟶ B) (ψ : B ⟶ D) (W : C₀ᵒᵖ) (x : A.val.obj W) :
    ((φ ≫ ψ).val.app W) x = (ψ.val.app W) ((φ.val.app W) x) := rfl

/-- The value at a section of `A`, as an additive map on the morphisms `A ⟶ B`. -/
private def evalSectionAddHom (W : C₀ᵒᵖ) (x : A.val.obj W) : (A ⟶ B) →+ B.val.obj W :=
  AddMonoidHom.mk' (fun φ ↦ (φ.val.app W) x) fun φ ψ ↦ by
    simp only [SheafOfModules.add_val, PresheafOfModules.add_app, ModuleCat.hom_add,
      LinearMap.add_apply]

/-- The value of `φ + ψ` at a section. -/
lemma add_val_app_apply (φ ψ : A ⟶ B) (W : C₀ᵒᵖ) (x : A.val.obj W) :
    ((φ + ψ).val.app W) x = (φ.val.app W) x + (ψ.val.app W) x :=
  map_add (evalSectionAddHom (B := B) W x) φ ψ

/-- The value of an integral multiple of `φ` at a section. -/
lemma zsmul_val_app_apply (ε : ℤ) (φ : A ⟶ B) (W : C₀ᵒᵖ) (x : A.val.obj W) :
    ((ε • φ).val.app W) x = ε • ((φ.val.app W) x) :=
  map_zsmul (evalSectionAddHom (B := B) W x) ε φ

/-- The value of a unit multiple of a morphism of sheaves of modules at a section. -/
lemma units_zsmul_val_app_apply {C₀ : Type u} [Category.{v} C₀] {J : GrothendieckTopology C₀}
    {R : Sheaf J RingCat.{w}} {A B : SheafOfModules.{s} R} (φ : A ⟶ B) (ε : ℤˣ) (W : C₀ᵒᵖ)
    (x : A.val.obj W) : ((ε • φ).val.app W) x = ε • (φ.val.app W) x :=
  zsmul_val_app_apply (ε : ℤ) φ W x

/-- Morphisms of sheaves of modules with the same values at all sections are equal. -/
lemma sheafOfModules_hom_ext_apply {φ ψ : A ⟶ B}
    (h : ∀ (W : C₀ᵒᵖ) (x : A.val.obj W), (φ.val.app W) x = (ψ.val.app W) x) : φ = ψ :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext <| LinearMap.ext (h W)

end Values

variable (X : RingedSite.{u, v, w})

/-- The restriction of a section `s` over `U` to `V`. -/
noncomputable abbrev restrictSection {A : SheafOfModules.{s} (ringSheaf X.O)} {U V : X.C}
    (g : V ⟶ U) (s : A.val.obj (op U)) : A.val.obj (op V) := A.val.map g.op s

/-- Morphisms of sheaves of modules on the site over `U` with the same values at the sections over
all `f : W ⟶ U` are equal. -/
lemma over_hom_ext {U : X.C} {A B : SheafOfModules.{s} ((ringSheaf X.O).over U)} {φ ψ : A ⟶ B}
    (h : ∀ (W : X.C) (f : W ⟶ U) (x : A.val.obj (op (Over.mk f))),
      (φ.val.app (op (Over.mk f))) x = (ψ.val.app (op (Over.mk f))) x) : φ = ψ :=
  sheafOfModules_hom_ext_apply fun V x ↦ h V.unop.left V.unop.hom x

/-! ### Pre- and postcomposition of cochains -/

/-- The restriction to the site over `U` of a morphism of complexes of `O`-modules. -/
noncomputable abbrev restrictComplexMap (U : X.C)
    {K K' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K ⟶ K') :
    restrictComplex X K U ⟶ restrictComplex X K' U :=
  ((SheafOfModules.overFunctor (ringSheaf X.O) U).mapHomologicalComplex (ComplexShape.up ℤ)).map k

/-- The restriction of a morphism of complexes in degree `p`. -/
lemma restrictComplexMap_f (U : X.C)
    {K K' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K ⟶ K') (p : ℤ) :
    (restrictComplexMap X U k).f p = (k.f p).over U := rfl

section Conj

variable {K K' K'' M M' M'' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}

/-- Pre- and postcomposition of a cochain from `K|_U` to `M|_U` with the restrictions of families of
morphisms `K'^p ⟶ K^{σ p}` and `M^{τ q} ⟶ M'^q`. -/
noncomputable def cochainReindex (U : X.C) {σ τ : ℤ → ℤ} {n n' : ℤ}
    (h : ∀ p q, p + n' = q → σ p + n = τ q) (k : ∀ p, K'.X p ⟶ K.X (σ p))
    (m : ∀ q, M.X (τ q) ⟶ M'.X q)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    Cochain (restrictComplex X K' U) (restrictComplex X M' U) n' :=
  Cochain.mk fun p q hpq ↦ (k p).over U ≫ c.v (σ p) (τ q) (h p q hpq) ≫ (m q).over U

/-- The components of `cochainReindex`. -/
lemma cochainReindex_v (U : X.C) {σ τ : ℤ → ℤ} {n n' : ℤ}
    (h : ∀ p q, p + n' = q → σ p + n = τ q) (k : ∀ p, K'.X p ⟶ K.X (σ p))
    (m : ∀ q, M.X (τ q) ⟶ M'.X q)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) (p q : ℤ) (hpq : p + n' = q) :
    (cochainReindex X U h k m c).v p q hpq =
      (k p).over U ≫ c.v (σ p) (τ q) (h p q hpq) ≫ (m q).over U := rfl

/-- `cochainReindex` is additive in the cochain. -/
@[simp]
lemma cochainReindex_add (U : X.C) {σ τ : ℤ → ℤ} {n n' : ℤ}
    (h : ∀ p q, p + n' = q → σ p + n = τ q) (k : ∀ p, K'.X p ⟶ K.X (σ p))
    (m : ∀ q, M.X (τ q) ⟶ M'.X q)
    (c c' : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    cochainReindex X U h k m (c + c') =
      cochainReindex X U h k m c + cochainReindex X U h k m c' := by
  ext p q hpq
  simp [cochainReindex_v]

/-- Pre- and postcomposition of a cochain from `K|_U` to `M|_U` with the restrictions of families of
morphisms `K'^p ⟶ K^p` and `M^q ⟶ M'^q`. -/
noncomputable def cochainConj (U : X.C) (k : ∀ p, K'.X p ⟶ K.X p) (m : ∀ q, M.X q ⟶ M'.X q) {n : ℤ}
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    Cochain (restrictComplex X K' U) (restrictComplex X M' U) n :=
  cochainReindex X U (σ := id) (τ := id) (fun _ _ h ↦ h) k m c

/-- The components of `cochainConj`. -/
lemma cochainConj_v (U : X.C) (k : ∀ p, K'.X p ⟶ K.X p) (m : ∀ q, M.X q ⟶ M'.X q) {n : ℤ}
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) (p q : ℤ) (hpq : p + n = q) :
    (cochainConj X U k m c).v p q hpq = (k p).over U ≫ c.v p q hpq ≫ (m q).over U := rfl

/-- `cochainConj` for morphisms of complexes is composition with cochains of degree `0`. -/
lemma cochainConj_eq_comp (U : X.C) (k : K' ⟶ K) (m : M ⟶ M') {n : ℤ}
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    cochainConj X U k.f m.f c =
      (Cochain.ofHom (restrictComplexMap X U k)).comp
        (c.comp (Cochain.ofHom (restrictComplexMap X U m)) (add_zero n)) (zero_add n) := by
  ext p q hpq : 1
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  exact cochainConj_v X U k.f m.f c p q hpq

/-- `cochainConj` for morphisms of complexes commutes with the differential. -/
lemma cochainConj_δ (U : X.C) (k : K' ⟶ K) (m : M ⟶ M') (n n' : ℤ)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    cochainConj X U k.f m.f (δ n n' c) = δ n n' (cochainConj X U k.f m.f c) := by
  rw [cochainConj_eq_comp, cochainConj_eq_comp, δ_ofHom_comp, δ_comp_ofHom]

end Conj

namespace SheafHomComplex

variable {X} {K M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
  (H : SheafHomComplex X K M)

/-- The sections over `U` of the internal Hom complex in degree `n` are the cochains of degree `n`
from `K|_U` to `M|_U`. -/
noncomputable def sectionsEquiv (U : X.C) (n : ℤ) :
    (H.obj.X n).val.obj (op U) ≃+ Cochain (restrictComplex X K U) (restrictComplex X M U) n :=
  ((HomologicalComplex.eval _ _ n).mapIso (H.sectionsIso U)).addCommGroupIsoToAddEquiv

/-- `sectionsEquiv` is given by `sectionsIso`. -/
lemma sectionsEquiv_apply (U : X.C) (n : ℤ) (s : (H.obj.X n).val.obj (op U)) :
    H.sectionsEquiv U n s = AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) s := rfl

/-- `sectionsEquiv` commutes with the differentials. -/
lemma sectionsEquiv_d (U : X.C) (n n' : ℤ) (s : (H.obj.X n).val.obj (op U)) :
    H.sectionsEquiv U n' ((H.obj.d n n').val.app (op U) s) = δ n n' (H.sectionsEquiv U n s) :=
  (ConcreteCategory.congr_hom ((H.sectionsIso U).hom.comm n n') s).symm

/-- `sectionsEquiv` is compatible with restriction. -/
lemma sectionsEquiv_restrict {U V : X.C} (g : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (s : (H.obj.X n).val.obj (op U)) {W : X.C} (h : W ⟶ V)
    (x : ((restrictComplex X K V).X p).val.obj (op (Over.mk h))) :
    ((H.sectionsEquiv V n (restrictSection X g s)).v p q hpq).val.app (op (Over.mk h)) x =
      ((H.sectionsEquiv U n s).v p q hpq).val.app (op (Over.mk (h ≫ g))) x :=
  (H.restrict_natural g n p q hpq s h x).symm

/-- `sectionsEquiv` is linear over the sections of `O`. -/
lemma sectionsEquiv_smul (U : X.C) (r : (ringSheaf X.O).obj.obj (op U)) (n p q : ℤ)
    (hpq : p + n = q) (s : (H.obj.X n).val.obj (op U)) {W : X.C} (f : W ⟶ U)
    (x : ((restrictComplex X K U).X p).val.obj (op (Over.mk f))) :
    ((H.sectionsEquiv U n (r • s)).v p q hpq).val.app (op (Over.mk f)) x =
      (show ((ringSheaf X.O).over U).obj.obj (op (Over.mk f)) from (ringSheaf X.O).obj.map f.op r) •
        (((H.sectionsEquiv U n s).v p q hpq).val.app (op (Over.mk f)) x) :=
  H.smul_natural U r n p q hpq s f x

/-- `restrict_natural` for an object `W` of `C/V` that is not written as `Over.mk`. -/
lemma restrict_natural_app {U V : X.C} (f : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (s : (H.obj.X n).val.obj (op U)) (W : (Over V)ᵒᵖ)
    (x : ((restrictComplex X K V).X p).val.obj W) :
    (((AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) s).v p q hpq).val.app
        (op (Over.mk (W.unop.hom ≫ f))) x) =
      (((AddCommGrpCat.Hom.hom ((H.sectionsIso V).hom.f n)
        ((H.obj.X n).val.map f.op s)).v p q hpq).val.app W x) :=
  H.restrict_natural f n p q hpq s W.unop.hom x

/-- `smul_natural` for an object `W` of `C/U` that is not written as `Over.mk`. -/
lemma smul_natural_app (U : X.C) (r : (ringSheaf X.O).obj.obj (op U)) (n p q : ℤ)
    (hpq : p + n = q) (s : (H.obj.X n).val.obj (op U)) (W : (Over U)ᵒᵖ)
    (x : ((restrictComplex X K U).X p).val.obj W) :
    (((AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) (r • s)).v p q hpq).val.app W) x =
      (show ((ringSheaf X.O).over U).obj.obj W from (ringSheaf X.O).obj.map W.unop.hom.op r) •
        (((AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) s).v p q hpq).val.app W) x :=
  H.smul_natural U r n p q hpq s W.unop.hom x

/-- Morphisms into `SheafHom(K, M)^n` that give the same cochains on all sections are equal. -/
lemma hom_ext {P : SheafOfModules.{max u v m} (ringSheaf X.O)} {n : ℤ} {φ ψ : P ⟶ H.obj.X n}
    (h : ∀ (U : X.C) (s : P.val.obj (op U)),
      H.sectionsEquiv U n (φ.val.app (op U) s) = H.sectionsEquiv U n (ψ.val.app (op U) s)) :
    φ = ψ :=
  sheafOfModules_hom_ext_apply fun U s ↦ (H.sectionsEquiv U.unop n).injective (h U.unop s)

end SheafHomComplex

/-! ### The induced morphisms -/

section DegreeMap

variable {K K' K'' M M' M'' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}

/-- The morphism `SheafHom(K, M)^n ⟶ SheafHom(K', M')^{n'}` of families of morphisms
`K'^p ⟶ K^{σ p}` and `M^{τ q} ⟶ M'^q`, on sections pre- and postcomposition with them. -/
noncomputable def homReindexMap {σ τ : ℤ → ℤ} {n n' : ℤ} (h : ∀ p q, p + n' = q → σ p + n = τ q)
    (k : ∀ p, K'.X p ⟶ K.X (σ p)) (m : ∀ q, M.X (τ q) ⟶ M'.X q) :
    (sheafHomComplex X K M).obj.X n ⟶ (sheafHomComplex X K' M').obj.X n' where
  val.app U := ModuleCat.ofHom
    { toFun := fun s ↦ ((sheafHomComplex X K' M').sectionsEquiv U.unop n').symm
        (cochainReindex X U.unop h k m ((sheafHomComplex X K M).sectionsEquiv U.unop n s))
      map_add' := fun s t ↦ by simp only [map_add, cochainReindex_add]
      map_smul' := fun r s ↦ by
        apply ((sheafHomComplex X K' M').sectionsEquiv U.unop n').injective
        refine Cochain.ext _ _ fun p q hpq ↦ over_hom_ext X fun W g x ↦ ?_
        refine Eq.trans ?_
          ((sheafHomComplex X K' M').sectionsEquiv_smul U.unop r n' p q hpq _ g x).symm
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, cochainReindex_v,
          cochainReindex_v, comp_val_app_apply, comp_val_app_apply, comp_val_app_apply,
          comp_val_app_apply,
          (sheafHomComplex X K M).sectionsEquiv_smul U.unop r n _ _ (h p q hpq) s g _]
        exact map_smul _ _ _ }
  val.naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
    apply ((sheafHomComplex X K' M').sectionsEquiv V.unop n').injective
    refine (AddEquiv.apply_symm_apply _ _).trans <|
      Cochain.ext _ _ fun p q hpq ↦ over_hom_ext X fun W i x ↦ ?_
    refine Eq.trans ?_
      ((sheafHomComplex X K' M').sectionsEquiv_restrict g.unop n' p q hpq _ i x).symm
    refine Eq.trans ?_ (congrArg (fun c : Cochain (restrictComplex X K' U.unop)
      (restrictComplex X M' U.unop) n' ↦ (show (M'.X q).val.obj (op W) from
        (c.v p q hpq).val.app (op (Over.mk (i ≫ g.unop))) x))
      (AddEquiv.apply_symm_apply _ _).symm)
    exact congrArg ((m q).val.app (op W)) <| (sheafHomComplex X K M).sectionsEquiv_restrict
      g.unop n _ _ (h p q hpq) s i ((k p).val.app (op W) x)

/-- `homReindexMap` on sections. -/
@[simp]
lemma sectionsEquiv_homReindexMap {σ τ : ℤ → ℤ} {n n' : ℤ}
    (h : ∀ p q, p + n' = q → σ p + n = τ q) (k : ∀ p, K'.X p ⟶ K.X (σ p))
    (m : ∀ q, M.X (τ q) ⟶ M'.X q) (U : X.C)
    (s : ((sheafHomComplex X K M).obj.X n).val.obj (op U)) :
    (sheafHomComplex X K' M').sectionsEquiv U n' ((homReindexMap X h k m).val.app (op U) s) =
      cochainReindex X U h k m ((sheafHomComplex X K M).sectionsEquiv U n s) :=
  AddEquiv.apply_symm_apply _ _

/-- `homReindexMap` is functorial. -/
lemma homReindexMap_comp {σ τ σ' τ' : ℤ → ℤ} {n n' n'' : ℤ}
    (h : ∀ p q, p + n' = q → σ p + n = τ q) (h' : ∀ p q, p + n'' = q → σ' p + n' = τ' q)
    (k : ∀ p, K'.X p ⟶ K.X (σ p)) (k' : ∀ p, K''.X p ⟶ K'.X (σ' p))
    (m : ∀ q, M.X (τ q) ⟶ M'.X q) (m' : ∀ q, M'.X (τ' q) ⟶ M''.X q) :
    homReindexMap X h k m ≫ homReindexMap X h' k' m' =
      homReindexMap X (σ := fun p ↦ σ (σ' p)) (τ := fun q ↦ τ (τ' q))
        (fun p q e ↦ h _ _ (h' p q e)) (fun p ↦ k' p ≫ k (σ' p)) (fun q ↦ m (τ' q) ≫ m' q) := by
  refine SheafHomComplex.hom_ext _ fun U s ↦ ?_
  rw [comp_val_app_apply, sectionsEquiv_homReindexMap, sectionsEquiv_homReindexMap,
    sectionsEquiv_homReindexMap]
  exact Cochain.ext _ _ fun p q hpq ↦ over_hom_ext X fun _ _ _ ↦ rfl

/-- Families of morphisms that agree up to identifications of equal degrees induce the same
morphism. -/
lemma homReindexMap_congr {σ τ σ' τ' : ℤ → ℤ} {n n' : ℤ} (h : ∀ p q, p + n' = q → σ p + n = τ q)
    (h' : ∀ p q, p + n' = q → σ' p + n = τ' q) (hσ : ∀ p, σ p = σ' p) (hτ : ∀ q, τ' q = τ q)
    {k : ∀ p, K'.X p ⟶ K.X (σ p)} {k' : ∀ p, K'.X p ⟶ K.X (σ' p)}
    {m : ∀ q, M.X (τ q) ⟶ M'.X q} {m' : ∀ q, M.X (τ' q) ⟶ M'.X q}
    (hk : ∀ p, k p ≫ (K.XIsoOfEq (hσ p)).hom = k' p)
    (hm : ∀ q, (M.XIsoOfEq (hτ q)).hom ≫ m q = m' q) :
    homReindexMap X h k m = homReindexMap X h' k' m' := by
  obtain rfl : σ = σ' := funext hσ
  obtain rfl : τ' = τ := funext hτ
  obtain rfl : k = k' := funext fun p ↦ by simpa using hk p
  obtain rfl : m = m' := funext fun q ↦ by simpa using hm q
  rfl

/-- The morphism `SheafHom(K, M)^n ⟶ SheafHom(K', M')^n` of families of morphisms `K'^p ⟶ K^p` and
`M^q ⟶ M'^q`. -/
noncomputable def homDegreeMap (k : ∀ p, K'.X p ⟶ K.X p) (m : ∀ q, M.X q ⟶ M'.X q) (n : ℤ) :
    (sheafHomComplex X K M).obj.X n ⟶ (sheafHomComplex X K' M').obj.X n :=
  homReindexMap X (σ := id) (τ := id) (fun _ _ h ↦ h) k m

/-- `homDegreeMap` on sections. -/
@[simp]
lemma sectionsEquiv_homDegreeMap (k : ∀ p, K'.X p ⟶ K.X p) (m : ∀ q, M.X q ⟶ M'.X q) (n : ℤ)
    (U : X.C) (s : ((sheafHomComplex X K M).obj.X n).val.obj (op U)) :
    (sheafHomComplex X K' M').sectionsEquiv U n ((homDegreeMap X k m n).val.app (op U) s) =
      cochainConj X U k m ((sheafHomComplex X K M).sectionsEquiv U n s) :=
  sectionsEquiv_homReindexMap X _ k m U s

/-- The identities induce the identity. -/
lemma homDegreeMap_id (n : ℤ) :
    homDegreeMap X (fun p ↦ 𝟙 (K.X p)) (fun q ↦ 𝟙 (M.X q)) n = 𝟙 _ := by
  refine SheafHomComplex.hom_ext _ fun U s ↦ ?_
  rw [sectionsEquiv_homDegreeMap]
  exact Cochain.ext _ _ fun p q hpq ↦ over_hom_ext X fun _ _ _ ↦ rfl

/-- `homDegreeMap` is functorial. -/
lemma homDegreeMap_comp (k : ∀ p, K'.X p ⟶ K.X p) (k' : ∀ p, K''.X p ⟶ K'.X p)
    (m : ∀ q, M.X q ⟶ M'.X q) (m' : ∀ q, M'.X q ⟶ M''.X q) (n : ℤ) :
    homDegreeMap X k m n ≫ homDegreeMap X k' m' n =
      homDegreeMap X (fun p ↦ k' p ≫ k p) (fun q ↦ m q ≫ m' q) n :=
  homReindexMap_comp X _ _ k k' m m'

/-- `homDegreeMap` depends only on the components of the families. -/
lemma homDegreeMap_congr {k k' : ∀ p, K'.X p ⟶ K.X p} {m m' : ∀ q, M.X q ⟶ M'.X q}
    (hk : ∀ p, k p = k' p) (hm : ∀ q, m q = m' q) (n : ℤ) :
    homDegreeMap X k m n = homDegreeMap X k' m' n := by
  obtain rfl : k = k' := funext hk
  obtain rfl : m = m' := funext hm
  rfl

/-- `homDegreeMap` is additive in the first family. -/
lemma homDegreeMap_add_left (k k' : ∀ p, K'.X p ⟶ K.X p) (m : ∀ q, M.X q ⟶ M'.X q) (n : ℤ) :
    homDegreeMap X (fun p ↦ k p + k' p) m n = homDegreeMap X k m n + homDegreeMap X k' m n := by
  refine SheafHomComplex.hom_ext _ fun U s ↦ ?_
  rw [add_val_app_apply, map_add]
  simp only [sectionsEquiv_homDegreeMap]
  ext p q hpq : 1
  rw [Cochain.add_v, cochainConj_v, cochainConj_v, cochainConj_v, ← Preadditive.add_comp]
  exact congrArg (· ≫ _) ((SheafOfModules.overFunctor (ringSheaf X.O) _).map_add)

/-- `homDegreeMap` vanishes if the first family is zero. -/
lemma homDegreeMap_zero_left (m : ∀ q, M.X q ⟶ M'.X q) (n : ℤ) :
    homDegreeMap X (fun p ↦ (0 : K'.X p ⟶ K.X p)) m n = 0 := by
  simpa using homDegreeMap_add_left X (fun p ↦ (0 : K'.X p ⟶ K.X p)) (fun p ↦ 0) m n

/-- The morphism `SheafHom(K, M) ⟶ SheafHom(K', M')` of `k : K' ⟶ K` and `m : M ⟶ M'`. -/
noncomputable def homMap (k : K' ⟶ K) (m : M ⟶ M') :
    (sheafHomComplex X K M).obj ⟶ (sheafHomComplex X K' M').obj where
  f n := homDegreeMap X k.f m.f n
  comm' n n' _ := by
    refine SheafHomComplex.hom_ext _ fun U s ↦ ?_
    rw [comp_val_app_apply, comp_val_app_apply, sectionsEquiv_homDegreeMap,
      SheafHomComplex.sectionsEquiv_d, SheafHomComplex.sectionsEquiv_d, sectionsEquiv_homDegreeMap,
      cochainConj_δ]

/-- `homMap` in degree `n`. -/
@[simp]
lemma homMap_f (k : K' ⟶ K) (m : M ⟶ M') (n : ℤ) :
    (homMap X k m).f n = homDegreeMap X k.f m.f n := rfl

/-- `homMap k m` is pre- and postcomposition with `k` and `m` on sections. -/
lemma sectionsIso_homMap_v (k : K' ⟶ K) (m : M ⟶ M') (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (s : ((sheafHomComplex X K M).obj.X n).val.obj (op U)) :
    (AddCommGrpCat.Hom.hom (((sheafHomComplex X K' M').sectionsIso U).hom.f n)
        (((homMap X k m).f n).val.app (op U) s)).v p q hpq =
      (k.f p).over U ≫
        (AddCommGrpCat.Hom.hom (((sheafHomComplex X K M).sectionsIso U).hom.f n) s).v p q hpq ≫
        (m.f q).over U := by
  rw [homMap_f, ← SheafHomComplex.sectionsEquiv_apply, sectionsEquiv_homDegreeMap, cochainConj_v,
    SheafHomComplex.sectionsEquiv_apply]

/-- The identities induce the identity of the internal Hom complex. -/
lemma homMap_id (K M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    homMap X (𝟙 K) (𝟙 M) = 𝟙 (sheafHomComplex X K M).obj :=
  HomologicalComplex.hom_ext _ _ fun n ↦ homDegreeMap_id X n

/-- `homMap` is functorial. -/
lemma homMap_comp (k : K' ⟶ K) (k' : K'' ⟶ K') (m : M ⟶ M') (m' : M' ⟶ M'') :
    homMap X k m ≫ homMap X k' m' = homMap X (k' ≫ k) (m ≫ m') :=
  HomologicalComplex.hom_ext _ _ fun n ↦ homDegreeMap_comp X k.f k'.f m.f m'.f n

end DegreeMap

end AlgebraicGeometry.RingedSite

end
