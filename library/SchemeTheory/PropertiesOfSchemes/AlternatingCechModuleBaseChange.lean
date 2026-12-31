/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Modules.AlternatingCechModuleFlat
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange

/-!
# Base change of the Čech complexes of a module

Let `f : X ⟶ Spec A` be separated, `X'` its base change along `Spec A' ⟶ Spec A` with projection
`g : X' ⟶ X`, `F` a quasi-coherent module on `X`, `U : I → X.Opens` a finite family of affine opens
and `U' i = g ⁻¹ᵁ U (e i)` for a bijection `e : I' ≃ I`. Then the Čech complexes of `g^* F` for `U'`
are the extensions of scalars of those of `F` for `U`.

## Main definitions

* `DCAG.Cech.cochainBaseChange`: the map of Čech cochains given by the pullback of sections
* `DCAG.Cech.cechModuleComplexBaseChangeIso`, `DCAG.Cech.alternatingCechModuleComplexBaseChangeIso`:
  the isomorphisms of complexes
* `DCAG.Cech.CechBaseChangeData`, `DCAG.Cech.cechBaseChangeData`: the two together, with their
  compatibility

## Main results

* `DCAG.Cech.isBaseChange_pi`: a finite product of base changes is a base change.
* `DCAG.Cech.isBaseChange_cochainBaseChangeₗ`,
  `DCAG.Cech.isBaseChange_alternatingCochainBaseChangeₗ`: the maps of cochains are base changes
  along `A → A'`.
* `DCAG.Cech.baseChangeIso_inclusion_commutes`: the isomorphisms commute with the inclusion of the
  alternating cochains.

## Implementation notes

The alternating cochains are a product over the strictly increasing tuples, for orders on `I` and
`I'` that are chosen in the proof. The terms of an extension of scalars of a complex are those of
the terms only by definition, so equations are stated for morphisms and checked at `1 ⊗ₜ s`.

## References

* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.Cech

/-- A finite product of base changes along `A → A'` is a base change. -/
theorem isBaseChange_pi {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    {ι : Type u} [Finite ι] (M : ι → Type u) (N : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] [∀ i, Module A' (N i)]
    [∀ i, IsScalarTower A A' (N i)]
    (c : ∀ i, M i →ₗ[A] N i) (hc : ∀ i, IsBaseChange A' (c i)) :
    IsBaseChange A' (LinearMap.pi fun i ↦ (c i).comp (LinearMap.proj i)) := by
  classical
  let _ := Fintype.ofFinite ι
  refine IsBaseChange.of_equiv
    (TensorProduct.piRight A A' A' M ≪≫ₗ LinearEquiv.piCongrRight fun i ↦ (hc i).equiv)
    fun x ↦ ?_
  funext i
  simp only [LinearEquiv.trans_apply, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, IsBaseChange.equiv_tmul,
    one_smul, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]

variable {X X' : Scheme.{u}} (g : X' ⟶ X)

/-- The preimage of a finite intersection of opens is the intersection of the preimages. -/
theorem preimage_iInf {ι : Type*} [Finite ι] (V : ι → X.Opens) :
    g ⁻¹ᵁ (⨅ k, V k) = ⨅ k, g ⁻¹ᵁ V k := by
  refine TopologicalSpace.Opens.ext ?_
  simp only [Scheme.Hom.coe_preimage, TopologicalSpace.Opens.coe_iInf, Set.preimage_iInter]

variable {I I' : Type u} (U : I → X.Opens) (U' : I' → X'.Opens) (e : I' ≃ I)

/-- If `U' i` is the preimage of `U (e i)` for all `i`, then the same holds for intersections over
tuples. -/
theorem inter_eq_preimage (hU' : ∀ i, U' i = g ⁻¹ᵁ U (e i)) {p : ℕ} (i : Fin p → I') :
    CechCochains.inter U' i = g ⁻¹ᵁ CechCochains.inter U (e ∘ i) := by
  simp only [CechCochains.inter, hU', preimage_iInf, Function.comp_apply]

variable (F : X.Modules) (hU' : ∀ i, U' i = g ⁻¹ᵁ U (e i))

/-- Pullback of sections commutes with restriction. -/
theorem map_comp_pullbackSections' {V W : X.Opens} (i : V ⟶ W) :
    F.presheaf.map i.op ≫ pullbackSections g F V =
      pullbackSections g F W ≫ ((Scheme.Modules.pullback g).obj F).presheaf.map
        ((Opens.map g.base).map i).op :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).mapPresheaf.naturality i.op

/-- Pullback of sections commutes with restriction, for sections over any opens in the preimages. -/
theorem pullbackSections_restr {V W : X.Opens} (h : V ≤ W) {V' : X'.Opens}
    (h' : V' ≤ g ⁻¹ᵁ W) (hV' : V' ≤ g ⁻¹ᵁ V) (s : Γ(F, W)) :
    CechCochains.restr ((Scheme.Modules.pullback g).obj F).presheaf hV'
        (pullbackSections g F V (CechCochains.restr F.presheaf h s)) =
      CechCochains.restr ((Scheme.Modules.pullback g).obj F).presheaf h'
        (pullbackSections g F W s) := by
  have hnat := congr($(map_comp_pullbackSections' g F (homOfLE h)) s)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hnat
  change CechCochains.restr _ hV' (pullbackSections g F V (F.presheaf.map (homOfLE h).op s)) = _
  rw [hnat]
  change (((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hV').op) _ = _
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  exact congr($(congrArg ((Scheme.Modules.pullback g).obj F).presheaf.map
    (Subsingleton.elim _ (homOfLE h').op)) (pullbackSections g F W s))

/-- The pullback of Čech cochains: at a tuple `i` it is the pullback of the value at `e ∘ i`. -/
def cochainBaseChange (p : ℕ) (s : CechCochains.Cochain U F.presheaf p) :
    CechCochains.Cochain U' ((Scheme.Modules.pullback g).obj F).presheaf p := fun i ↦
  CechCochains.restr ((Scheme.Modules.pullback g).obj F).presheaf
    (inter_eq_preimage g U U' e hU' i).le
    ((pullbackSections g F (CechCochains.inter U (e ∘ i))) (s (e ∘ i)))

/-- The value at `i` of the pullback of a Čech cochain. -/
private theorem cochainBaseChange_apply (p : ℕ) (s : CechCochains.Cochain U F.presheaf p)
    (i : Fin (p + 1) → I') :
    cochainBaseChange g U U' e F hU' p s i =
      CechCochains.restr ((Scheme.Modules.pullback g).obj F).presheaf
        (inter_eq_preimage g U U' e hU' i).le
        ((pullbackSections g F (CechCochains.inter U (e ∘ i))) (s (e ∘ i))) := rfl

/-- Pullback of Čech cochains is additive. -/
theorem cochainBaseChange_add (p : ℕ) (s t : CechCochains.Cochain U F.presheaf p) :
    cochainBaseChange g U U' e F hU' p (s + t) =
      cochainBaseChange g U U' e F hU' p s + cochainBaseChange g U U' e F hU' p t := by
  funext i
  simp only [cochainBaseChange, CechCochains.Cochain.add_apply, map_add]

/-- The value of the Čech differential at a tuple. -/
private theorem cechD_apply {Y : TopCat} {J : Type*} (V : J → Opens Y)
    (ℱ : TopCat.Presheaf Ab Y) (p : ℕ) (s : CechCochains.Cochain V ℱ p) (i : Fin (p + 2) → J) :
    CechCochains.cechD V ℱ p s i =
      ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        CechCochains.restr ℱ (CechCochains.inter_le_omit V i j) (s (i ∘ j.succAbove)) := rfl

/-- The isomorphism of sections for a permutation of a tuple is a restriction. -/
private theorem permIso_eq_restr {Y : TopCat} {J : Type*} (V : J → Opens Y)
    (ℱ : TopCat.Presheaf Ab Y) {p : ℕ} (i : Fin (p + 1) → J) (σ : Equiv.Perm (Fin (p + 1)))
    (x : (ℱ.obj (op (CechCochains.inter V i)) : Type _)) :
    CechCochains.permIso V ℱ i σ x =
      CechCochains.restr ℱ (CechCochains.inter_comp_perm V i σ).le x := by
  unfold CechCochains.permIso CechCochains.restr
  rw [Subsingleton.elim (eqToHom (by rw [CechCochains.inter_comp_perm V i σ]))
    (homOfLE (CechCochains.inter_comp_perm V i σ).le)]

/-- Pullback of Čech cochains commutes with the differentials. -/
theorem cochainBaseChange_cechD (p : ℕ) (s : CechCochains.Cochain U F.presheaf p) :
    CechCochains.cechD U' ((Scheme.Modules.pullback g).obj F).presheaf p
        (cochainBaseChange g U U' e F hU' p s) =
      cochainBaseChange g U U' e F hU' (p + 1) (CechCochains.cechD U F.presheaf p s) := by
  funext i
  rw [cechD_apply, cochainBaseChange_apply, cechD_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cochainBaseChange_apply, CechCochains.restr_restr, map_zsmul, map_zsmul]
  congr 1
  exact (pullbackSections_restr g F (CechCochains.inter_le_omit U (e ∘ i) j) _ _
    (s (e ∘ (i ∘ j.succAbove)))).symm

/-- The pullback of an alternating Čech cochain is alternating. -/
theorem cochainBaseChange_isAlternating (p : ℕ) (s : CechCochains.Cochain U F.presheaf p)
    (hs : CechCochains.IsAlternating U F.presheaf s) :
    CechCochains.IsAlternating U' ((Scheme.Modules.pullback g).obj F).presheaf
      (cochainBaseChange g U U' e F hU' p s) := by
  refine ⟨fun i hi ↦ ?_, fun i a b hab ↦ ?_⟩
  · have : ¬ Function.Injective (e ∘ i) := fun hinj ↦ hi hinj.of_comp
    simp only [cochainBaseChange, hs.1 _ this, map_zero]
  · have key : s (e ∘ i ∘ Equiv.swap a b) = -CechCochains.restr F.presheaf
        (CechCochains.inter_comp_perm U (e ∘ i) (Equiv.swap a b)).le (s (e ∘ i)) :=
      (hs.2 (e ∘ i) a b hab).trans (by rw [permIso_eq_restr])
    rw [cochainBaseChange_apply, cochainBaseChange_apply, permIso_eq_restr,
      CechCochains.restr_restr, key, map_neg, map_neg]
    congr 1
    exact pullbackSections_restr g F (CechCochains.inter_comp_perm U (e ∘ i) (Equiv.swap a b)).le
      _ _ (s (e ∘ i))

variable {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
  (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of A'))

/-- Pullback of Čech cochains is semilinear over `φ`. -/
theorem cochainBaseChange_smul
    (hbase : ∀ W : X.Opens,
      baseRingHom f W ≫ g.app W = CommRingCat.ofHom φ ≫ baseRingHom f' (g ⁻¹ᵁ W))
    (p : ℕ) (a : A) (s : CechCochains.Cochain U F.presheaf p) :
    letI := cochainModule f U F p
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    cochainBaseChange g U U' e F hU' p (a • s) =
      φ a • cochainBaseChange g U U' e F hU' p s := by
  let _ := cochainModule f U F p
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  funext i
  rw [cochain_smul_apply]
  rw [cochainBaseChange_apply, cochainBaseChange_apply, cochain_smul_apply, pullbackSections_smul]
  have hb := congr($(hbase (CechCochains.inter U (e ∘ i))).hom a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at hb
  change ((Scheme.Modules.pullback g).obj F).presheaf.map
      (homOfLE (inter_eq_preimage g U U' e hU' i).le).op (_ • _) = _
  rw [show (g.app (CechCochains.inter U (e ∘ i))).hom
      ((baseRingHom f (CechCochains.inter U (e ∘ i))).hom a) =
      (baseRingHom f' (g ⁻¹ᵁ CechCochains.inter U (e ∘ i))).hom (φ a) from hb,
    Scheme.Modules.map_smul, map_baseRingHom_apply]
  rfl

/-- The `A`-module structure on the sections of `g^* F` given by `φ`. -/
@[instance_reducible]
def baseSectionsModule (W' : X'.Opens) :
    Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
  letI := sectionsModule f' ((Scheme.Modules.pullback g).obj F) W'
  Module.compHom _ φ

/-- The rings `A` and `A'` and the sections of `g^* F` form a scalar tower. -/
theorem isScalarTowerBaseSections (W' : X'.Opens) :
    letI : Algebra A A' := φ.toAlgebra
    letI := sectionsModule f' ((Scheme.Modules.pullback g).obj F) W'
    letI := baseSectionsModule g F φ f' W'
    IsScalarTower A A' Γ((Scheme.Modules.pullback g).obj F, W') :=
  let _ : Algebra A A' := φ.toAlgebra
  let _ := sectionsModule f' ((Scheme.Modules.pullback g).obj F) W'
  let _ := baseSectionsModule g F φ f' W'
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable (hbase : ∀ W : X.Opens,
  baseRingHom f W ≫ g.app W = CommRingCat.ofHom φ ≫ baseRingHom f' (g ⁻¹ᵁ W))

/-- Pullback of sections as an `A`-linear map. -/
def pullbackSectionsBaseₗ (W : X.Opens) :
    letI := sectionsModule f F W
    letI := baseSectionsModule g F φ f' (g ⁻¹ᵁ W)
    Γ(F, W) →ₗ[A] Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
  letI := sectionsModule f F W
  letI := baseSectionsModule g F φ f' (g ⁻¹ᵁ W)
  { toFun := pullbackSections g F W
    map_add' := map_add _
    map_smul' := fun a s ↦ by
      have hb := congr($(hbase W).hom a)
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at hb
      change pullbackSections g F W ((baseRingHom f W).hom a • s) =
        (baseRingHom f' (g ⁻¹ᵁ W)).hom (φ a) • pullbackSections g F W s
      rw [pullbackSections_smul]
      exact congrArg (· • pullbackSections g F W s) hb }

/-- For a quasi-coherent module and an affine open `W` with affine preimage, pullback of sections
over `W` is a base change along `A → A'` if `Γ(X', g ⁻¹ᵁ W)` is the pushout of `Γ(X, W)` and
`A'`. -/
theorem isBaseChange_pullbackSectionsBaseₗ [F.IsQuasicoherent] {W : X.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen (g ⁻¹ᵁ W))
    (hpush : IsPushout (baseRingHom f W) (CommRingCat.ofHom φ)
      (g.app W) (baseRingHom f' (g ⁻¹ᵁ W))) :
    letI : Algebra A A' := φ.toAlgebra
    letI := sectionsModule f F W
    letI := sectionsModule f' ((Scheme.Modules.pullback g).obj F) (g ⁻¹ᵁ W)
    letI := baseSectionsModule g F φ f' (g ⁻¹ᵁ W)
    letI := isScalarTowerBaseSections g F φ f' (g ⁻¹ᵁ W)
    IsBaseChange A' (pullbackSectionsBaseₗ g F φ f f' hbase W) := by
  let _ : Algebra A A' := φ.toAlgebra
  let _ := sectionsModule f F W
  let _ := sectionsModule f' ((Scheme.Modules.pullback g).obj F) (g ⁻¹ᵁ W)
  let _ := baseSectionsModule g F φ f' (g ⁻¹ᵁ W)
  let _ := isScalarTowerBaseSections g F φ f' (g ⁻¹ᵁ W)
  let _ : Algebra A Γ(X, W) := baseAlgebra f W
  let _ : Algebra A' Γ(X', g ⁻¹ᵁ W) := baseAlgebra f' (g ⁻¹ᵁ W)
  let _ : Algebra Γ(X, W) Γ(X', g ⁻¹ᵁ W) := algebraPullbackSections g W
  let _ : Algebra A Γ(X', g ⁻¹ᵁ W) := ((g.app W).hom.comp (baseRingHom f W).hom).toAlgebra
  let _ := modulePullbackSections g F W
  have hw : ((g.app W).hom.comp (baseRingHom f W).hom) =
      ((baseRingHom f' (g ⁻¹ᵁ W)).hom.comp φ) := congrArg CommRingCat.Hom.hom hpush.w
  have _ : IsScalarTower A Γ(X, W) Γ(X', g ⁻¹ᵁ W) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower A A' Γ(X', g ⁻¹ᵁ W) := IsScalarTower.of_algebraMap_eq' hw
  have _ : IsScalarTower A Γ(X, W) Γ(F, W) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower A' Γ(X', g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower Γ(X, W) Γ(X', g ⁻¹ᵁ W)
      Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower A Γ(X, W) Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ congrArg (· • x) (DFunLike.congr_fun hw a)
  have _ : Algebra.IsPushout A A' Γ(X, W) Γ(X', g ⁻¹ᵁ W) :=
    ((CommRingCat.isPushout_iff_isPushout (R := A) (R' := Γ(X, W)) (S := A')
      (S' := Γ(X', g ⁻¹ᵁ W))).mp hpush).symm
  exact isBaseChange_restrictScalars_of_isPushout (pullbackSectionsₗ g F W)
    (isBaseChange_pullbackSectionsₗ g F hW hW')

/-- Restriction from an open to itself is the identity. -/
theorem restr_self {Y : TopCat} (ℱ : TopCat.Presheaf Ab Y) {V : Opens Y} (h : V ≤ V)
    (x : (ℱ.obj (op V) : Type _)) : CechCochains.restr ℱ h x = x := by
  unfold CechCochains.restr
  exact congr($((congrArg ℱ.map (Subsingleton.elim _ _)).trans (ℱ.map_id _)) x)

/-- Restriction of sections as an `A'`-linear map. -/
def sectionsRestrₗ (G : X'.Modules) {V W : X'.Opens} (hWV : W ≤ V) :
    letI := sectionsModule f' G V
    letI := sectionsModule f' G W
    Γ(G, V) →ₗ[A'] Γ(G, W) :=
  letI := sectionsModule f' G V
  letI := sectionsModule f' G W
  { toFun := CechCochains.restr G.presheaf hWV
    map_add' := map_add _
    map_smul' := fun a x ↦ by
      change (G.presheaf.map (homOfLE hWV).op) ((baseRingHom f' V).hom a • x) = _
      rw [Scheme.Modules.map_smul, map_baseRingHom_apply]
      rfl }

/-- Restriction of sections between equal opens as an `A'`-linear equivalence. -/
def sectionsCongrₗ (G : X'.Modules) {V W : X'.Opens} (h : V = W) :
    letI := sectionsModule f' G V
    letI := sectionsModule f' G W
    Γ(G, V) ≃ₗ[A'] Γ(G, W) :=
  letI := sectionsModule f' G V
  letI := sectionsModule f' G W
  LinearEquiv.ofLinearMap (sectionsRestrₗ f' G h.ge) (sectionsRestrₗ f' G h.le)
    (LinearMap.ext fun x ↦
      ((CechCochains.restr_restr G.presheaf h.le h.ge x).trans (restr_self G.presheaf _ x)))
    (LinearMap.ext fun x ↦
      ((CechCochains.restr_restr G.presheaf h.ge h.le x).trans (restr_self G.presheaf _ x)))

/-- The `A`-module structure on the Čech cochains of `g^* F` given by `φ`. -/
@[instance_reducible]
def baseCochainModule (p : ℕ) :
    Module A (CechCochains.Cochain U' ((Scheme.Modules.pullback g).obj F).presheaf p) :=
  letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  Module.compHom _ φ

/-- The rings `A` and `A'` and the Čech cochains of `g^* F` form a scalar tower. -/
theorem isScalarTowerBaseCochain (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseCochainModule g U' F φ f' p
    IsScalarTower A A' (CechCochains.Cochain U' ((Scheme.Modules.pullback g).obj F).presheaf p) :=
  let _ : Algebra A A' := φ.toAlgebra
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseCochainModule g U' F φ f' p
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Pullback of Čech cochains as an `A`-linear map. -/
def cochainBaseChangeₗ (p : ℕ) :
    letI := cochainModule f U F p
    letI := baseCochainModule g U' F φ f' p
    CechCochains.Cochain U F.presheaf p →ₗ[A]
      CechCochains.Cochain U' ((Scheme.Modules.pullback g).obj F).presheaf p :=
  letI := cochainModule f U F p
  letI := baseCochainModule g U' F φ f' p
  { toFun := cochainBaseChange g U U' e F hU' p
    map_add' := cochainBaseChange_add g U U' e F hU' p
    map_smul' := fun a s ↦ cochainBaseChange_smul g U U' e F hU' φ f f' hbase p a s }

/-- The bijection of tuples given by `e`. -/
def tupleEquiv (p : ℕ) : (Fin (p + 1) → I) ≃ (Fin (p + 1) → I') :=
  Equiv.arrowCongr (Equiv.refl _) e.symm

/-- Pullback of the sections over the intersection of the `U (e (j k))`, as a linear map to the
sections over that of the `U' (j k)`. -/
private def pullbackInterₗ {p : ℕ} (j : Fin (p + 1) → I') :
    letI := sectionsModule f F (CechCochains.inter U (e ∘ j))
    letI := baseSectionsModule g F φ f' (CechCochains.inter U' j)
    Γ(F, CechCochains.inter U (e ∘ j)) →ₗ[A]
      Γ((Scheme.Modules.pullback g).obj F, CechCochains.inter U' j) :=
  letI : Algebra A A' := φ.toAlgebra
  letI : ∀ W : X.Opens, Module A Γ(F, W) := fun _ ↦ sectionsModule f F _
  letI : ∀ W' : X'.Opens, Module A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ sectionsModule f' _ _
  letI : ∀ W' : X'.Opens, Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ baseSectionsModule g F φ f' _
  haveI : ∀ W' : X'.Opens, IsScalarTower A A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ isScalarTowerBaseSections g F φ f' _
  ((sectionsCongrₗ f' ((Scheme.Modules.pullback g).obj F)
    (inter_eq_preimage g U U' e hU' j).symm).restrictScalars A).toLinearMap.comp
    (pullbackSectionsBaseₗ g F φ f f' hbase (CechCochains.inter U (e ∘ j)))

/-- Pullback of sections over an intersection of affine opens is a base change along `A → A'`. -/
private theorem isBaseChange_pullbackInterₗ [IsSeparated f] [F.IsQuasicoherent]
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (hUaff : ∀ i, IsAffineOpen (U i)) {p : ℕ} (j : Fin (p + 1) → I') :
    letI : Algebra A A' := φ.toAlgebra
    letI := sectionsModule f F (CechCochains.inter U (e ∘ j))
    letI := sectionsModule f' ((Scheme.Modules.pullback g).obj F) (CechCochains.inter U' j)
    letI := baseSectionsModule g F φ f' (CechCochains.inter U' j)
    letI := isScalarTowerBaseSections g F φ f' (CechCochains.inter U' j)
    IsBaseChange A' (pullbackInterₗ g U U' e F hU' φ f f' hbase j) := by
  let _ : Algebra A A' := φ.toAlgebra
  let _ : ∀ W : X.Opens, Module A Γ(F, W) := fun _ ↦ sectionsModule f F _
  let _ : ∀ W' : X'.Opens, Module A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ sectionsModule f' _ _
  let _ : ∀ W' : X'.Opens, Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ baseSectionsModule g F φ f' _
  have _ : ∀ W' : X'.Opens, IsScalarTower A A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ isScalarTowerBaseSections g F φ f' _
  have hW : IsAffineOpen (CechCochains.inter U (e ∘ j)) := inter_isAffineOpen f U hUaff _
  have h := isBaseChange_pullbackSectionsBaseₗ g F φ f f' hbase hW
    (isAffineOpen_preimage_of_isPullback φ f f' g hsq hW)
    (isPushout_baseRingHom φ f f' g hsq hW)
  refine (IsBaseChange.iff_of_equiv_comm (LinearEquiv.refl A _)
    (sectionsCongrₗ f' ((Scheme.Modules.pullback g).obj F)
      (inter_eq_preimage g U U' e hU' j).symm) ?_).mp h
  rfl

/-- For a separated morphism, a quasi-coherent module and a finite family of affine opens, pullback
of Čech cochains is a base change along `A → A'`. -/
theorem isBaseChange_cochainBaseChangeₗ [Finite I] [IsSeparated f] [F.IsQuasicoherent]
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (hUaff : ∀ i, IsAffineOpen (U i)) (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    letI := cochainModule f U F p
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseCochainModule g U' F φ f' p
    letI := isScalarTowerBaseCochain g U' F φ f' p
    IsBaseChange A' (cochainBaseChangeₗ g U U' e F hU' φ f f' hbase p) := by
  let _ : Algebra A A' := φ.toAlgebra
  let _ : ∀ W : X.Opens, Module A Γ(F, W) := fun _ ↦ sectionsModule f F _
  let _ : ∀ W' : X'.Opens, Module A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ sectionsModule f' _ _
  let _ : ∀ W' : X'.Opens, Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ baseSectionsModule g F φ f' _
  let _ := cochainModule f U F p
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseCochainModule g U' F φ f' p
  let _ := isScalarTowerBaseCochain g U' F φ f' p
  have _ : ∀ W' : X'.Opens, IsScalarTower A A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ isScalarTowerBaseSections g F φ f' _
  have _ : Finite I' := Finite.of_equiv I e.symm
  have hpi := isBaseChange_pi _ _ (pullbackInterₗ g U U' e F hU' φ f f' hbase (p := p))
    fun j ↦ isBaseChange_pullbackInterₗ g U U' e F hU' φ f f' hbase hsq hUaff j
  refine (IsBaseChange.iff_of_equiv_comm
    (LinearEquiv.piCongrLeft' A (fun i : Fin (p + 1) → I ↦ Γ(F, CechCochains.inter U i))
      (tupleEquiv e p))
    (LinearEquiv.refl A'
      (CechCochains.Cochain U' ((Scheme.Modules.pullback g).obj F).presheaf p)) ?_).mpr hpi
  rfl

/-- The `A`-module structure on the alternating Čech cochains of `g^* F` given by `φ`. -/
@[instance_reducible]
def baseAlternatingModule (p : ℕ) :
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    Module A (alternatingSubmodule f' U' ((Scheme.Modules.pullback g).obj F) p) :=
  letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  Module.compHom _ φ

/-- The rings `A` and `A'` and the alternating Čech cochains of `g^* F` form a scalar tower. -/
theorem isScalarTowerBaseAlternating (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseAlternatingModule g U' F φ f' p
    IsScalarTower A A' (alternatingSubmodule f' U' ((Scheme.Modules.pullback g).obj F) p) :=
  let _ : Algebra A A' := φ.toAlgebra
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseAlternatingModule g U' F φ f' p
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Pullback of alternating Čech cochains as an `A`-linear map. -/
def alternatingCochainBaseChangeₗ (p : ℕ) :
    letI := cochainModule f U F p
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseAlternatingModule g U' F φ f' p
    alternatingSubmodule f U F p →ₗ[A]
      alternatingSubmodule f' U' ((Scheme.Modules.pullback g).obj F) p :=
  letI := cochainModule f U F p
  letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  letI := baseAlternatingModule g U' F φ f' p
  { toFun := fun s ↦ ⟨cochainBaseChange g U U' e F hU' p s.1,
      cochainBaseChange_isAlternating g U U' e F hU' p s.1 s.2⟩
    map_add' := fun s t ↦ Subtype.ext (cochainBaseChange_add g U U' e F hU' p s.1 t.1)
    map_smul' := fun a s ↦
      Subtype.ext (cochainBaseChange_smul g U U' e F hU' φ f f' hbase p a s.1) }

/-- The `A`-module structure, through `φ`, on the cochains of `g^* F` on ordered index sets. -/
@[instance_reducible]
private def baseOrdCochainModule [LinearOrder I'] (p : ℕ) :
    Module A (CechCochains.OrdCochain U' ((Scheme.Modules.pullback g).obj F).presheaf p) :=
  letI : ∀ W' : X'.Opens, Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ baseSectionsModule g F φ f' _
  inferInstanceAs (Module A (∀ j : CechCochains.OrdIndex (I := I') p,
    Γ((Scheme.Modules.pullback g).obj F, CechCochains.inter U' j.1)))

/-- The rings `A` and `A'` and the cochains of `g^* F` on ordered index sets form a scalar tower. -/
private theorem isScalarTowerBaseOrdCochain [LinearOrder I'] (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    letI := ordCochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseOrdCochainModule g U' F φ f' p
    IsScalarTower A A'
      (CechCochains.OrdCochain U' ((Scheme.Modules.pullback g).obj F).presheaf p) := by
  let _ : Algebra A A' := φ.toAlgebra
  let _ := ordCochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseOrdCochainModule g U' F φ f' p
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable [Finite I] [IsSeparated f] [F.IsQuasicoherent]
  (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
  (hUaff : ∀ i, IsAffineOpen (U i))

/-- The isomorphism of the extension of scalars of the Čech cochains of `F` with those of
`g^* F`. -/
def cechModuleObjBaseChangeIso (p : ℕ) :
    (ModuleCat.extendScalars φ).obj (cechModuleObj f U F p) ≅
      cechModuleObj f' U' ((Scheme.Modules.pullback g).obj F) p :=
  letI : Algebra A A' := φ.toAlgebra
  letI := cochainModule f U F p
  letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  letI := baseCochainModule g U' F φ f' p
  letI := isScalarTowerBaseCochain g U' F φ f' p
  (isBaseChange_cochainBaseChangeₗ g U U' e F hU' φ f f' hbase hsq hUaff p).equiv.toModuleIso

/-- The isomorphism `cechModuleObjBaseChangeIso` maps `1 ⊗ₜ s` to the pullback of `s`. -/
theorem cechModuleObjBaseChangeIso_hom_one_tmul (p : ℕ)
    (s : CechCochains.Cochain U F.presheaf p) :
    letI : Algebra A A' := φ.toAlgebra
    letI := cochainModule f U F p
    (cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom
        ((1 : A') ⊗ₜ[A] s) =
      cochainBaseChange g U U' e F hU' p s :=
  let _ : Algebra A A' := φ.toAlgebra
  let _ := cochainModule f U F p
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseCochainModule g U' F φ f' p
  let _ := isScalarTowerBaseCochain g U' F φ f' p
  ((isBaseChange_cochainBaseChangeₗ g U U' e F hU' φ f f' hbase hsq hUaff p).equiv_tmul 1 s).trans
    (one_smul _ _)

/-- The isomorphisms `cechModuleObjBaseChangeIso` commute with the differentials. -/
theorem cechModuleObjBaseChangeIso_comm (p : ℕ) :
    (cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom ≫
        cechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p =
      (ModuleCat.extendScalars φ).map (cechModuleDiff f U F p) ≫
        (cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff (p + 1)).hom := by
  refine ModuleCat.ExtendScalars.hom_ext fun s ↦ ?_
  change cechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p
      ((cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom
        ((1 : A') ⊗ₜ[A] s)) =
    (cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff (p + 1)).hom
      ((ModuleCat.extendScalars φ).map (cechModuleDiff f U F p) ((1 : A') ⊗ₜ[A] s))
  refine Eq.trans (congrArg (fun x ↦ cechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p x)
    (cechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU' φ f f' hbase hsq hUaff p s)) ?_
  refine Eq.trans (cochainBaseChange_cechD g U U' e F hU' p s) ?_
  exact (cechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU' φ f f' hbase hsq hUaff (p + 1)
    (CechCochains.cechD U F.presheaf p s)).symm

/-- The isomorphism of the extension of scalars of the Čech complex of `F` with that of `g^* F`. -/
def cechModuleComplexBaseChangeIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (cechModuleComplex f U F) ≅
      cechModuleComplex f' U' ((Scheme.Modules.pullback g).obj F) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ cechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p) ?_
  rintro p q (rfl : p + 1 = q)
  rw [Functor.mapHomologicalComplex_obj_d, cechModuleComplex_d, cechModuleComplex_d]
  exact cechModuleObjBaseChangeIso_comm g U U' e F hU' φ f f' hbase hsq hUaff p

/-- The bijection of strictly increasing tuples given by an isomorphism of orders. -/
def ordIndexEquiv {J J' : Type u} [LinearOrder J] [LinearOrder J'] (ε : J' ≃ J)
    (hε : StrictMono ε) (hε' : StrictMono ε.symm) (p : ℕ) :
    CechCochains.OrdIndex (I := J) p ≃ CechCochains.OrdIndex (I := J') p where
  toFun i := ⟨ε.symm ∘ i.1, hε'.comp i.2⟩
  invFun j := ⟨ε ∘ j.1, hε.comp j.2⟩
  left_inv i := Subtype.ext (funext fun k ↦ ε.apply_symm_apply (i.1 k))
  right_inv j := Subtype.ext (funext fun k ↦ ε.symm_apply_apply (j.1 k))

include hsq hUaff in
/-- Pullback of alternating Čech cochains is a base change along `A → A'`. -/
theorem isBaseChange_alternatingCochainBaseChangeₗ (p : ℕ) :
    letI : Algebra A A' := φ.toAlgebra
    letI := cochainModule f U F p
    letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
    letI := baseAlternatingModule g U' F φ f' p
    letI := isScalarTowerBaseAlternating g U' F φ f' p
    IsBaseChange A' (alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase p) := by
  classical
  let _ : Algebra A A' := φ.toAlgebra
  let _ : ∀ W : X.Opens, Module A Γ(F, W) := fun _ ↦ sectionsModule f F _
  let _ : ∀ W' : X'.Opens, Module A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ sectionsModule f' _ _
  let _ : ∀ W' : X'.Opens, Module A Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ baseSectionsModule g F φ f' _
  have _ : ∀ W' : X'.Opens, IsScalarTower A A' Γ((Scheme.Modules.pullback g).obj F, W') :=
    fun _ ↦ isScalarTowerBaseSections g F φ f' _
  let _ := cochainModule f U F p
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseAlternatingModule g U' F φ f' p
  let _ := isScalarTowerBaseAlternating g U' F φ f' p
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder I' := LinearOrder.lift' e e.injective
  let _ := ordCochainModule f U F p
  let _ := ordCochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseOrdCochainModule g U' F φ f' p
  have _ := isScalarTowerBaseOrdCochain g U' F φ f' p
  have _ : Finite I' := Finite.of_equiv I e.symm
  have hpi := isBaseChange_pi _ _ _ fun j : CechCochains.OrdIndex (I := I') p ↦
    isBaseChange_pullbackInterₗ g U U' e F hU' φ f f' hbase hsq hUaff j.1
  exact (IsBaseChange.iff_of_equiv_comm (ordLinearEquiv f U F p ≪≫ₗ LinearEquiv.piCongrLeft' A
      (fun i : CechCochains.OrdIndex (I := I) p ↦ Γ(F, CechCochains.inter U i.1))
      (ordIndexEquiv e (fun _ _ h ↦ h) (OrderIso.strictMono (OrderIso.symm ⟨e, Iff.rfl⟩)) p))
    (ordLinearEquiv f' U' ((Scheme.Modules.pullback g).obj F) p) rfl).mpr hpi

/-- The isomorphism of the extension of scalars of the alternating Čech cochains of `F` with those
of `g^* F`. -/
def alternatingCechModuleObjBaseChangeIso (p : ℕ) :
    (ModuleCat.extendScalars φ).obj (alternatingCechModuleObj f U F p) ≅
      alternatingCechModuleObj f' U' ((Scheme.Modules.pullback g).obj F) p :=
  letI : Algebra A A' := φ.toAlgebra
  letI := cochainModule f U F p
  letI := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  letI := baseAlternatingModule g U' F φ f' p
  letI := isScalarTowerBaseAlternating g U' F φ f' p
  (isBaseChange_alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase hsq hUaff
    p).equiv.toModuleIso

/-- The isomorphism `alternatingCechModuleObjBaseChangeIso` maps `1 ⊗ₜ s` to the pullback of `s`. -/
theorem alternatingCechModuleObjBaseChangeIso_hom_one_tmul (p : ℕ)
    (s : alternatingCechModuleObj f U F p) :
    letI : Algebra A A' := φ.toAlgebra
    (alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom
        ((1 : A') ⊗ₜ[A] s) =
      alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase p s :=
  let _ : Algebra A A' := φ.toAlgebra
  let _ := cochainModule f U F p
  let _ := cochainModule f' U' ((Scheme.Modules.pullback g).obj F) p
  let _ := baseAlternatingModule g U' F φ f' p
  let _ := isScalarTowerBaseAlternating g U' F φ f' p
  ((isBaseChange_alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase hsq hUaff
    p).equiv_tmul 1 s).trans (one_smul _ _)

/-- The isomorphisms `alternatingCechModuleObjBaseChangeIso` commute with the differentials. -/
theorem alternatingCechModuleObjBaseChangeIso_comm (p : ℕ) :
    (alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom ≫
        alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p =
      (ModuleCat.extendScalars φ).map (alternatingCechModuleDiff f U F p) ≫
        (alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff
          (p + 1)).hom := by
  refine ModuleCat.ExtendScalars.hom_ext fun s ↦ ?_
  change alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p
      ((alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p).hom
        ((1 : A') ⊗ₜ[A] s)) =
    (alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff (p + 1)).hom
      ((ModuleCat.extendScalars φ).map (alternatingCechModuleDiff f U F p) ((1 : A') ⊗ₜ[A] s))
  have h2 : alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p
        (alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase p s) =
      alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase (p + 1)
        (alternatingCechModuleD f U F p s) :=
    Subtype.ext (cochainBaseChange_cechD g U U' e F hU' p s.1)
  refine Eq.trans (congrArg
    (fun x ↦ alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g).obj F) p x)
    (alternatingCechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU' φ f f' hbase hsq hUaff
      p s)) ?_
  refine h2.trans ?_
  exact (alternatingCechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU' φ f f' hbase hsq hUaff
    (p + 1) (alternatingCechModuleD f U F p s)).symm

/-- The isomorphism of the extension of scalars of the alternating Čech complex of `F` with that of
`g^* F`. -/
def alternatingCechModuleComplexBaseChangeIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (alternatingCechModuleComplex f U F) ≅
      alternatingCechModuleComplex f' U' ((Scheme.Modules.pullback g).obj F) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ alternatingCechModuleObjBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff p) ?_
  rintro p q (rfl : p + 1 = q)
  rw [Functor.mapHomologicalComplex_obj_d, alternatingCechModuleComplex_d,
    alternatingCechModuleComplex_d]
  exact alternatingCechModuleObjBaseChangeIso_comm g U U' e F hU' φ f f' hbase hsq hUaff p

/-- The isomorphisms of Čech complexes commute with the inclusions of the alternating complexes. -/
theorem baseChangeIso_inclusion_commutes :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (alternatingCechModuleComplexInclusion f U F) ≫
      (cechModuleComplexBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff).hom =
    (alternatingCechModuleComplexBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff).hom ≫
      alternatingCechModuleComplexInclusion f' U' ((Scheme.Modules.pullback g).obj F) := by
  refine HomologicalComplex.hom_ext _ _ (fun p ↦ ?_)
  refine ModuleCat.ExtendScalars.hom_ext fun s ↦ ?_
  change (cechModuleComplexBaseChangeIso g U U' e F hU' φ f f' hbase hsq hUaff).hom.f p
      ((ModuleCat.extendScalars φ).map (alternatingCechModuleSubtype f U F p)
        ((1 : A') ⊗ₜ[A] s)) =
    alternatingCechModuleSubtype f' U' ((Scheme.Modules.pullback g).obj F) p
      ((alternatingCechModuleComplexBaseChangeIso g U U' e F hU' φ f f' hbase hsq
        hUaff).hom.f p ((1 : A') ⊗ₜ[A] s))
  refine Eq.trans (cechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU' φ f f' hbase hsq hUaff
    p s.1) ?_
  exact congrArg Subtype.val (alternatingCechModuleObjBaseChangeIso_hom_one_tmul g U U' e F hU'
    φ f f' hbase hsq hUaff p s).symm

/-- Isomorphisms of the extensions of scalars of the two Čech complexes of `F` with those of `g^* F`
that commute with the inclusions of the alternating complexes. -/
structure CechBaseChangeData {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of A')) (g : X' ⟶ X)
    (F : X.Modules) {I I' : Type u} (U : I → X.Opens) (U' : I' → X'.Opens) where
  /-- The isomorphism for the alternating Čech complex. -/
  alternatingIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (alternatingCechModuleComplex f U F) ≅
      alternatingCechModuleComplex f' U' ((Scheme.Modules.pullback g).obj F)
  /-- The isomorphism for the Čech complex. -/
  usualIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (cechModuleComplex f U F) ≅
      cechModuleComplex f' U' ((Scheme.Modules.pullback g).obj F)
  /-- The isomorphisms commute with the inclusions. -/
  inclusion_commutes :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (alternatingCechModuleComplexInclusion f U F) ≫ usualIso.hom =
      alternatingIso.hom ≫
        alternatingCechModuleComplexInclusion f' U' ((Scheme.Modules.pullback g).obj F)

/-- The isomorphisms for a separated morphism to an affine base, a quasi-coherent module and a
finite family of affine opens. -/
def cechBaseChangeData {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsSeparated f] (f' : X' ⟶ Spec (.of A'))
    (g : X' ⟶ X) (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (F : X.Modules) [F.IsQuasicoherent] {I I' : Type u} [Finite I]
    (U : I → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i)) (U' : I' → X'.Opens)
    (e : I' ≃ I) (hU' : ∀ i, U' i = g ⁻¹ᵁ U (e i)) :
    CechBaseChangeData φ f f' g F U U' where
  alternatingIso := alternatingCechModuleComplexBaseChangeIso g U U' e F hU' φ f f'
    (fun W ↦ baseRingHom_comp_app φ f f' g hsq W) hsq hUaff
  usualIso := cechModuleComplexBaseChangeIso g U U' e F hU' φ f f'
    (fun W ↦ baseRingHom_comp_app φ f f' g hsq W) hsq hUaff
  inclusion_commutes := baseChangeIso_inclusion_commutes g U U' e F hU' φ f f'
    (fun W ↦ baseRingHom_comp_app φ f f' g hsq W) hsq hUaff

end DCAG.Cech
