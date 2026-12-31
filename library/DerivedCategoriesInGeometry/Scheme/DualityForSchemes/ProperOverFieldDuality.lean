/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverFieldDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import Preliminaries.CohomologyOfSheaves.DerivedGlobalSectionsPushforward
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationOfSubsingleton
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Duality for a scheme over a field

Let `f : X ⟶ Spec k` be a quasi-compact quasi-separated scheme over a field, for instance a proper
one, and let `ω_X = f^×(𝒪_{Spec k})`, where `f^×` is the right adjoint of `Rf_*` on `D_QCoh`.  For
`K` in `D_QCoh(𝒪_X)` there is an isomorphism `Hom(K, ω_X) ≅ Hom_k(H⁰(X, K), k)`, natural in `K`.
This is [Stacks, Tag 0BS2 (4)] in degree zero.

## Main definitions

* `DCAG.Duality.dualizingComplexOverField`: the complex `ω_X`.
* `DCAG.Duality.derivedCohomologyOverField`: the cohomology `H^i(X, K)` of a complex, a vector
  space over `k`.
* `DCAG.Duality.dualityAddEquivZero`: the duality in degree zero.
* `DCAG.Duality.derivedCohomologyShiftNatIso`: `H⁰(X, K⟦j⟧) ≅ H^j(X, K)`.

## Main results

* `DCAG.Duality.dualityAddEquivZero_naturality`: the duality is natural in `K`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-! ### Isomorphisms of groups of morphisms -/

/-- A fully faithful additive functor induces an isomorphism of the groups of morphisms. -/
def fullyFaithfulHomAddEquiv {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {F : C ⥤ D} (hF : F.FullyFaithful) [F.Additive] (A B : C) :
    (A ⟶ B) ≃+ (F.obj A ⟶ F.obj B) where
  __ := hF.homEquiv
  map_add' _ _ := F.map_add

/-- Isomorphisms `A ≅ A'` and `B ≅ B'` induce an isomorphism of the groups of morphisms. -/
def homCongrAddEquiv {C : Type*} [Category C] [Preadditive C] {A B A' B' : C}
    (e : A ≅ A') (e' : B ≅ B') : (A ⟶ B) ≃+ (A' ⟶ B') :=
  (Linear.homCongr ℤ e e').toAddEquiv

/-- `homCongrAddEquiv e e'` sends `h` to `e.inv ≫ h ≫ e'.hom`. -/
theorem homCongrAddEquiv_apply {C : Type*} [Category C] [Preadditive C] {A B A' B' : C}
    (e : A ≅ A') (e' : B ≅ B') (h : A ⟶ B) :
    homCongrAddEquiv e e' h = e.inv ≫ h ≫ e'.hom := Category.assoc _ _ _

/-- Composition with an isomorphism of the sources, as an isomorphism of groups. -/
def precompAddEquiv {C : Type*} [Category C] [Preadditive C] {A A' B : C} (e : A ≅ A') :
    (A ⟶ B) ≃+ (A' ⟶ B) where
  toFun h := e.inv ≫ h
  invFun h := e.hom ≫ h
  left_inv h := by simp
  right_inv h := by simp
  map_add' _ _ := by simp

/-- Composites around a commutative square, followed by two further morphisms, agree. -/
theorem comp_square_assoc {C : Type*} [Category C] {A₁ A₂ B₁ B₂ Y T : C}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ B₂) (c : A₁ ⟶ B₁) (d : B₁ ⟶ B₂) (w : B₂ ⟶ Y) (t : Y ⟶ T)
    (hsq : c ≫ d = a ≫ b) : a ≫ (b ≫ w) ≫ t = c ≫ d ≫ w ≫ t := by
  rw [Category.assoc, ← Category.assoc a b, ← hsq]
  simp only [Category.assoc]

/-- The functor `RΓ(Spec R, -)` on `D_QCoh(𝒪_{Spec R})` is additive. -/
theorem derivedGlobalSectionsQuasicoherent_additive (R : CommRingCat.{u}) :
    (derivedGlobalSectionsQuasicoherent R).Additive := inferInstance

/-! ### The base field in degree zero -/

/-- The field `k` as an object of `D(k)` in degree zero. -/
abbrev baseFieldComplex (k : Type u) [Field k] : DerivedCategory (ModuleCat.{u} k) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)

/-- The complex of sheaves on `Spec k` associated with `k` is the structure sheaf. -/
def derivedTildeBaseFieldIso (k : Type u) [Field k] :
    ((derivedTilde (CommRingCat.of k)).obj (baseFieldComplex k)).obj ≅
      (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
        (Spec (CommRingCat.of k))).obj :=
  letI : (tilde.functor (CommRingCat.of k)).Additive :=
    (fun R : CommRingCat.{u} ↦ (inferInstance : (tilde.functor R).Additive)) _
  letI : PreservesFiniteLimits (tilde.functor (CommRingCat.of k)) :=
    (fun R : CommRingCat.{u} ↦ (inferInstance : PreservesFiniteLimits (tilde.functor R))) _
  letI := DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor (CommRingCat.of k)
  ((tilde.functor (CommRingCat.of k)).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of k k)

/-- `RΓ(Spec k, 𝒪_{Spec k}) ≅ k` in `D(k)`. -/
def derivedGlobalSectionsStructureSheafIso (k : Type u) [Field k] :
    (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
          (Spec (CommRingCat.of k))) ≅
      baseFieldComplex k :=
  have := isIso_derivedTildeGlobalSectionsAdjunction_unit (CommRingCat.of k)
  ((derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))).mapIso
      (derivedTildeBaseFieldIso k)).symm ≪≫
    (asIso ((derivedTildeGlobalSectionsAdjunction (CommRingCat.of k)).val.unit.app
      (baseFieldComplex k))).symm

/-! ### The dualizing complex -/

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  [QuasiCompact f] [QuasiSeparated f]

/-- The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{Spec k})` has a right adjoint ([Stacks, Tag 0A9E]).
-/
instance isLeftAdjoint_quasiCoherentDerivedPushforward_overField :
    (quasiCoherentDerivedPushforward f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).IsLeftAdjoint :=
  isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward f

/-- The dualizing complex `ω_X^• = f^×(𝒪_{Spec k})`, where `f^×` is the right adjoint of `Rf_*`
([Stacks, Tag 0BS2]). -/
def dualizingComplexOverField : quasiCoherentDerivedCategory X :=
  relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- The cohomology `H^i(X, K)` of an object of `D(𝒪_X)`, a vector space over `k`. -/
abbrev derivedCohomologyOverField (K : DerivedCategory X.Modules) (i : ℤ) : ModuleCat.{u} k :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
    ((derivedGlobalSectionsOver f).obj K)

/-! ### The duality in degree zero -/

/-- A morphism of `D(𝒪_X)` between objects of `D_QCoh(𝒪_X)`, as a morphism of `D_QCoh(𝒪_X)`. -/
def qcohHom {K L : quasiCoherentDerivedCategory X} (g : K.obj ⟶ L.obj) : K ⟶ L :=
  (ObjectProperty.fullyFaithfulι _).preimage g

/-- The morphism of `D(𝒪_X)` underlying `qcohHom g` is `g`. -/
@[simp]
theorem ι_map_qcohHom {K L : quasiCoherentDerivedCategory X} (g : K.obj ⟶ L.obj) :
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB
      (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf))).map (qcohHom g) = g :=
  (ObjectProperty.fullyFaithfulι _).map_preimage g

/-- `qcohHom` respects composition. -/
theorem qcohHom_comp {K L M : quasiCoherentDerivedCategory X} (g : K.obj ⟶ L.obj)
    (h : L.obj ⟶ M.obj) : qcohHom (g ≫ h) = qcohHom g ≫ qcohHom h :=
  (ObjectProperty.fullyFaithfulι _).map_injective (by
    rw [ι_map_qcohHom, Functor.map_comp, ι_map_qcohHom, ι_map_qcohHom])

/-- The first step of the duality: morphisms `K ⟶ ω_X` in `D(𝒪_X)` are morphisms in `D_QCoh(𝒪_X)`.
-/
def dualityStepSubcategory (K : quasiCoherentDerivedCategory X) :
    (K.obj ⟶ (dualizingComplexOverField f).obj) ≃+ (K ⟶ dualizingComplexOverField f) :=
  (fullyFaithfulHomAddEquiv (ObjectProperty.fullyFaithfulι _) K
    (dualizingComplexOverField f)).symm

/-- The second step of the duality: the adjunction `Rf_* ⊣ f^×`. -/
def dualityStepAdjunction (K : quasiCoherentDerivedCategory X) :
    (K ⟶ dualizingComplexOverField f) ≃+
      ((quasiCoherentDerivedPushforward f
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K ⟶
        DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) :=
  ((twistedInverseImageAdjunction f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).homAddEquiv
    K _).symm

/-- The third step of the duality: `RΓ(Spec k, -)` is fully faithful on `D_QCoh(𝒪_{Spec k})`
([Stacks, Tag 06Z0]). -/
def dualityStepSections (K : quasiCoherentDerivedCategory X) :
    ((quasiCoherentDerivedPushforward f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K ⟶
        DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) ≃+
      ((derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
          ((quasiCoherentDerivedPushforward f
              (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ⟶
        (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
          (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
            (Spec (CommRingCat.of k)))) :=
  letI := derivedGlobalSectionsQuasicoherent_additive (CommRingCat.of k)
  letI := derivedGlobalSectionsQuasicoherent_isEquivalence (CommRingCat.of k)
  fullyFaithfulHomAddEquiv (Functor.FullyFaithful.ofFullyFaithful
    (derivedGlobalSectionsQuasicoherent (CommRingCat.of k))) _ _

/-- The fourth step of the duality: `RΓ(Spec k, Rf_* K) ≅ RΓ(X, K)` ([Stacks, Tag 0D5W]) and
`RΓ(Spec k, 𝒪_{Spec k}) ≅ k`. -/
def dualityStepCompare (K : quasiCoherentDerivedCategory X) :
    ((derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
          ((quasiCoherentDerivedPushforward f
              (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ⟶
        (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
          (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
            (Spec (CommRingCat.of k)))) ≃+
      DerivedCategory.Ext ((derivedGlobalSectionsOver f).obj K.obj) (baseFieldComplex k) 0 :=
  homCongrAddEquiv
    ((derivedGlobalSectionsOverIsoDerivedPushforwardOfField k f).app K.obj).symm
    (derivedGlobalSectionsStructureSheafIso k ≪≫
      ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).app
        (baseFieldComplex k)).symm)

/-- `RΓ(Spec k, 𝒪_{Spec k}) ≅ k⟦0⟧`, the form in which `Ext^0` has its target. -/
def dualityBaseIso :
    (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
          (Spec (CommRingCat.of k))) ≅
      (shiftFunctor (DerivedCategory (ModuleCat.{u} k)) (0 : ℤ)).obj (baseFieldComplex k) :=
  derivedGlobalSectionsStructureSheafIso k ≪≫
    ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).app (baseFieldComplex k)).symm

/-- The fourth step sends `w` to its composite with `RΓ(X, K) ≅ RΓ(Spec k, Rf_* K)` and
`dualityBaseIso`. -/
theorem dualityStepCompare_apply (K : quasiCoherentDerivedCategory X)
    (w : (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) ⟶
      (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
          (Spec (CommRingCat.of k)))) :
    dualityStepCompare f K w =
      (derivedGlobalSectionsOverIsoDerivedPushforwardOfField k f).hom.app K.obj ≫ w ≫
        (dualityBaseIso (k := k)).hom :=
  homCongrAddEquiv_apply _ _ w

/-- `RΓ(Spec k, Rf_* h)` is the same for a morphism `h` of `D(𝒪_X)` and for `qcohHom h`. -/
theorem derivedGlobalSectionsQuasicoherent_map_pushforward_qcohHom
    {K L : quasiCoherentDerivedCategory X} (h : K.obj ⟶ L.obj) :
    (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).map
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          (qcohHom h)) =
      (DCAG.Duality.derivedPushforward f ⋙
        derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))).map h :=
  congrArg (fun m ↦ (derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))).map
    ((DCAG.Duality.derivedPushforward f).map m)) (ι_map_qcohHom h)

/-- `Hom(K, ω_X) ≅ Hom_{D(k)}(RΓ(X, K), k)` for `K` in `D_QCoh(𝒪_X)`. -/
def dualityDerivedHomAddEquiv (K : quasiCoherentDerivedCategory X) :
    (K.obj ⟶ (dualizingComplexOverField f).obj) ≃+
      DerivedCategory.Ext ((derivedGlobalSectionsOver f).obj K.obj) (baseFieldComplex k) 0 :=
  (dualityStepSubcategory f K).trans <| (dualityStepAdjunction f K).trans <|
    (dualityStepSections f K).trans (dualityStepCompare f K)

/-- `dualityDerivedHomAddEquiv` is the composite of the four steps. -/
theorem dualityDerivedHomAddEquiv_apply (K : quasiCoherentDerivedCategory X)
    (u : K.obj ⟶ (dualizingComplexOverField f).obj) :
    dualityDerivedHomAddEquiv f K u =
      dualityStepCompare f K (dualityStepSections f K
        (dualityStepAdjunction f K (dualityStepSubcategory f K u))) := rfl

/-- **Duality in degree zero.** `Hom(K, ω_X) ≅ Hom_k(H⁰(X, K), k)` for `K` in `D_QCoh(𝒪_X)`.  See
[Stacks, Tag 0BS2 (4)]. -/
def dualityAddEquivZero (K : quasiCoherentDerivedCategory X) :
    (K.obj ⟶ (dualizingComplexOverField f).obj) ≃+
      (derivedCohomologyOverField f K.obj 0 ⟶ ModuleCat.of k k) :=
  -- the base field is an injective object of `ModuleCat k`: a field is a semisimple ring
  letI : Injective (ModuleCat.of k k) :=
    letI : Module.Injective k k := Module.injective_of_isSemisimpleRing k _
    Module.injective_object_of_injective_module k _
  (dualityDerivedHomAddEquiv f K).trans <|
    DerivedCategory.homologyToSingleShiftAddEquiv
      ((derivedGlobalSectionsOver f).obj K.obj) (ModuleCat.of k k) 0

/-! ### Naturality in degree zero -/

/-- The first step of the duality is natural in `K`. -/
theorem dualityStepSubcategory_naturality (K L : quasiCoherentDerivedCategory X)
    (g : K.obj ⟶ L.obj) (α : L.obj ⟶ (dualizingComplexOverField f).obj) :
    dualityStepSubcategory f K (g ≫ α) = qcohHom g ≫ dualityStepSubcategory f L α :=
  qcohHom_comp g α

/-- The second step of the duality is natural in `K`. -/
theorem dualityStepAdjunction_naturality (K L : quasiCoherentDerivedCategory X) (q : K ⟶ L)
    (v : L ⟶ dualizingComplexOverField f) :
    dualityStepAdjunction f K (q ≫ v) =
      (quasiCoherentDerivedPushforward f
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map q ≫
        dualityStepAdjunction f L v :=
  (twistedInverseImageAdjunction f
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).homEquiv_naturality_left_symm q v

/-- The third step of the duality is natural in `K`. -/
theorem dualityStepSections_naturality (K L : quasiCoherentDerivedCategory X) (q : K ⟶ L)
    (w : (quasiCoherentDerivedPushforward f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj L ⟶
      DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) :
    dualityStepSections f K
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map q ≫ w) =
      (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).map
          ((quasiCoherentDerivedPushforward f
              (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map q) ≫
        dualityStepSections f L w :=
  (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).map_comp _ _

/-- The isomorphism `RΓ(X, K) ≅ RΓ(Spec k, Rf_* K)` is natural in `K`. -/
theorem dualityLeray_square {K L : quasiCoherentDerivedCategory X} (h : K.obj ⟶ L.obj) :
    (derivedGlobalSectionsOver f).map h ≫
        (derivedGlobalSectionsOverIsoDerivedPushforwardOfField k f).hom.app L.obj =
      (derivedGlobalSectionsOverIsoDerivedPushforwardOfField k f).hom.app K.obj ≫
        (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).map
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          (qcohHom h)) := by
  rw [derivedGlobalSectionsQuasicoherent_map_pushforward_qcohHom]
  exact (derivedGlobalSectionsOverIsoDerivedPushforwardOfField k f).hom.naturality h

/-- The fourth step of the duality is natural in `K`. -/
theorem dualityStepCompare_naturality (K L : quasiCoherentDerivedCategory X)
    (h : K.obj ⟶ L.obj)
    (w : (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj L) ⟶
      (derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
          (Spec (CommRingCat.of k)))) :
    dualityStepCompare f K
        ((derivedGlobalSectionsQuasicoherent (CommRingCat.of k)).map
        ((quasiCoherentDerivedPushforward f
            (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          (qcohHom h)) ≫ w) =
      (derivedGlobalSectionsOver f).map h ≫ dualityStepCompare f L w :=
  (dualityStepCompare_apply f K _).trans <|
    (comp_square_assoc _ _ _ _ _ _ (dualityLeray_square f h)).trans
      (congrArg (fun z ↦ (derivedGlobalSectionsOver f).map h ≫ z)
        (dualityStepCompare_apply f L w).symm)

/-- The isomorphism `Hom(K, ω_X) ≅ Hom_{D(k)}(RΓ(X, K), k)` is natural in `K`. -/
theorem dualityDerivedHomAddEquiv_naturality (K L : quasiCoherentDerivedCategory X)
    (g : K.obj ⟶ L.obj) (α : L.obj ⟶ (dualizingComplexOverField f).obj) :
    dualityDerivedHomAddEquiv f K (g ≫ α) =
      (derivedGlobalSectionsOver f).map g ≫ dualityDerivedHomAddEquiv f L α := by
  refine (dualityDerivedHomAddEquiv_apply f K (g ≫ α)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ (derivedGlobalSectionsOver f).map g ≫ z)
    (dualityDerivedHomAddEquiv_apply f L α).symm)
  exact (congrArg (fun q ↦ dualityStepCompare f K
        (dualityStepSections f K (dualityStepAdjunction f K q)))
      (dualityStepSubcategory_naturality f K L g α)).trans <|
    (congrArg (fun q ↦ dualityStepCompare f K (dualityStepSections f K q))
      (dualityStepAdjunction_naturality f K L (qcohHom g)
        (dualityStepSubcategory f L α))).trans <|
    (congrArg (fun q ↦ dualityStepCompare f K q)
      (dualityStepSections_naturality f K L (qcohHom g)
        (dualityStepAdjunction f L (dualityStepSubcategory f L α)))).trans
    (dualityStepCompare_naturality f K L g
      (dualityStepSections f L (dualityStepAdjunction f L (dualityStepSubcategory f L α))))

/-- The duality in degree zero is natural in `K`. -/
theorem dualityAddEquivZero_naturality (K L : quasiCoherentDerivedCategory X)
    (g : K.obj ⟶ L.obj) (α : L.obj ⟶ (dualizingComplexOverField f).obj) :
    dualityAddEquivZero f K (g ≫ α) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).map
          ((derivedGlobalSectionsOver f).map g) ≫ dualityAddEquivZero f L α := by
  -- the base field is an injective object of `ModuleCat k`: a field is a semisimple ring
  let : Injective (ModuleCat.of k k) :=
    let : Module.Injective k k := Module.injective_of_isSemisimpleRing k _
    Module.injective_object_of_injective_module k _
  change DerivedCategory.homologyToSingleShiftAddEquiv
      ((derivedGlobalSectionsOver f).obj K.obj) (ModuleCat.of k k) 0
      (dualityDerivedHomAddEquiv f K (g ≫ α)) = _
  exact (congrArg (fun q ↦ DerivedCategory.homologyToSingleShiftAddEquiv
        ((derivedGlobalSectionsOver f).obj K.obj) (ModuleCat.of k k) 0 q)
      (dualityDerivedHomAddEquiv_naturality f K L g α)).trans
    (DerivedCategory.homologyToSingleShiftAddEquiv_comp
      ((derivedGlobalSectionsOver f).obj L.obj) (ModuleCat.of k k) 0
      ((derivedGlobalSectionsOver f).map g)
      (dualityDerivedHomAddEquiv f L α))

/-! ### The duality in every degree -/

/-- The shift of an object of `D_QCoh(𝒪_X)`. -/
def shiftQuasiCoherent (K : quasiCoherentDerivedCategory X) (j : ℤ) :
    quasiCoherentDerivedCategory X :=
  ⟨K.obj⟦j⟧, (DerivedCategoryB.derivedCategoryB
    (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf)).le_shift j K.obj K.property⟩

/-- `H⁰(M⟦j⟧) ≅ H^j(M)` for `M` in `D(k)`, naturally in `M`. -/
def homologyShiftNatIso (j : ℤ) :
    shiftFunctor (DerivedCategory (ModuleCat.{u} k)) j ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0 ≅
      DerivedCategory.homologyFunctor (ModuleCat.{u} k) j :=
  Functor.isoWhiskerLeft _
      (eqToIso (DerivedCategory.shift_homologyFunctor (ModuleCat.{u} k) 0)) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).shiftIso j 0 j (by lia) ≪≫
    (eqToIso (DerivedCategory.shift_homologyFunctor (ModuleCat.{u} k) j)).symm

/-- `H⁰(X, K⟦j⟧) ≅ H^j(X, K)`, naturally in `K`. -/
def derivedCohomologyShiftNatIso (j : ℤ) :
    shiftFunctor (DerivedCategory X.Modules) j ⋙
        (derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0) ≅
      derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) j :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((derivedGlobalSectionsOver f).commShiftIso j) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homologyShiftNatIso (k := k) j)

/-- The isomorphism `H⁰(X, K⟦j⟧) ≅ H^j(X, K)`. -/
def derivedCohomologyShiftIso (K : DerivedCategory X.Modules) (j : ℤ) :
    derivedCohomologyOverField f (K⟦j⟧) 0 ≅ derivedCohomologyOverField f K j :=
  (derivedCohomologyShiftNatIso f j).app K

end DCAG.Duality
