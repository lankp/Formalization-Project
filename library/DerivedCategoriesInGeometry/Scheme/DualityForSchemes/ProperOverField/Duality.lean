/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.LerayOverField
public import Preliminaries.Categories.Shift.ShiftSequenceShiftedHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.ConstructionsOfSchemes.DerivedGlobalSectionsLinear
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective

/-!
# Duality for proper schemes over a field

Let `f : X ⟶ Spec k` be proper, `k` a field, and let `ω_X^• = a(𝒪_{Spec k})` be the value of the
right adjoint `a` of `Rf_*` on `D_QCoh`. Write `H^n(X, -) = H^n(RΓ(X, -))` for the `k`-linear
hypercohomology and `t : H⁰(X, ω_X^•) ⟶ k` for the trace, the map that the counit `Rf_* ω_X^• ⟶
𝒪_{Spec k}` induces. For `K` in `D_QCoh(𝒪_X)` the map `α ↦ t ∘ H^{-i}(X, α)` is an isomorphism
`Ext^i_X(K, ω_X^•) ≅ Hom_k(H^{-i}(X, K), k)`.

## Main definitions

* `DCAG.Duality.traceOverField`: the trace.
* `DCAG.Duality.dualityPairing`: the map `α ↦ t ∘ H^{-i}(X, α)`.
* `DCAG.Duality.dualityEquiv`: the `k`-linear isomorphism.

## Main results

* `DCAG.Duality.bijective_dualityPairing`: the pairing is bijective in every degree.

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- For a quasi-compact quasi-separated morphism to a quasi-compact quasi-separated scheme, the
restriction of `Rf_*` to `D_QCoh` has a right adjoint ([Stacks, Tag 0A9E]). -/
instance isLeftAdjoint_quasiCoherentDerivedPushforward_of_quasiCompact {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent) :
    (quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint :=
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  inferInstance

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The relative dualizing complex `ω_X^• = a(𝒪_{Spec k})` of `f : X ⟶ Spec k`. -/
local notation "ωX" =>
  relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- Degree-zero cohomology on `D(k)`. -/
local notation "H⁰" => DerivedCategory.homologyFunctor (ModuleCat k) 0

/-- Degree-zero cohomology of `Γ(Spec k, 𝒪)` placed in degree zero is `k`. -/
def specFieldUnitHomologyIso :
    (H⁰).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj
      ((globalSectionsOver (𝟙 (Spec (.of k)))).obj
        (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf))) ≅ ModuleCat.of k k :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app _ ≪≫
    (globalSectionsOverSpecFieldUnitEquiv k).toModuleIso

/-- The trace `t : H⁰(X, ω_X^•) ⟶ k`: degree-zero cohomology of the counit `Rf_* ω_X^• ⟶ 𝒪_{Spec
k}`, by `RΓ(X, -) ≅ RΓ(Spec k, Rf_* -)` and `Γ(Spec k, 𝒪) = k`. -/
def traceOverField :
    (H⁰).obj ((derivedGlobalSectionsOver f).obj (ωX).obj) ⟶ ModuleCat.of k k :=
  (H⁰).map ((derivedGlobalSectionsOverLerayIso f).hom.app (ωX).obj ≫
      (derivedGlobalSectionsOver (𝟙 (Spec (.of k)))).map
        (relativeDualizingComplexTrace f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).hom ≫
      (derivedGlobalSectionsOverSpecFieldSingleIso k _).hom) ≫
    (specFieldUnitHomologyIso (k := k)).hom

/-- Maps `L ⟶ ω_X^•` correspond to maps `Rf_* L ⟶ 𝒪_{Spec k}` by direct image followed by the trace.
See also [SGA, 5 III 6.1]. -/
private theorem bijective_derivedPushforward_map_comp_trace (L : quasiCoherentDerivedCategory X) :
    Function.Bijective (fun g : L.obj ⟶ (ωX).obj ↦ (derivedPushforward f).map g ≫
      (relativeDualizingComplexTrace f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).hom) := by
  let e := ((ObjectProperty.fullyFaithfulι _).homEquiv.symm.trans
    ((relativeDualizingComplexHomEquiv f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) L).trans
        (ObjectProperty.fullyFaithfulι _).homEquiv))
  convert e.bijective using 1
  funext g
  exact (congrArg (fun z ↦ z.hom) (relativeDualizingComplexHomEquiv_apply f
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) L _)).symm

/-- Postcomposition with an isomorphism is bijective. -/
private theorem bijective_comp_iso {C : Type*} [Category C] {A B B' : C} (e : B ⟶ B') [IsIso e] :
    Function.Bijective (fun g : A ⟶ B ↦ g ≫ e) :=
  ⟨fun _ _ h ↦ (cancel_mono e).1 h, fun g ↦ ⟨g ≫ inv e, by simp⟩⟩

/-- Precomposition with an isomorphism is bijective. -/
private theorem bijective_iso_comp {C : Type*} [Category C] {A A' B : C} (e : A ⟶ A') [IsIso e] :
    Function.Bijective (fun g : A' ⟶ B ↦ e ≫ g) :=
  ⟨fun _ _ h ↦ (cancel_epi e).1 h, fun g ↦ ⟨inv e ≫ g, by simp⟩⟩

/-- Rearranging a composite along a commutative square `a ≫ λ' = λ ≫ G(r)`. -/
private theorem comp_map_comp_eq {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C ⥤ D) (H : D ⥤ E) {A A' : D} {P P' O : C} {T : D} {Z : E}
    (a : A ⟶ A') (lam : A ⟶ G.obj P) (lam' : A' ⟶ G.obj P') (r : P ⟶ P') (e : P' ⟶ O)
    (s : G.obj O ⟶ T) (c : H.obj T ⟶ Z) (h : a ≫ lam' = lam ≫ G.map r) :
    H.map a ≫ (H.map (lam' ≫ G.map e ≫ s) ≫ c) =
      H.map lam ≫ (H.map (G.map (r ≫ e) ≫ s) ≫ c) := by
  rw [← Category.assoc, ← H.map_comp, ← Category.assoc a, h]
  simp

/-- Derived global sections on `Spec k` are fully faithful on `D_QCoh` ([Stacks, Tag 06Z0]). -/
private theorem bijective_derivedGlobalSections_map
    (M N : quasiCoherentDerivedCategory (Spec (CommRingCat.of k))) :
    Function.Bijective (fun β : M.obj ⟶ N.obj ↦
      (derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))).map β) := by
  have := derivedGlobalSectionsQuasicoherent_isEquivalence (CommRingCat.of k)
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (derivedGlobalSectionsQuasicoherent (CommRingCat.of k))).map_bijective M N).comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.symm.bijective

/-- A map from an object of `D(k)` to `Γ(Spec k, 𝒪)` in degree zero is a linear form on its
cohomology in degree zero. -/
private theorem bijective_homologyFunctor_map_comp_specFieldUnit
    (A : DerivedCategory (ModuleCat k)) :
    Function.Bijective (fun m : A ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj
        ((globalSectionsOver (𝟙 (Spec (.of k)))).obj
          (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)) ↦
      (H⁰).map m ≫ (specFieldUnitHomologyIso (k := k)).hom) :=
  have : Injective ((globalSectionsOver (𝟙 (Spec (.of k)))).obj
      (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)) :=
    Module.injective_object_of_injective_module k ((globalSectionsOver (𝟙 (Spec (.of k)))).obj
      (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf))
      (inj := Module.injective_of_isSemisimpleRing k _)
  (bijective_comp_iso _).comp
    (DerivedCategory.bijective_homologyFunctor_map_singleFunctor_of_injective _ _ 0)

/-- For `L` in `D_QCoh(𝒪_X)`, maps `L ⟶ ω_X^•` correspond to linear forms on `H⁰(X, L)` by
hypercohomology followed by the trace. -/
theorem bijective_homologyFunctor_map_comp_traceOverField (L : quasiCoherentDerivedCategory X) :
    Function.Bijective (fun g : L.obj ⟶ (ωX).obj ↦
      (H⁰).map ((derivedGlobalSectionsOver f).map g) ≫ traceOverField f) := by
  let ε := (relativeDualizingComplexTrace f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))))
  let G := derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))
  let sI := derivedGlobalSectionsOverSpecFieldSingleIso k
    (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)
  let c := (specFieldUnitHomologyIso (k := k)).hom
  have h₁ := bijective_derivedPushforward_map_comp_trace f L
  have h₂ := bijective_derivedGlobalSections_map
    ((quasiCoherentDerivedPushforward f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj L)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))
  have h₃ := bijective_comp_iso (A := G.obj ((derivedPushforward f).obj L.obj)) sI.hom
  have h₄ := bijective_homologyFunctor_map_comp_specFieldUnit
    (G.obj ((derivedPushforward f).obj L.obj))
  have h₅ := bijective_iso_comp (B := ModuleCat.of k k)
    ((H⁰).map ((derivedGlobalSectionsOverLerayIso f).hom.app L.obj))
  convert h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))) using 1
  funext g
  change (H⁰).map ((derivedGlobalSectionsOver f).map g) ≫ traceOverField f =
    (H⁰).map ((derivedGlobalSectionsOverLerayIso f).hom.app L.obj) ≫
      ((H⁰).map (G.map ((derivedPushforward f).map g ≫ ε.hom) ≫ sI.hom) ≫ c)
  rw [traceOverField]
  exact comp_map_comp_eq G (H⁰) ((derivedGlobalSectionsOver f).map g)
    ((derivedGlobalSectionsOverLerayIso f).hom.app L.obj)
    ((derivedGlobalSectionsOverLerayIso f).hom.app (ωX).obj) ((derivedPushforward f).map g)
    ε.hom sI.hom c ((derivedGlobalSectionsOverLerayIso f).hom.naturality g)

/-! ### The pairing in every degree -/

/-- `H⁰(X, -) = H⁰ ∘ RΓ(X, -)` on `D(𝒪_X)`, with values in `k`-vector spaces; its shift sequence
is `H^n(X, -) = H^n ∘ RΓ(X, -)`. -/
local notation "HX" => derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat k) 0

/-- For `α ∈ Ext^i_X(K, ω_X^•)`, the linear form `H^{-i}(X, K) ⟶ H⁰(X, ω_X^•) ⟶ k` given by `α` and
the trace. -/
def dualityPairing (K : DerivedCategory X.Modules) (i : ℤ)
    (α : DerivedCategory.Ext K (ωX).obj i) :
    (DerivedCategory.homologyFunctor (ModuleCat k) (-i)).obj
      ((derivedGlobalSectionsOver f).obj K) ⟶ ModuleCat.of k k :=
  (HX).shiftMap α (-i) 0 (by lia) ≫ traceOverField f

/-- For `β ∈ Ext^j_X(L, K)` and `α ∈ Ext^i_X(K, ω_X^•)`, the linear form of the Yoneda product of
`β` and `α` is that of `α` composed with the map `H^{-(i+j)}(X, L) ⟶ H^{-i}(X, K)` that `β` induces.
-/
theorem dualityPairing_shiftedHomComp {L K : DerivedCategory X.Modules} {i j c : ℤ}
    (β : DerivedCategory.Ext L K j) (α : DerivedCategory.Ext K (ωX).obj i) (h : i + j = c) :
    dualityPairing f L c (β.comp α h) =
      (HX).shiftMap β (-c) (-i) (by lia) ≫ dualityPairing f K i α := by
  exact (congrArg (· ≫ traceOverField f)
    (Functor.shiftMap_shiftedHomComp (HX) β α h (-c) (-i) 0 (by lia) (by lia))).trans
      (Category.assoc _ _ _)

/-- For a morphism `g : K ⟶ ω_X^•`, the linear form is `H⁰(X, g)` followed by the trace. -/
theorem dualityPairing_mk₀ {K : DerivedCategory X.Modules} (g : K ⟶ (ωX).obj) :
    dualityPairing f K 0 (ShiftedHom.mk₀ (0 : ℤ) rfl g) =
      (DerivedCategory.homologyFunctor (ModuleCat k) 0).map
        ((derivedGlobalSectionsOver f).map g) ≫ traceOverField f := by
  rw [dualityPairing]
  have := Functor.shiftMap_mk₀ (HX) g (0 : ℤ)
  exact congrArg (· ≫ traceOverField f) this

/-- The pairing is bijective in degree zero. -/
theorem bijective_dualityPairing_zero (L : quasiCoherentDerivedCategory X) :
    Function.Bijective (dualityPairing f L.obj 0) := by
  have h := (bijective_homologyFunctor_map_comp_traceOverField f L).comp
    (ShiftedHom.homEquiv (X := L.obj) (Y := (ωX).obj) (0 : ℤ) rfl).symm.bijective
  have key : ∀ α, dualityPairing f L.obj 0 α =
      ((fun g : L.obj ⟶ (ωX).obj ↦ (H⁰).map ((derivedGlobalSectionsOver f).map g) ≫
        traceOverField f) ∘ (ShiftedHom.homEquiv (0 : ℤ) rfl).symm) α := by
    intro α
    obtain ⟨g, rfl⟩ :=
      (ShiftedHom.homEquiv (X := L.obj) (Y := (ωX).obj) (0 : ℤ) rfl).surjective α
    exact (dualityPairing_mk₀ f g).trans (by simp only [Function.comp_apply,
      Equiv.symm_apply_apply])
  rw [show dualityPairing f L.obj 0 = _ from funext key]
  exact h

/-- For `K` in `D_QCoh(𝒪_X)` and every `i`, the pairing `Ext^i_X(K, ω_X^•) ⟶ Hom_k(H^{-i}(X, K), k)`
is bijective. -/
theorem bijective_dualityPairing (K : quasiCoherentDerivedCategory X) (i : ℤ) :
    Function.Bijective (dualityPairing f K.obj i) := by
  have hs := DerivedCategoryB.derivedCategoryB_isStableUnderShift (A := X.Modules) _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
  let K' : quasiCoherentDerivedCategory X :=
    ⟨K.obj⟦-i⟧, ObjectProperty.le_shift _ (-i) K.obj K.property⟩
  let β : DerivedCategory.Ext K'.obj K.obj (-i) := 𝟙 _
  have hcomp : Function.Bijective (fun α : DerivedCategory.Ext K.obj (ωX).obj i ↦
      β.comp α (add_neg_cancel i)) := by
    have e₁ := (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor (DerivedCategory X.Modules) (-i))).map_bijective K.obj ((ωX).obj⟦i⟧)
    have e₂ := bijective_comp_iso (A := K.obj⟦-i⟧)
      ((shiftFunctorAdd' (DerivedCategory X.Modules) i (-i) 0 (add_neg_cancel i)).inv.app
        (ωX).obj)
    have e₃ := bijective_iso_comp (B := (ωX).obj⟦(0 : ℤ)⟧) (𝟙 (K.obj⟦-i⟧))
    exact e₃.comp (e₂.comp e₁)
  have hshift : IsIso ((HX).shiftMap β (-0) (-i) (by lia)) := by
    dsimp only [Functor.shiftMap, β]
    infer_instance
  have key : (fun α ↦ dualityPairing f K'.obj 0 (β.comp α (add_neg_cancel i))) =
      (fun φ ↦ (HX).shiftMap β (-0) (-i) (by lia) ≫ φ) ∘ dualityPairing f K.obj i := by
    funext α
    exact dualityPairing_shiftedHomComp f β α (add_neg_cancel i)
  have h := (bijective_dualityPairing_zero f K').comp hcomp
  rw [show (dualityPairing f K'.obj 0 ∘ fun α ↦ β.comp α (add_neg_cancel i)) =
    (fun α ↦ dualityPairing f K'.obj 0 (β.comp α (add_neg_cancel i))) from rfl, key] at h
  have hc : Function.Bijective
      (fun φ : (DerivedCategory.homologyFunctor (ModuleCat k) (-i)).obj
          ((derivedGlobalSectionsOver f).obj K.obj) ⟶ ModuleCat.of k k ↦
        (HX).shiftMap β (-0) (-i) (by lia) ≫ φ) :=
    @bijective_iso_comp _ _ _ _ _ _ hshift
  exact (Function.Bijective.of_comp_iff' hc _).1 h

omit [IsProper f] in
/-- `H^n(X, -)` is `k`-linear. -/
theorem linear_shift_derivedGlobalSectionsOver_comp_homologyFunctor (n : ℤ) :
    letI := Scheme.linearOver f
    Functor.Linear k ((HX).shift n) := by
  let := Scheme.linearOver f
  have h₁ : Functor.Linear k (derivedGlobalSectionsOver f) := derivedGlobalSectionsOver_linearOver f
  have h₂ : Functor.Linear k (DerivedCategory.homologyFunctor (ModuleCat.{u} k) n) :=
    DerivedCategory.homologyFunctor_linear k n
  exact inferInstanceAs (Functor.Linear k
    (derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat k) n))

omit [IsProper f] in
/-- The pairing with a linear form `t` on `H⁰(X, Z)` is additive in the shifted morphism. -/
theorem shiftMap_comp_hom_add {K Z : DerivedCategory X.Modules} {i : ℤ}
    (t : ((HX).shift (0 : ℤ)).obj Z ⟶ ModuleCat.of k k)
    (α₁ α₂ : DerivedCategory.Ext K Z i) :
    ((HX).shiftMap (α₁ + α₂) (-i) 0 (by lia) ≫ t).hom =
      ((HX).shiftMap α₁ (-i) 0 (by lia) ≫ t).hom +
        ((HX).shiftMap α₂ (-i) 0 (by lia) ≫ t).hom := by
  simp only [Functor.shiftMap, Functor.map_add]
  rw [Preadditive.add_comp, Preadditive.add_comp, ModuleCat.hom_add]

omit [IsProper f] in
/-- The pairing with a linear form `t` on `H⁰(X, Z)` is `k`-linear in the shifted morphism. -/
theorem shiftMap_comp_hom_smul {K Z : DerivedCategory X.Modules} {i : ℤ}
    (t : ((HX).shift (0 : ℤ)).obj Z ⟶ ModuleCat.of k k) (c : k)
    (α : letI := Scheme.linearOver f; DerivedCategory.Ext K Z i) :
    letI := Scheme.linearOver f
    ((HX).shiftMap (c • α) (-i) 0 (by lia) ≫ t).hom =
      c • ((HX).shiftMap α (-i) 0 (by lia) ≫ t).hom := by
  let := Scheme.linearOver f
  have := linear_shift_derivedGlobalSectionsOver_comp_homologyFunctor f (-i)
  simp only [Functor.shiftMap, Functor.map_smul]
  rw [Linear.smul_comp, Linear.smul_comp, ModuleCat.hom_smul]

/-- The pairing `Ext^i_X(K, ω_X^•) ⟶ Hom_k(H^{-i}(X, K), k)`, `α ↦ t ∘ H^{-i}(X, α)`, as a
`k`-linear map. -/
def dualityLinearMap (K : DerivedCategory X.Modules) (i : ℤ) :
    letI := Scheme.linearOver f
    DerivedCategory.Ext K (ωX).obj i →ₗ[k]
      ((DerivedCategory.homologyFunctor (ModuleCat k) (-i)).obj
        ((derivedGlobalSectionsOver f).obj K) →ₗ[k] k) :=
  let := Scheme.linearOver f
  { toFun α := (dualityPairing f K i α).hom
    map_add' α₁ α₂ := shiftMap_comp_hom_add f (traceOverField f) α₁ α₂
    map_smul' c α := shiftMap_comp_hom_smul f (traceOverField f) c α }

/-- **[Stacks, Tag 0FVV], part (5).** Let `X` be a proper scheme over a field `k` and `ω_X^• =
a(𝒪_{Spec k})`. For `K` in `D_QCoh(𝒪_X)` and every `i` there is a `k`-linear isomorphism `Ext^i_X(K,
ω_X^•) ≅ Hom_k(H^{-i}(X, K), k)`, sending `α` to `t ∘ H^{-i}(X, α)` with `t` the trace. -/
@[stacks 0FVV "part (5): the isomorphisms Ext^i_X(K, ω_X) = Hom_k(H^{-i}(X, K), k)"]
def dualityEquiv (K : quasiCoherentDerivedCategory X) (i : ℤ) :
    letI := Scheme.linearOver f
    DerivedCategory.Ext K.obj (ωX).obj i ≃ₗ[k]
      ((DerivedCategory.homologyFunctor (ModuleCat k) (-i)).obj
        ((derivedGlobalSectionsOver f).obj K.obj) →ₗ[k] k) :=
  let := Scheme.linearOver f
  LinearEquiv.ofBijective (dualityLinearMap f K.obj i)
    ((ModuleCat.homLinearEquiv (S := k)).bijective.comp (bijective_dualityPairing f K i))

end DCAG.Duality
