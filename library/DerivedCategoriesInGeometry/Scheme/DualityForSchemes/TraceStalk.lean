/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Trace
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Trace
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerSupport
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Modules.GenericValue
public import SchemeTheory.Schemes.Points.StalkSpecialization

import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation

/-!
# The stalk of a trace at the generic point

Let `g : X ⟶ Z` be a finite morphism from a normal integral scheme with generic point `η` to a
locally Noetherian scheme, such that `g` induces an isomorphism from the local ring of `Z` at `g η`
to the function field `k(X)`.  Let `M` be a quasi-coherent subsheaf of the constant sheaf `V` of a
`k(X)`-vector space with stalk `V` at `η`, and `τ : g_* M ⟶ N` a trace.

## Main definitions

* `AlgebraicGeometry.Scheme.IsGenericStalk`: the stalk of `τ` at `g η`, as a map from `V`.
* `AlgebraicGeometry.Scheme.pushforwardStalkImage`: the stalk of `g_* M` at a point, as a subset
  of `V`.

## Main results

* `AlgebraicGeometry.Scheme.exists_bijective_isGenericStalk`: the stalk of `τ` at `g η` is a
  `k(X)`-linear isomorphism `δ` from `V` to the stalk of `N`.
* `AlgebraicGeometry.Scheme.mem_range_evalOne_iff_mem_pushforwardStalkImage`: at a specialization
  `z` of `g η`, the isomorphism `δ` identifies the stalk of `g_* M` with the image of the evaluation
  at `1` on the homomorphisms from the integral closure of `𝒪_{Z,z}` in `k(X)` to `N_z`.
* `AlgebraicGeometry.Scheme.exists_mem_pushforwardStalkImage_of_mem_genericStalkImage` and
  `AlgebraicGeometry.Scheme.mem_pushforwardStalkImage_of_forall_mem_genericStalkImage`: the stalk of
  `g_* M` at `z` generates the stalks of `M` at the points over `z` and is their intersection.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DCAG.ModuleStalkSpecialization

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}} [IsIntegral X] (g : X ⟶ Z) [IsFinite g] [IsLocallyNoetherian Z]
  [IsIso (g.stalkMap (genericPoint X))]
  {V : Type u} [AddCommGroup V] [Module X.functionField V]
  {M : X.Modules} (φ : M ⟶ genericSheaf X V) {N : Z.Modules} (τ : (Modules.pushforward g).obj M ⟶ N)

/-- A map `δ` from `V` to the stalk of `N` at the image of the generic point is the stalk of
`τ : g_* M ⟶ N` if it sends the element given by a section `t` to the germ of `τ t`. -/
def IsGenericStalk (δ : V → N.presheaf.stalk (g (genericPoint X))) : Prop :=
  ∀ (U : Z.Opens) (_ : IsAffineOpen U) (hξ : g (genericPoint X) ∈ U) (t : Γ(M, g ⁻¹ᵁ U)),
    haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
    δ (genericValue φ (g ⁻¹ᵁ U) t) = N.presheaf.germ U _ hξ (τ.app U t)

/-- The stalk of `g_* M` at `z` as a subset of `V`: the elements given by the sections of `M` over
the preimages of the affine open neighbourhoods of `z`. -/
def pushforwardStalkImage (z : Z) : Set V :=
  {v | ∃ (U : Z.Opens) (_ : IsAffineOpen U) (_ : z ∈ U) (hξ : g (genericPoint X) ∈ U)
    (t : Γ(M, g ⁻¹ᵁ U)),
    haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
    genericValue φ (g ⁻¹ᵁ U) t = v}

variable (N) in
/-- The `k(X)`-module structure on the stalk of `N` at the image of the generic point. -/
@[instance_reducible]
def stalkFunctionFieldModule : Module X.functionField (N.presheaf.stalk (g (genericPoint X))) :=
  letI := stalkModule N (g (genericPoint X))
  Module.compHom _ (inv (g.stalkMap (genericPoint X))).hom

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The inverse of the isomorphism from the local ring at the image of the generic point to the
function field sends the germ of the image of a function to its germ. -/
theorem inv_stalkMap_germToFunctionField {U : Z.Opens} (hU : g (genericPoint X) ∈ U)
    [Nonempty (g ⁻¹ᵁ U)] (r : Γ(Z, U)) :
    inv (g.stalkMap (genericPoint X)) (X.germToFunctionField (g ⁻¹ᵁ U) (g.app U r)) =
      Z.presheaf.germ U _ hU r := by
  have h := g.germ_stalkMap_apply U (genericPoint X) hU r
  refine (congrArg (inv (g.stalkMap (genericPoint X))) h.symm).trans ?_
  rw [← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]

/-- The homomorphism from the local ring of `Z` at a specialization `z` of the image of the generic
point of `X` to the function field of `X`. -/
@[instance_reducible]
def stalkFunctionFieldAlgebra {z : Z} (h : g (genericPoint X) ⤳ z) :
    Algebra (Z.presheaf.stalk z) X.functionField :=
  (Z.presheaf.stalkSpecializes h ≫ g.stalkMap (genericPoint X)).hom.toAlgebra

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The actions of the local ring at `z` and of the function field on the stalk of `N` at the image
of the generic point are compatible. -/
theorem isScalarTower_stalkFunctionField (N : Z.Modules) {z : Z} (h : g (genericPoint X) ⤳ z) :
    letI := stalkFunctionFieldModule g N
    letI := stalkFunctionFieldAlgebra g h
    letI := stalkSpecializesModule N h
    IsScalarTower (Z.presheaf.stalk z) X.functionField (N.presheaf.stalk (g (genericPoint X))) :=
  letI := stalkModule N (g (genericPoint X))
  letI := stalkFunctionFieldModule g N
  letI := stalkFunctionFieldAlgebra g h
  letI := stalkSpecializesModule N h
  .of_algebraMap_smul fun r w ↦ congrArg (· • w) (by
    exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (g.stalkMap (genericPoint X)))
      (Z.presheaf.stalkSpecializes h r))

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The function field of `X` is the localization of the functions on an affine open subset at the
prime of the image of the generic point. -/
private theorem isLocalization_functionField {U : Z.Opens} (hU : IsAffineOpen U)
    (hξ : g (genericPoint X) ∈ U) [Nonempty (g ⁻¹ᵁ U)] :
    letI : Algebra Γ(Z, U) X.functionField :=
      ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
    IsLocalization.AtPrime X.functionField (hU.primeIdealOf ⟨_, hξ⟩).asIdeal := by
  let : Algebra Γ(Z, U) X.functionField :=
    ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
  let : Algebra Γ(Z, U) (Z.presheaf.stalk (g (genericPoint X))) :=
    (Z.presheaf.germ U _ hξ).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨_, hξ⟩
  let e := (asIso (g.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv
  exact IsLocalization.isLocalization_of_algEquiv (hU.primeIdealOf ⟨_, hξ⟩).asIdeal.primeCompl
    (AlgEquiv.ofRingEquiv (f := e) fun r ↦ g.germ_stalkMap_apply U (genericPoint X) hξ r)

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The function field of `X` is the localization of the local ring of `Z` at a specialization of
the image of the generic point. -/
theorem isLocalization_atPrime_functionField {z : Z} (h : g (genericPoint X) ⤳ z) :
    letI := stalkFunctionFieldAlgebra g h
    letI : Algebra (Z.presheaf.stalk z) (Z.presheaf.stalk (g (genericPoint X))) :=
      (Z.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime X.functionField ((IsLocalRing.maximalIdeal
      (Z.presheaf.stalk (g (genericPoint X)))).under (Z.presheaf.stalk z)) := by
  let := stalkFunctionFieldAlgebra g h
  let : Algebra (Z.presheaf.stalk z) (Z.presheaf.stalk (g (genericPoint X))) :=
    (Z.presheaf.stalkSpecializes h).hom.toAlgebra
  have := DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  let e := (asIso (g.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv
  exact IsLocalization.isLocalization_of_algEquiv ((IsLocalRing.maximalIdeal
      (Z.presheaf.stalk (g (genericPoint X)))).under (Z.presheaf.stalk z)).primeCompl
    (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

omit [IsFinite g] [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] in
private theorem germToFunctionField_app_eq {U : Z.Opens} [Nonempty (g ⁻¹ᵁ U)] {z : Z} (hz : z ∈ U)
    (h : g (genericPoint X) ⤳ z) (r : Γ(Z, U)) :
    X.germToFunctionField (g ⁻¹ᵁ U) (g.app U r) =
      g.stalkMap (genericPoint X) (Z.presheaf.stalkSpecializes h (Z.presheaf.germ U z hz r)) := by
  rw [DCAG.ModuleStalkSpecialization.ringGerm_stalkSpecializes_apply hz h]
  exact (g.germ_stalkMap_apply U (genericPoint X) (h.mem_open U.isOpen hz) r).symm

omit [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] in
/-- The functions on the preimage of an affine open subset `U` are the integral closure of the
functions on `U` in the function field. -/
private theorem isIntegralClosure_functionField [IsNormal X] {U : Z.Opens} (hU : IsAffineOpen U)
    [Nonempty (g ⁻¹ᵁ U)] :
    letI : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField :=
      (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
    letI : Algebra Γ(Z, U) X.functionField :=
      ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
    IsIntegralClosure Γ(X, g ⁻¹ᵁ U) Γ(Z, U) X.functionField := by
  let : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(Z, U) X.functionField :=
    ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
  have : IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := g.finite_app U hU
  have := functionField_isFractionRing_of_isAffineOpen X _ (hU.preimage g)
  have : IsIntegrallyClosed Γ(X, g ⁻¹ᵁ U) :=
    (isNormal_iff_forall_affineOpen_normal X).1 inferInstance ⟨_, hU.preimage g⟩ inferInstance
  exact
    { algebraMap_injective := X.germToFunctionField_injective _
      isIntegral_iff := fun {x} ↦ ⟨fun h ↦ IsIntegrallyClosed.isIntegral_iff.1 h.tower_top, by
        rintro ⟨y, rfl⟩
        exact (Algebra.IsIntegral.isIntegral y).algebraMap⟩ }

/-- Every element of `V` has a nonzero multiple, by a function on the affine open subset `W`, which
is given by a section over `W`. -/
theorem exists_germToFunctionField_ne_zero [M.IsQuasicoherent] {W : X.Opens} (hW : IsAffineOpen W)
    (hη : genericPoint X ∈ W) (v : V)
    (hv : v ∈ genericStalkImage φ (genericPoint X)) :
    haveI : Nonempty W := ⟨⟨_, hη⟩⟩
    ∃ b : Γ(X, W), X.germToFunctionField W b ≠ 0 ∧
      ∃ t, X.germToFunctionField W b • v = genericValue φ W t := by
  have : Nonempty W := ⟨⟨_, hη⟩⟩
  obtain ⟨c, hc, t, ht⟩ := (mem_genericStalkImage_iff φ hW hη v).1 hv
  exact ⟨c, ((X.mem_basicOpen c _ hη).1 hc).ne_zero, t, ht⟩

private theorem notMem_primeIdealOf_iff {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U) {y : Y}
    (hy : y ∈ U) (r : Γ(Y, U)) : r ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ↔ y ∈ Y.basicOpen r := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hy).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨y, hy⟩
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ r).symm.trans
    (Y.mem_basicOpen r y hy).symm

section Affine

variable (U : Z.Opens) [Nonempty (g ⁻¹ᵁ U)]

/-- The function field of `X` as an algebra over the functions on `U`. -/
private noncomputable abbrev functionFieldAlgebra : Algebra Γ(Z, U) X.functionField :=
  ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra

variable (V) in
/-- `V` as a module over the functions on `U`. -/
private noncomputable abbrev functionFieldModule : Module Γ(Z, U) V :=
  .compHom V ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom)

variable (M) in
/-- The sections of `M` over the preimage of `U` as a module over the functions on `U`. -/
private noncomputable abbrev preimageSectionsModule : Module Γ(Z, U) Γ(M, g ⁻¹ᵁ U) :=
  .compHom _ (g.app U).hom

/-- The value of a section over the preimage of `U`, as a linear map. -/
private noncomputable def genericValueₗ :
    letI := functionFieldModule (V := V) g U
    letI := preimageSectionsModule g M U
    Γ(M, g ⁻¹ᵁ U) →ₗ[Γ(Z, U)] V :=
  letI := functionFieldModule (V := V) g U
  letI := preimageSectionsModule g M U
  { toFun := genericValue φ (g ⁻¹ᵁ U)
    map_add' := map_add _
    map_smul' := fun r t ↦ genericValue_smul φ _ (g.app U r) t }

/-- The trace on the sections over the preimage of `U`, as a linear map. -/
private noncomputable def traceₗ :
    letI := preimageSectionsModule g M U
    Γ(M, g ⁻¹ᵁ U) →ₗ[Γ(Z, U)] Γ(N, U) :=
  letI := preimageSectionsModule g M U
  { toFun := τ.app U
    map_add' := map_add _
    map_smul' := fun r t ↦ Modules.Hom.app_smul τ r t }

variable {U} (hU : IsAffineOpen U) (hξ : g (genericPoint X) ∈ U)

omit [IsLocallyNoetherian Z] in
/-- `V` is the localization of the sections over the preimage of `U` at the image of the generic
point. -/
private theorem isLocalizedModule_genericValueₗ [M.IsQuasicoherent]
    (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X)) :
    letI := functionFieldModule (V := V) g U
    letI := preimageSectionsModule g M U
    IsLocalizedModule (hU.primeIdealOf ⟨_, hξ⟩).asIdeal.primeCompl (genericValueₗ g φ U) := by
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  let := functionFieldAlgebra g U
  let := functionFieldModule (V := V) g U
  let := preimageSectionsModule g M U
  have : IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) Γ(M, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(Z, U) X.functionField V := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := g.finite_app U hU
  have := isLocalization_functionField g hU hξ
  exact integralClosure.isLocalizedModule_of_exists_smul_eq (B := Γ(X, g ⁻¹ᵁ U)) _ _
    (injective_genericValue (φ := φ) (U := g ⁻¹ᵁ U) (hφ _)) fun v ↦
      exists_germToFunctionField_ne_zero φ (hU.preimage g) hξ v (hφ' v)

omit [IsFinite g] [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] in
variable (M V U) in
/-- The scalar towers of the functions on `U`, the functions on its preimage and the function field
of `X`. -/
private theorem isScalarTower_preimage :
    letI : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    letI : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
    letI := functionFieldAlgebra g U
    letI := functionFieldModule (V := V) g U
    letI := preimageSectionsModule g M U
    IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) X.functionField ∧
      IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) Γ(M, g ⁻¹ᵁ U) ∧ IsScalarTower Γ(Z, U) X.functionField V :=
  letI : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  letI : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  letI := functionFieldAlgebra g U
  letI := functionFieldModule (V := V) g U
  letI := preimageSectionsModule g M U
  ⟨.of_algebraMap_eq fun _ ↦ rfl, .of_algebraMap_smul fun _ _ ↦ rfl,
    .of_algebraMap_smul fun _ _ ↦ rfl⟩

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The scalar tower of the functions on `U`, the function field of `X` and the stalk of `N` at the
image of the generic point. -/
private theorem isScalarTower_functionField_stalk :
    letI := functionFieldAlgebra g U
    letI := stalkFunctionFieldModule g N
    letI := sectionsStalkModule N hξ
    IsScalarTower Γ(Z, U) X.functionField (N.presheaf.stalk (g (genericPoint X))) := by
  let := functionFieldAlgebra g U
  let := stalkFunctionFieldModule g N
  let := sectionsStalkModule N hξ
  exact .of_algebraMap_smul fun r w ↦ congrArg (· • w) (inv_stalkMap_germToFunctionField g hξ r)

include hU in
omit [IsLocallyNoetherian Z] in
/-- There is a stalk of the trace on an affine open subset `U`. -/
private theorem exists_stalk_of_isAffineOpen [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X)) :
    letI := stalkFunctionFieldModule g N
    ∃ δ : V →ₗ[X.functionField] N.presheaf.stalk (g (genericPoint X)),
      ∀ t : Γ(M, g ⁻¹ᵁ U),
        δ (genericValue φ (g ⁻¹ᵁ U) t) = N.presheaf.germ U _ hξ (τ.app U t) := by
  let := stalkFunctionFieldModule g N
  let := sectionsStalkModule N hξ
  let := functionFieldAlgebra g U
  let := functionFieldModule (V := V) g U
  let := preimageSectionsModule g M U
  have : IsScalarTower Γ(Z, U) X.functionField V := .of_algebraMap_smul fun _ _ ↦ rfl
  have := isScalarTower_functionField_stalk g (N := N) hξ
  let q := (hU.primeIdealOf ⟨_, hξ⟩).asIdeal
  have : IsLocalization.AtPrime X.functionField q := isLocalization_functionField g hU hξ
  have := isLocalizedModule_genericValueₗ g φ hU hξ hφ hφ'
  have : IsLocalizedModule q.primeCompl (germₗ N hξ) := isLocalizedModule_germₗ N hU hξ
  exact ⟨(IsLocalizedModule.map q.primeCompl (genericValueₗ g φ U) (germₗ N hξ)
      (traceₗ g τ U)).extendScalarsOfIsLocalization q.primeCompl X.functionField,
    IsLocalizedModule.map_apply q.primeCompl (genericValueₗ g φ U) (germₗ N hξ) (traceₗ g τ U)⟩

omit [IsFinite g] [IsLocallyNoetherian Z] in
/-- The scalar towers of the functions on `U`, the local ring at `z`, the function field of `X` and
the stalks of `N`. -/
private theorem isScalarTower_stalk {z : Z} (hz : z ∈ U) (h : g (genericPoint X) ⤳ z) :
    letI := stalkFunctionFieldModule g N
    letI := functionFieldAlgebra g U
    letI := stalkFunctionFieldAlgebra g h
    letI := stalkModule N (g (genericPoint X))
    letI := stalkModule N z
    letI := stalkSpecializesModule N h
    letI := sectionsStalkModule N hz
    letI : Algebra Γ(Z, U) (Z.presheaf.stalk z) := (Z.presheaf.germ U z hz).hom.toAlgebra
    IsScalarTower Γ(Z, U) (Z.presheaf.stalk z) (N.presheaf.stalk z) ∧
      IsScalarTower (Z.presheaf.stalk z) X.functionField
        (N.presheaf.stalk (g (genericPoint X))) ∧
      IsScalarTower Γ(Z, U) (Z.presheaf.stalk z) X.functionField := by
  let := functionFieldAlgebra g U
  let := stalkFunctionFieldAlgebra g h
  let : Algebra Γ(Z, U) (Z.presheaf.stalk z) := (Z.presheaf.germ U z hz).hom.toAlgebra
  exact ⟨isScalarTower_sectionsStalk N hz, isScalarTower_stalkFunctionField g N h,
    .of_algebraMap_eq fun r ↦ germToFunctionField_app_eq g hz h r⟩

omit [IsIntegral X] [IsIso (g.stalkMap (genericPoint X))] [Nonempty (g ⁻¹ᵁ U)] in
/-- The functions on the preimage of `U` are a finitely presented module over the Noetherian ring of
the functions on `U`. -/
private theorem finitePresentation_preimage (hU : IsAffineOpen U) :
    letI : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    IsNoetherianRing Γ(Z, U) ∧ Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) ∧
      Module.FinitePresentation Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := by
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have h₁ : IsNoetherianRing Γ(Z, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have h₂ : Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := g.finite_app U hU
  exact ⟨h₁, h₂, Module.finitePresentation_of_finite _ _⟩

include hU in
/-- The stalk `δ` of the trace on an affine open subset `U` is bijective. -/
private theorem bijective_stalk_of_isAffineOpen [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X))
    (hτ : g.IsTrace τ) :
    letI := stalkFunctionFieldModule g N
    ∀ δ : V →ₗ[X.functionField] N.presheaf.stalk (g (genericPoint X)),
      (∀ t : Γ(M, g ⁻¹ᵁ U),
        δ (genericValue φ (g ⁻¹ᵁ U) t) = N.presheaf.germ U _ hξ (τ.app U t)) →
      Function.Bijective δ := by
  intro δ hδ
  let := stalkFunctionFieldModule g N
  let := sectionsStalkModule N hξ
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  let := functionFieldAlgebra g U
  let := functionFieldModule (V := V) g U
  let := preimageSectionsModule g M U
  have ⟨_, _, _⟩ := isScalarTower_preimage g V M U
  have := isScalarTower_functionField_stalk g (N := N) hξ
  have ⟨_, _, _⟩ := finitePresentation_preimage g hU
  let q := (hU.primeIdealOf ⟨_, hξ⟩).asIdeal
  have : IsLocalization.AtPrime X.functionField q := isLocalization_functionField g hU hξ
  have := isLocalizedModule_genericValueₗ g φ hU hξ hφ hφ'
  have : IsLocalizedModule q.primeCompl (germₗ N hξ) := isLocalizedModule_germₗ N hU hξ
  exact integralClosure.bijective_of_trace q (genericValueₗ g φ U) (germₗ N hξ)
    (fun b t ↦ genericValue_smul φ _ b t) (τ := traceₗ g τ U)
    (fun h ↦ hτ U hU h.toAddMonoidHom fun r a ↦ h.map_smul r a) hδ

include hU in
/-- At a point `z` of an affine open subset `U`, the stalk `δ` of the trace identifies the
localization of the sections over the preimage of `U` with the image of the evaluation at `1`. -/
private theorem mem_range_evalOne_iff_of_isAffineOpen [IsNormal X] [M.IsQuasicoherent]
    [N.IsQuasicoherent] (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X))
    (hτ : g.IsTrace τ) {z : Z} (hz : z ∈ U) (h : g (genericPoint X) ⤳ z) :
    letI := stalkFunctionFieldModule g N
    letI := stalkFunctionFieldAlgebra g h
    letI := stalkModule N z
    letI := stalkSpecializesModule N h
    ∀ δ : V →ₗ[X.functionField] N.presheaf.stalk (g (genericPoint X)),
      (∀ t : Γ(M, g ⁻¹ᵁ U),
        δ (genericValue φ (g ⁻¹ᵁ U) t) = N.presheaf.germ U _ hξ (τ.app U t)) →
      ∀ β : V, δ β ∈ LinearMap.range
          (integralClosure.evalOne X.functionField (stalkSpecializesₗ N h)) ↔
        ∃ s : Γ(Z, U), z ∈ Z.basicOpen s ∧ ∃ t : Γ(M, g ⁻¹ᵁ U),
          X.germToFunctionField (g ⁻¹ᵁ U) (g.app U s) • β = genericValue φ (g ⁻¹ᵁ U) t := by
  intro δ hδ β
  let := stalkModule N (g (genericPoint X))
  let := stalkFunctionFieldModule g N
  let := sectionsStalkModule N hξ
  let q := (hU.primeIdealOf ⟨_, hξ⟩).asIdeal
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  let := functionFieldAlgebra g U
  let := functionFieldModule (V := V) g U
  let := preimageSectionsModule g M U
  have ⟨_, _, _⟩ := isScalarTower_preimage g V M U
  have := isScalarTower_functionField_stalk g (N := N) hξ
  have ⟨_, _, _⟩ := finitePresentation_preimage g hU
  have : IsLocalization.AtPrime X.functionField q :=
    isLocalization_functionField g hU hξ
  have : IsLocalizedModule q.primeCompl (germₗ N hξ) := isLocalizedModule_germₗ N hU hξ
  have := isLocalizedModule_genericValueₗ g φ hU hξ hφ hφ'
  let := stalkFunctionFieldAlgebra g h
  let := stalkModule N z
  let := stalkSpecializesModule N h
  let := sectionsStalkModule N hz
  let : Algebra Γ(Z, U) (Z.presheaf.stalk z) := (Z.presheaf.germ U z hz).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨z, hz⟩).asIdeal
  have : IsLocalization.AtPrime (Z.presheaf.stalk z) p := hU.isLocalization_stalk ⟨z, hz⟩
  have : IsLocalizedModule p.primeCompl (germₗ N hz) := isLocalizedModule_germₗ N hU hz
  have ⟨_, _, _⟩ := isScalarTower_stalk g (N := N) hz h
  have : IsIntegralClosure Γ(X, g ⁻¹ᵁ U) Γ(Z, U) X.functionField :=
    isIntegralClosure_functionField g hU
  refine (integralClosure.mem_range_evalOne_iff_of_trace q (genericValueₗ g φ U) (germₗ N hξ) p
    (germₗ N hz) (stalkSpecializesₗ N h) (stalkSpecializesₗ_germ N hz h)
    (fun b t ↦ genericValue_smul φ _ b t) (τ := traceₗ g τ U)
    (fun h ↦ hτ U hU h.toAddMonoidHom fun r a ↦ h.map_smul r a) hδ β).trans ?_
  exact exists_congr fun s ↦ and_congr_left' (notMem_primeIdealOf_iff hU hz s)

end Affine

variable [IsNormal X] [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- The stalk of a trace `τ : g_* M ⟶ N` at the image of the generic point is a `k(X)`-linear
isomorphism from `V` to the stalk of `N`. -/
theorem exists_bijective_isGenericStalk (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X))
    (hτ : g.IsTrace τ) :
    letI := stalkFunctionFieldModule g N
    ∃ δ : V →ₗ[X.functionField] N.presheaf.stalk (g (genericPoint X)),
      Function.Bijective δ ∧ IsGenericStalk g φ τ δ := by
  let := stalkFunctionFieldModule g N
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hξ₀, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (genericPoint X))) isOpen_univ
  have : Nonempty (g ⁻¹ᵁ U₀) := ⟨⟨genericPoint X, hξ₀⟩⟩
  obtain ⟨δ, hδ⟩ := exists_stalk_of_isAffineOpen g φ τ hU₀ hξ₀ hφ hφ'
  refine ⟨δ, bijective_stalk_of_isAffineOpen g φ τ hU₀ hξ₀ hφ hφ' hτ δ hδ, fun U hU hξ t ↦ ?_⟩
  obtain ⟨_, ⟨D, hD, rfl⟩, hξD, hDU⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show g (genericPoint X) ∈ (U ⊓ U₀ : Z.Opens) from ⟨hξ, hξ₀⟩) (U ⊓ U₀).isOpen
  have : Nonempty (g ⁻¹ᵁ D) := ⟨⟨genericPoint X, hξD⟩⟩
  obtain ⟨δ', hδ'⟩ := exists_stalk_of_isAffineOpen g φ τ hD hξD hφ hφ'
  have key (W : Z.Opens) (hξW : g (genericPoint X) ∈ W) (i : D ⟶ W) (t : Γ(M, g ⁻¹ᵁ W)) :
      haveI : Nonempty (g ⁻¹ᵁ W) := ⟨⟨genericPoint X, hξW⟩⟩
      δ' (genericValue φ (g ⁻¹ᵁ W) t) = N.presheaf.germ W _ hξW (τ.app W t) := by
    have : Nonempty (g ⁻¹ᵁ W) := ⟨⟨genericPoint X, hξW⟩⟩
    rw [← genericValue_map φ ((Opens.map g.base).map i) t]
    refine (hδ' _).trans (Eq.trans ?_ (N.presheaf.germ_res_apply i _ hξD (τ.app W t)))
    exact congrArg _ (ConcreteCategory.congr_hom (τ.mapPresheaf.naturality i.op) t)
  have hδδ' : δ = δ' := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨b, hb, t, ht⟩ :=
      exists_germToFunctionField_ne_zero φ (hU₀.preimage g) hξ₀ v (hφ' v)
    refine smul_right_injective _ hb ?_
    change _ • δ v = _ • δ' v
    rw [← map_smul, ← map_smul, ht, hδ, key U₀ hξ₀ (homOfLE (hDU.trans inf_le_right))]
  exact hδδ' ▸ key U hξ (homOfLE (hDU.trans inf_le_left)) t

omit [IsFinite g] [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] [IsNormal X]
  [M.IsQuasicoherent] in
/-- If a function `s` on an affine open neighbourhood `U` of `z` is invertible at `z` and `s β` is
given by a section over the preimage of `U`, then `β` is in the stalk of `g_* M` at `z`. -/
private theorem mem_pushforwardStalkImage_of_smul_eq {U : Z.Opens} (hU : IsAffineOpen U)
    [Nonempty (g ⁻¹ᵁ U)] {z : Z} (h : g (genericPoint X) ⤳ z) {s : Γ(Z, U)}
    (hs : z ∈ Z.basicOpen s) {β : V} {t : Γ(M, g ⁻¹ᵁ U)}
    (ht : X.germToFunctionField (g ⁻¹ᵁ U) (g.app U s) • β = genericValue φ (g ⁻¹ᵁ U) t) :
    β ∈ pushforwardStalkImage g φ z := by
  have hξ := h.mem_open (Z.basicOpen s).isOpen hs
  have : Nonempty (g ⁻¹ᵁ Z.basicOpen s) := ⟨⟨genericPoint X, hξ⟩⟩
  let i : Z.basicOpen s ⟶ U := homOfLE (Z.basicOpen_le s)
  obtain ⟨u, hu⟩ := (Z.toRingedSpace.isUnit_res_basicOpen s).map (g.app (Z.basicOpen s)).hom
  have hu' : X.germToFunctionField (g ⁻¹ᵁ Z.basicOpen s) u =
      X.germToFunctionField (g ⁻¹ᵁ U) (g.app U s) :=
    ((congrArg _ hu).trans (germToFunctionField_app_eq g hs h _)).trans
      ((congrArg (fun a ↦ g.stalkMap (genericPoint X) (Z.presheaf.stalkSpecializes h a))
        (Z.presheaf.germ_res_apply i z hs s)).trans
          (germToFunctionField_app_eq g (Z.basicOpen_le s hs) h s).symm)
  refine ⟨_, hU.basicOpen s, hs, hξ,
    (↑u⁻¹ : Γ(X, g ⁻¹ᵁ Z.basicOpen s)) • M.presheaf.map ((Opens.map g.base).map i).op t, ?_⟩
  rw [genericValue_smul, genericValue_map, ← ht, ← hu', smul_smul, ← map_mul, Units.inv_mul,
    map_one, one_smul]

variable {g φ τ} in
/-- The stalk `δ` of the evaluation at `1` identifies the stalk of `g_* M` at `z` with the image of
the evaluation at `1` on the homomorphisms from the integral closure of `𝒪_{Z,z}` in `k(X)` to
`N_z`. -/
theorem mem_range_evalOne_iff_mem_pushforwardStalkImage
    (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X))
    (hτ : g.IsTrace τ) :
    letI := stalkFunctionFieldModule g N
    ∀ δ : V →ₗ[X.functionField] N.presheaf.stalk (g (genericPoint X)),
      IsGenericStalk g φ τ δ →
    ∀ (z : Z) (h : g (genericPoint X) ⤳ z) (β : V),
      letI := stalkFunctionFieldAlgebra g h
      letI := stalkModule N z
      letI := stalkSpecializesModule N h
      δ β ∈ LinearMap.range (integralClosure.evalOne X.functionField (stalkSpecializesₗ N h)) ↔
        β ∈ pushforwardStalkImage g φ z := by
  intro δ hδ z h β
  let := stalkFunctionFieldModule g N
  let := stalkFunctionFieldAlgebra g h
  let := stalkModule N z
  let := stalkSpecializesModule N h
  have key {U : Z.Opens} (hU : IsAffineOpen U) (hz : z ∈ U) (hξ : g (genericPoint X) ∈ U) :=
    haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
    mem_range_evalOne_iff_of_isAffineOpen g φ τ hU hξ hφ hφ' hτ hz h δ (hδ U hU hξ) β
  refine ⟨fun H ↦ ?_, fun ⟨U, hU, hz, hξ, t, ht⟩ ↦ (key hU hz hξ).2 ⟨1, ?_, t, ?_⟩⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    have hξ := h.mem_open U.isOpen hz
    have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
    obtain ⟨s, hs, t, ht⟩ := (key hU hz hξ).1 H
    exact mem_pushforwardStalkImage_of_smul_eq g φ hU h hs ht
  · rwa [Z.basicOpen_of_isUnit isUnit_one]
  · rw [map_one, map_one, one_smul, ht]

omit [IsFinite g] [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] [IsNormal X]
  [M.IsQuasicoherent] in
/-- The stalk of `g_* M` at `g x` is contained in the stalk of `M` at `x`. -/
theorem pushforwardStalkImage_subset (x : X) :
    pushforwardStalkImage g φ (g x) ⊆ genericStalkImage φ x :=
  fun _ ⟨U, _, hx, _, t, ht⟩ ↦ ⟨g ⁻¹ᵁ U, hx, t, ht⟩

omit [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] [IsNormal X] in
/-- The stalk of `M` at `x` is generated, over the local ring at `x`, by the stalk of `g_* M` at
`g x`. -/
theorem exists_mem_pushforwardStalkImage_of_mem_genericStalkImage {x : X} {β : V}
    (hβ : β ∈ genericStalkImage φ x) :
    ∃ (a : X.presheaf.stalk x), ∃ β' ∈ pushforwardStalkImage g φ (g x),
      β = algebraMap _ X.functionField a • β' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  have hξ : g (genericPoint X) ∈ U :=
    ((genericPoint_specializes x).map g.continuous).mem_open U.isOpen hx
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
  obtain ⟨c, hc, t, ht⟩ := (mem_genericStalkImage_iff φ (hU.preimage g) hx β).1 hβ
  obtain ⟨u, hu⟩ := (X.mem_basicOpen c x hx).1 hc
  refine ⟨(↑u⁻¹ : X.presheaf.stalk x), genericValue φ (g ⁻¹ᵁ U) t, ⟨U, hU, hx, hξ, t, rfl⟩, ?_⟩
  have hu' : algebraMap (X.presheaf.stalk x) X.functionField u =
      X.germToFunctionField (g ⁻¹ᵁ U) c :=
    hu ▸ X.presheaf.germ_stalkSpecializes_apply hx _ c
  rw [← ht, ← hu', smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]

omit [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] [IsNormal X] in
/-- The functions on the preimage of an affine open neighbourhood of `z` are integral over the local
ring of `Z` at `z`. -/
private theorem isIntegral_germToFunctionField {U : Z.Opens} (hU : IsAffineOpen U)
    [Nonempty (g ⁻¹ᵁ U)] {z : Z} (hz : z ∈ U) (h : g (genericPoint X) ⤳ z)
    (b : Γ(X, g ⁻¹ᵁ U)) :
    letI := stalkFunctionFieldAlgebra g h
    X.germToFunctionField (g ⁻¹ᵁ U) b ∈ integralClosure (Z.presheaf.stalk z) X.functionField := by
  let := stalkFunctionFieldAlgebra g h
  let : Algebra Γ(X, g ⁻¹ᵁ U) X.functionField := (X.germToFunctionField (g ⁻¹ᵁ U)).hom.toAlgebra
  let : Algebra Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra Γ(Z, U) X.functionField :=
    ((X.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
  let : Algebra Γ(Z, U) (Z.presheaf.stalk z) := (Z.presheaf.germ U z hz).hom.toAlgebra
  have : IsScalarTower Γ(Z, U) Γ(X, g ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Z, U) (Z.presheaf.stalk z) X.functionField :=
    .of_algebraMap_eq fun r ↦ germToFunctionField_app_eq g hz h r
  have : Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := g.finite_app U hU
  exact ((Algebra.IsIntegral.isIntegral (R := Γ(Z, U)) b).algebraMap
    (B := X.functionField)).tower_top

private theorem eq_of_forall_mem_basicOpen_iff {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U)
    {y y' : Y} (hy : y ∈ U) (hy' : y' ∈ U)
    (h : ∀ r : Γ(Y, U), y ∈ Y.basicOpen r ↔ y' ∈ Y.basicOpen r) : y = y' := by
  have h' : hU.primeIdealOf ⟨y, hy⟩ = hU.primeIdealOf ⟨y', hy'⟩ :=
    PrimeSpectrum.ext (Ideal.ext fun r ↦ not_iff_not.1 <|
      (notMem_primeIdealOf_iff hU hy r).trans ((h r).trans (notMem_primeIdealOf_iff hU hy' r).symm))
  exact (hU.fromSpec_primeIdealOf ⟨y, hy⟩).symm.trans
    ((congrArg _ h').trans (hU.fromSpec_primeIdealOf ⟨y', hy'⟩))

omit [IsLocallyNoetherian Z] [IsIso (g.stalkMap (genericPoint X))] [IsNormal X] in
/-- A maximal ideal `P` of the integral closure of the local ring at `z` that lies over the maximal
ideal comes from a point `x` over `z`: a function on the preimage of `U` is not in `P` if and
only if it is invertible at `x`. -/
private theorem exists_mem_basicOpen_iff_of_isMaximal {U : Z.Opens} (hU : IsAffineOpen U)
    [Nonempty (g ⁻¹ᵁ U)] {z : Z} (hz : z ∈ U) (h : g (genericPoint X) ⤳ z) :
    letI := stalkFunctionFieldAlgebra g h
    ∀ (P : Ideal (integralClosure (Z.presheaf.stalk z) X.functionField)) [P.IsMaximal],
      P.under (Z.presheaf.stalk z) = IsLocalRing.maximalIdeal (Z.presheaf.stalk z) →
      ∃ x : X, g x ∈ U ∧ g x = z ∧ ∀ b : Γ(X, g ⁻¹ᵁ U),
        (⟨X.germToFunctionField (g ⁻¹ᵁ U) b, isIntegral_germToFunctionField g hU hz h b⟩ :
          integralClosure (Z.presheaf.stalk z) X.functionField) ∉ P ↔ x ∈ X.basicOpen b := by
  let := stalkFunctionFieldAlgebra g h
  intro P _ hPz
  let i : Γ(X, g ⁻¹ᵁ U) →+* integralClosure (Z.presheaf.stalk z) X.functionField :=
    (X.germToFunctionField (g ⁻¹ᵁ U)).hom.codRestrict _ (isIntegral_germToFunctionField g hU hz h)
  obtain ⟨x, hx, hxP⟩ : ∃ (x : X) (hx : g x ∈ U),
      ((hU.preimage g).primeIdealOf ⟨x, hx⟩).asIdeal = P.comap i := by
    obtain ⟨x, hx, h⟩ := DCAG.IdealPowerSupport.exists_primeIdealOf ⟨g ⁻¹ᵁ U, hU.preimage g⟩
      ⟨P.comap i, inferInstance⟩
    exact ⟨x, hx, congrArg PrimeSpectrum.asIdeal h⟩
  have hxP' (b : Γ(X, g ⁻¹ᵁ U)) : i b ∉ P ↔ x ∈ X.basicOpen b := by
    rw [← notMem_primeIdealOf_iff (hU.preimage g) hx, hxP, Ideal.mem_comap]
  have hxz : g x = z := eq_of_forall_mem_basicOpen_iff hU hx hz fun a ↦ by
    have ha : i (g.app U a) = algebraMap (Z.presheaf.stalk z) _ (Z.presheaf.germ U z hz a) :=
      Subtype.ext (germToFunctionField_app_eq g hz h a)
    refine (show g x ∈ Z.basicOpen a ↔ x ∈ X.basicOpen (g.app U a) from
      g.preimage_basicOpen a ▸ .rfl).trans ((hxP' _).symm.trans ?_)
    rw [ha, ← Ideal.mem_comap, ← Ideal.under_def, hPz, IsLocalRing.notMem_maximalIdeal,
      Z.mem_basicOpen a z hz]
  exact ⟨x, hx, hxz, hxP'⟩

variable {g φ τ} in
/-- An element of `V` which is in the stalk of `M` at all points over `z` is in the stalk of `g_* M`
at `z`: the points over `z` are the maximal ideals of the integral closure of the local ring at
`z`, and a module is determined by its localizations at them ([Stacks, Tag 00HN]). -/
theorem mem_pushforwardStalkImage_of_forall_mem_genericStalkImage
    (hφ : ∀ W : X.Opens, Function.Injective (φ.app W))
    (hφ' : ∀ v, v ∈ genericStalkImage φ (genericPoint X))
    (hτ : g.IsTrace τ) {z : Z} (h : g (genericPoint X) ⤳ z) {β : V}
    (hβ : ∀ x : X, g x = z → β ∈ genericStalkImage φ x) : β ∈ pushforwardStalkImage g φ z := by
  let := stalkFunctionFieldModule g N
  let := stalkFunctionFieldAlgebra g h
  let := stalkModule N z
  let := stalkSpecializesModule N h
  obtain ⟨δ, -, hδ⟩ := exists_bijective_isGenericStalk g φ τ hφ hφ' hτ
  obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hξ := h.mem_open U.isOpen hz
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint X, hξ⟩⟩
  have := isLocalization_atPrime_functionField g h
  have := isScalarTower_stalkFunctionField g N h
  let : Algebra (Z.presheaf.stalk z) (Z.presheaf.stalk (g (genericPoint X))) :=
    (Z.presheaf.stalkSpecializes h).hom.toAlgebra
  refine (mem_range_evalOne_iff_mem_pushforwardStalkImage hφ hφ' hτ δ hδ z h β).1
    (integralClosure.mem_range_evalOne_of_forall_exists (q' := (IsLocalRing.maximalIdeal
      (Z.presheaf.stalk (g (genericPoint X)))).under (Z.presheaf.stalk z)) _ _ fun P hP hPz ↦ ?_)
  obtain ⟨x, hx, hxz, hxP⟩ := exists_mem_basicOpen_iff_of_isMaximal g hU hz h P hPz
  obtain ⟨c, hc, t, ht⟩ := (mem_genericStalkImage_iff φ (hU.preimage g) hx β).1 (hβ x hxz)
  refine ⟨⟨_, isIntegral_germToFunctionField g hU hz h c⟩, (hxP c).2 hc, ?_⟩
  rw [← map_smul, ht]
  exact (mem_range_evalOne_iff_mem_pushforwardStalkImage hφ hφ' hτ δ hδ z h _).2
    ⟨U, hU, hz, hξ, t, rfl⟩

end AlgebraicGeometry.Scheme
