/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackSections/Qcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Descent
public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic

/-!
# Flat base change for global sections

Let `X' = X ×_S S'` with `S` and `S'` affine, `S' ⟶ S` flat and `X` quasi-compact and
quasi-separated, and let `F` be a quasi-coherent module on `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections`: the pull-back of sections `Γ(F,
  U) → Γ(p^* F, p⁻¹ U)`.
* `DCAG.AlgebraicGeometry.SectionsBaseChange.baseAlgebra`,
  `DCAG.AlgebraicGeometry.SectionsBaseChange.baseModule`: the structures over the global functions
  of the base.

## Main results

* `DCAG.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange`: `Γ(S', 𝒪) ⊗
  Γ(X, F) ≅ Γ(X', p^* F)`.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.FlatSectionsDescent
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.SectionsBaseChange

variable {S T X Y : Scheme.{u}}

/-- An open is contained in the preimage of the whole base. -/
theorem le_preimage_top (f : X ⟶ S) (U : X.Opens) : U ≤ f ⁻¹ᵁ (⊤ : S.Opens) := by simp

/-! ### Scalar structures over the base -/

/-- The `Γ(S, ⊤)`-algebra structure on `Γ(T, ⊤)` given by a morphism `q : T ⟶ S`. -/
@[instance_reducible]
def baseAlgebra (q : T ⟶ S) : Algebra Γ(S, ⊤) Γ(T, ⊤) :=
  (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom.toAlgebra

/-- The `Γ(W, ⊤)`-module structure on the sections of an `𝒪_Z`-module over an open of `Z`, given a
morphism `h : Z ⟶ W`. -/
@[instance_reducible]
def baseModule {Z W : Scheme.{u}} (h : Z ⟶ W) (M : Z.Modules) (U : Z.Opens) :
    Module Γ(W, ⊤) Γ(M, U) :=
  Module.compHom _ (h.appLE ⊤ U (le_preimage_top h U)).hom

/-- The two ways round a cartesian square agree on sections. -/
theorem sectionsSquare_comm {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}
    (H : IsPullback p k iX q) (V : Y.Opens) (a : Γ(S, ⊤)) :
    ((p ≫ iX).appLE ⊤ V (le_preimage_top (p ≫ iX) V)).hom a =
      (k.appLE ⊤ V (le_preimage_top k V)).hom
        ((q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom a) := by
  have e1 : q.appLE ⊤ ⊤ (le_preimage_top q ⊤) ≫ k.appLE ⊤ V (le_preimage_top k V) =
      (k ≫ q).appLE ⊤ V _ := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  exact congrArg (fun m : Γ(S, ⊤) ⟶ Γ(Y, V) => m.hom a)
    ((congrArg (fun m : Y ⟶ S => m.appLE ⊤ V (le_preimage_top m V)) H.w).trans e1.symm)

/-- A section of the base, restricted to `p ⁻¹ᵁ U`, factors through `Γ(X, U)`. -/
theorem appLE_comp_base (iX : X ⟶ S) (p : Y ⟶ X) (U : X.Opens) (a : Γ(S, ⊤)) :
    ((p ≫ iX).appLE ⊤ (p ⁻¹ᵁ U) (le_preimage_top (p ≫ iX) _)).hom a =
      (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom ((iX.appLE ⊤ U (le_preimage_top iX U)).hom a) := by
  have e1 : iX.appLE ⊤ U (le_preimage_top iX U) ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl =
      (p ≫ iX).appLE ⊤ (p ⁻¹ᵁ U) _ := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  exact (congrArg (fun m : Γ(S, ⊤) ⟶ Γ(Y, p ⁻¹ᵁ U) => m.hom a) e1).symm

/-- The structures over the global functions of `S` and of `T` on the sections of a module on the
fibre product form a tower. -/
theorem baseTower {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}
    (H : IsPullback p k iX q) (G : Y.Modules) (V : Y.Opens) :
    letI := baseAlgebra q
    letI := baseModule (p ≫ iX) G V
    letI := baseModule k G V
    IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(G, V) :=
  let := baseAlgebra q
  let := baseModule (p ≫ iX) G V
  let := baseModule k G V
  DCAG.FlatSectionsDescent.isScalarTower_of_smul_eq _ (fun _ _ => rfl) _ (fun _ _ => rfl)
    (sectionsSquare_comm H V)

/-! ### Sections of a pullback -/

/-- The pull-back of sections `Γ(F, U) → Γ(p^* F, p⁻¹ U)`. -/
noncomputable def pullbackUnitSections (p : Y ⟶ X) (F : X.Modules) (U : X.Opens) :
    Γ(F, U) →+ Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U).hom

/-- The restriction of the pull-back of a section to an open `V` of `p⁻¹ U`. -/
theorem map_pullbackUnitSections (p : Y ⟶ X) (F : X.Modules) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (a : Γ(F, U)) :
    ((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE h).op (pullbackUnitSections p F U a) =
      (Scheme.Modules.pullbackSection p F U V h a :
        Γ((Scheme.Modules.pullback p).obj F, V)) := rfl

/-- The pull-back of sections `Γ(F, U) → Γ(p^* F, V)` for `V ⊆ p⁻¹ U`. -/
def pullbackSectionsHom (p : Y ⟶ X) (F : X.Modules) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ p ⁻¹ᵁ U) : Γ(F, U) →+ Γ((Scheme.Modules.pullback p).obj F, V) :=
  (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE h).op).hom.comp
    (pullbackUnitSections p F U)

/-- The pull-back of sections is semilinear. -/
theorem pullbackUnitSections_smul (p : Y ⟶ X) (F : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (a : Γ(F, U)) :
    pullbackUnitSections p F U (r • a) = (p.app U).hom r • pullbackUnitSections p F U a :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F) r a

/-- The pull-back of sections is compatible with restriction. -/
theorem pullbackUnitSections_naturality (p : Y ⟶ X) (F : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (a : Γ(F, U)) :
    pullbackUnitSections p F V (F.presheaf.map (homOfLE h).op a) =
      ((Scheme.Modules.pullback p).obj F).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono p h)).op (pullbackUnitSections p F U a) := by
  have hnat : F.presheaf.map (homOfLE h).op ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app V =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U ≫
        ((Scheme.Modules.pushforward p).obj
          ((Scheme.Modules.pullback p).obj F)).presheaf.map (homOfLE h).op :=
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).mapPresheaf.naturality
      (homOfLE h).op
  exact congrArg (fun (t : Γ(F, U) ⟶ Γ((Scheme.Modules.pushforward p).obj
    ((Scheme.Modules.pullback p).obj F), V)) => ConcreteCategory.hom t a) hnat

/-! ### Gluing two sections of a sheaf of abelian groups -/

/-- Two sections of a sheaf agreeing on the intersection glue over the union. -/
theorem sheaf_glue_pair {Z : TopCat.{u}} (sh : TopCat.Sheaf Ab.{u} Z) (U₁ U₂ : Opens Z)
    (x₁ : sh.1.obj (op U₁)) (x₂ : sh.1.obj (op U₂))
    (hx : sh.1.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op x₁ =
      sh.1.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op x₂) :
    ∃ y : sh.1.obj (op (U₁ ⊔ U₂)),
      sh.1.map (homOfLE (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).op y = x₁ ∧
      sh.1.map (homOfLE (le_sup_right : U₂ ≤ U₁ ⊔ U₂)).op y = x₂ := by
  classical
  have hcover : U₁ ⊔ U₂ ≤ ⨆ b : Bool, cond b U₂ U₁ := by
    rw [iSup_bool_eq]
    exact le_of_eq (sup_comm U₁ U₂)
  have hle : ∀ b : Bool, cond b U₂ U₁ ≤ U₁ ⊔ U₂ := fun b => by cases b <;> simp
  have key : ∀ (V W : Opens Z) (_ : V ⊓ W ≤ U₁ ⊓ U₂) (h₁ : V ⊓ W ≤ U₁) (h₂ : V ⊓ W ≤ U₂),
      sh.1.map (homOfLE h₁).op x₁ = sh.1.map (homOfLE h₂).op x₂ := by
    intro V W hV h₁ h₂
    have e := congrArg (sh.1.map (homOfLE hV).op) hx
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← sh.1.map_comp,
      ← sh.1.map_comp] at e
  have hcpt : TopCat.Presheaf.IsCompatible sh.1 (fun b : Bool => cond b U₂ U₁)
      (fun b => match b with | true => x₂ | false => x₁) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · exact key U₁ U₂ le_rfl inf_le_left inf_le_right
    · exact (key U₂ U₁ (by rw [inf_comm]) inf_le_right inf_le_left).symm
    · rfl
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' sh (fun b : Bool => cond b U₂ U₁)
    (U₁ ⊔ U₂) (fun b => homOfLE (hle b)) hcover
    (fun b => match b with | true => x₂ | false => x₁) hcpt
  exact ⟨y, hy false, hy true⟩

/-- If the homomorphism `Γ(T, ⊤) ⊗ Γ(X, U) → Γ(Y, V)` is an isomorphism, the square of rings of
sections is a pushout. -/
theorem algebraIsPushout_sections {q : T ⟶ S} {iX : X ⟶ S}
    {p : Y ⟶ X} {k : Y ⟶ T} (H : IsPullback p k iX q) (U : X.Opens) (UY : Y.Opens)
    (hUST : (⊤ : T.Opens) ≤ q ⁻¹ᵁ (⊤ : S.Opens)) (hUSX : U ≤ iX ⁻¹ᵁ (⊤ : S.Opens))
    (hUY : UY = p ⁻¹ᵁ U ⊓ k ⁻¹ᵁ (⊤ : T.Opens))
    (hiso : IsIso (pushoutSection H hUST hUSX hUY))
    (hp' : UY ≤ p ⁻¹ᵁ U) (hk' : UY ≤ k ⁻¹ᵁ (⊤ : T.Opens))
    [Algebra Γ(S, ⊤) Γ(T, ⊤)]
    (h1 : ∀ r, algebraMap Γ(S, ⊤) Γ(T, ⊤) r = (q.appLE ⊤ ⊤ hUST).hom r)
    [Algebra Γ(S, ⊤) Γ(X, U)]
    (h2 : ∀ r, algebraMap Γ(S, ⊤) Γ(X, U) r = (iX.appLE ⊤ U hUSX).hom r)
    [Algebra Γ(T, ⊤) Γ(Y, UY)]
    (h3 : ∀ r, algebraMap Γ(T, ⊤) Γ(Y, UY) r = (k.appLE ⊤ UY hk').hom r)
    [Algebra Γ(X, U) Γ(Y, UY)]
    (h4 : ∀ r, algebraMap Γ(X, U) Γ(Y, UY) r = (p.appLE U UY hp').hom r)
    [Algebra Γ(S, ⊤) Γ(Y, UY)]
    [IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(Y, UY)]
    [IsScalarTower Γ(S, ⊤) Γ(X, U) Γ(Y, UY)] :
    Algebra.IsPushout Γ(S, ⊤) Γ(T, ⊤) Γ(X, U) Γ(Y, UY) := by
  have key : ∀ {A B : CommRingCat} [Algebra A B] (f : A ⟶ B),
      (∀ r, algebraMap A B r = f.hom r) → CommRingCat.ofHom (algebraMap A B) = f :=
    fun _ h => CommRingCat.hom_ext (RingHom.ext h)
  rw [← CommRingCat.isPushout_iff_isPushout, key _ h1, key _ h2, key _ h3, key _ h4]
  exact ((isIso_pushoutSection_iff H hUST hUSX hUY).mp hiso).flip

/-- For `V = p⁻¹ U`, `pullbackSection` is `pullbackUnitSections`. -/
theorem pullbackSection_eq_pullbackUnitSections (p : Y ⟶ X) (F : X.Modules) (U : X.Opens)
    (a : Γ(F, U)) :
    (Scheme.Modules.pullbackSection p F U (p ⁻¹ᵁ U) le_rfl a :
        Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U)) = pullbackUnitSections p F U a := by
  rw [← map_pullbackUnitSections p F U (p ⁻¹ᵁ U) le_rfl,
    show (homOfLE (le_refl (p ⁻¹ᵁ U))).op = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  rfl

/-- On global sections, `pullbackSectionsHom` is `pullbackUnitSections`. -/
theorem pullbackSectionsHom_top (p : Y ⟶ X) (F : X.Modules) (a : Γ(F, ⊤)) :
    pullbackSectionsHom p F ⊤ ⊤ (le_preimage_top p ⊤) a = pullbackUnitSections p F ⊤ a :=
  pullbackSection_eq_pullbackUnitSections p F ⊤ a

/-- A quasi-compact open is a finite union of affine opens. -/
private theorem exists_finite_affine_cover {U : X.Opens} (hU : IsCompact (X := X) U) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ U) ∧ U ≤ ⨆ i, V i := by
  obtain ⟨I, hI, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  refine ⟨I, hI.to_subtype, fun i => i.1, fun i => i.1.2, fun i => ?_,
    le_of_eq (by rw [e, iSup_subtype'])⟩
  rw [e]
  exact le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)

/-! ### Restriction maps over the base rings -/

/-- The restriction of sections of `F`, as a homomorphism of `Γ(S, ⊤)`-modules. -/
def baseResHom (iX : X ⟶ S) (F : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    letI := baseModule iX F U
    letI := baseModule iX F V
    Γ(F, U) →ₗ[Γ(S, ⊤)] Γ(F, V) :=
  letI := baseModule iX F U
  letI := baseModule iX F V
  { toFun := (F.presheaf.map (homOfLE h).op).hom
    map_add' := (F.presheaf.map (homOfLE h).op).hom.map_add
    map_smul' := fun a x =>
      map_smul_of_smul_eq _ (fun _ _ => rfl) _ (fun _ _ => rfl)
        (X.presheaf.map (homOfLE h).op).hom
        (fun a => (congrArg (fun m : Γ(S, ⊤) ⟶ Γ(X, V) => m.hom a)
          (Scheme.Hom.appLE_map iX (le_preimage_top iX U) (homOfLE h).op)).symm)
        _ (fun r y => Scheme.Modules.map_smul F (homOfLE h) r y) a x }

/-! ### The degreewise comparison -/

/-- The pullback of sections of `F` over `U`, as a homomorphism of `Γ(S, ⊤)`-modules. -/
def sectionsBaseChangeHom (iX : X ⟶ S) (p : Y ⟶ X) (F : X.Modules) (U : X.Opens) :
    letI := baseModule iX F U
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    Γ(F, U) →ₗ[Γ(S, ⊤)] Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) :=
  letI := baseModule iX F U
  letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  { toFun := pullbackUnitSections p F U
    map_add' := (pullbackUnitSections p F U).map_add
    map_smul' := fun a x =>
      map_smul_of_smul_eq _ (fun _ _ => rfl) _ (fun _ _ => rfl)
        (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom (appLE_comp_base iX p U)
        (pullbackUnitSections p F U)
        (fun r y => by
          rw [Scheme.Hom.appLE_eq_app]
          exact pullbackUnitSections_smul p F U r y) a x }

variable {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}

/-- The homomorphism `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Γ(F, U) ⟶ Γ(p^* F, p⁻¹U)` which maps `b ⊗ a` to `b` times
the pullback of `a`. -/
def sectionsBaseChangeMap (H : IsPullback p k iX q) (F : X.Modules) (U : X.Opens) :
    letI := baseAlgebra q
    letI := baseModule iX F U
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(F, U) →ₗ[Γ(T, ⊤)]
      Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) :=
  letI := baseAlgebra q
  letI := baseModule iX F U
  letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  (sectionsBaseChangeHom iX p F U).liftBaseChange Γ(T, ⊤)

/-- For affine opens `U` and `p⁻¹U`, the sections of `p^* F` over `p⁻¹U` are the base change of
those of `F` over `U`. -/
private theorem exists_isBaseChange_pullbackUnitSections (p : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U))
    [alg : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U)] (h : alg = (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom.toAlgebra)
    [Module Γ(X, U) Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U)]
    [IsScalarTower Γ(X, U) Γ(Y, p ⁻¹ᵁ U) Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U)] :
    ∃ ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U),
      (∀ a, pullbackUnitSections p F U a = ρ a) ∧ IsBaseChange Γ(Y, p ⁻¹ᵁ U) ρ := by
  let ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) :=
    { toFun := pullbackUnitSections p F U
      map_add' := (pullbackUnitSections p F U).map_add
      map_smul' := fun r a => by
        rw [pullbackUnitSections_smul, ← Scheme.Hom.appLE_eq_app, RingHom.id_apply,
          ← algebraMap_smul Γ(Y, p ⁻¹ᵁ U) r, h]
        rfl }
  exact ⟨ρ, fun _ => rfl, AlgebraicGeometry.ModuleCat.isBaseChange_of_extendScalarsIso
    (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom h
    (affinePullbackSectionsBaseChangeIso p F hU hV le_rfl) ρ fun m => by
      rw [affinePullbackSectionsBaseChangeIso_one_tmul]
      exact pullbackSection_eq_pullbackUnitSections p F U m⟩

/-- **Stacks 02KG.** Let `S` and `T` be affine, `F` quasi-coherent and `U` an affine open of `X`.
Then `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Γ(F, U) ⟶ Γ(p^* F, p⁻¹U)` is bijective. -/
theorem bijective_sectionsBaseChangeMap_of_isAffineOpen (H : IsPullback p k iX q)
    [IsAffine S] [IsAffine T] (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := baseAlgebra q
    letI := baseModule iX F U
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    Function.Bijective (sectionsBaseChangeMap H F U) := by
  have := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let algAB := baseAlgebra q
  let modAF := baseModule iX F U
  let G := (Scheme.Modules.pullback p).obj F
  let modAG := baseModule (p ≫ iX) G (p ⁻¹ᵁ U)
  let modBG := baseModule k G (p ⁻¹ᵁ U)
  let towerG := baseTower H G (p ⁻¹ᵁ U)
  let algAX := (iX.appLE ⊤ U (le_preimage_top iX U)).hom.toAlgebra
  let algAY := ((p ≫ iX).appLE ⊤ (p ⁻¹ᵁ U) (le_preimage_top (p ≫ iX) _)).hom.toAlgebra
  let algBY := (k.appLE ⊤ (p ⁻¹ᵁ U) (le_preimage_top k _)).hom.toAlgebra
  let algXY := (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  have towerAXY := IsScalarTower.of_algebraMap_eq (appLE_comp_base iX p U)
  have towerATY : IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq (sectionsSquare_comm H (p ⁻¹ᵁ U))
  have towerAXF : IsScalarTower Γ(S, ⊤) Γ(X, U) Γ(F, U) := ⟨fun _ _ _ => mul_smul _ _ _⟩
  have hpo : Algebra.IsPushout Γ(S, ⊤) Γ(T, ⊤) Γ(X, U) Γ(Y, p ⁻¹ᵁ U) :=
    algebraIsPushout_sections H U _ _ _ (by simp) (isIso_pushoutSection_of_isAffineOpen H
      (le_preimage_top q ⊤) (le_preimage_top iX U) (by simp) (isAffineOpen_top S)
        (isAffineOpen_top T) hU) le_rfl (le_preimage_top k _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  let modXG : Module Γ(X, U) Γ(G, p ⁻¹ᵁ U) := .compHom _ (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom
  have towerXYG : IsScalarTower Γ(X, U) Γ(Y, p ⁻¹ᵁ U) Γ(G, p ⁻¹ᵁ U) := ⟨fun _ _ _ => mul_smul _ _ _⟩
  have towerBYG : IsScalarTower Γ(T, ⊤) Γ(Y, p ⁻¹ᵁ U) Γ(G, p ⁻¹ᵁ U) := ⟨fun _ _ _ => mul_smul _ _ _⟩
  obtain ⟨ρ, hρ, hbc⟩ := exists_isBaseChange_pullbackUnitSections p F hU (hU.preimage p) rfl
  exact bijective_liftBaseChange_of_isPushout hbc (sectionsBaseChangeHom iX p F U) hρ

/-- The restrictions of sections compose. -/
theorem presheaf_map_map (F : X.Modules) {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (x : Γ(F, U)) : (F.presheaf.map (homOfLE h₂).op).hom ((F.presheaf.map (homOfLE h₁).op).hom x) =
      (F.presheaf.map (homOfLE (h₂.trans h₁)).op).hom x := by
  exact (ConcreteCategory.congr_hom (F.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op) x).symm

/-- A section whose restrictions to the members of a covering are zero is zero. -/
theorem eq_zero_of_cover (F : X.Modules) {U : X.Opens} {ι : Type u} (V : ι → X.Opens)
    (hV : ∀ i, V i ≤ U) (hU : U ≤ ⨆ i, V i) (x : Γ(F, U))
    (hx : ∀ i, (F.presheaf.map (homOfLE (hV i)).op).hom x = 0) : x = 0 :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} _) V U
    (fun i => homOfLE (hV i)) hU x 0 fun i => (hx i).trans (map_zero _).symm

/-- The homomorphisms from the sections of `F` over the opens of `X` to those of `p^* F` over their
preimages, with the restrictions. -/
def sectionsComparison (H : IsPullback p k iX q) (F : X.Modules) :
    letI := baseAlgebra q
    letI := fun U : X.Opens => baseModule iX F U
    letI := fun U : X.Opens => baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := fun U : X.Opens => baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := fun U : X.Opens => baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    Comparison Γ(S, ⊤) Γ(T, ⊤) X.Opens (fun U => Γ(F, U))
      (fun U => Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U)) :=
  letI := baseAlgebra q
  letI := fun U : X.Opens => baseModule iX F U
  letI := fun U : X.Opens => baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := fun U : X.Opens => baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := fun U : X.Opens => baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  { resM := fun {_ _} h => baseResHom iX F h
    resN := fun {_ _} h =>
      baseResHom k ((Scheme.Modules.pullback p).obj F) (Scheme.Hom.preimage_mono p h)
    cmp := fun U => sectionsBaseChangeHom iX p F U
    resM_resM := presheaf_map_map F
    resN_resN := fun h₁ h₂ => presheaf_map_map ((Scheme.Modules.pullback p).obj F)
      (Scheme.Hom.preimage_mono p h₁) (Scheme.Hom.preimage_mono p h₂)
    cmp_res := pullbackUnitSections_naturality p F
    sepM := fun _ cov hcov hU x hx => eq_zero_of_cover F (fun V : {V : X.Opens // V ∈ cov} => V.1)
      (fun V => hcov V.1 V.2) (by rwa [← sSup_eq_iSup']) x fun V => hx V.1 V.2
    sepN := fun _ cov hcov hU y hy => eq_zero_of_cover ((Scheme.Modules.pullback p).obj F)
      (fun V : {V : X.Opens // V ∈ cov} => p ⁻¹ᵁ V.1)
      (fun V => Scheme.Hom.preimage_mono p (hcov V.1 V.2))
      (by
        rw [← Scheme.Hom.preimage_iSup, ← sSup_eq_iSup']
        exact Scheme.Hom.preimage_mono p hU) y fun V => hy V.1 V.2
    glueM := sheaf_glue_pair (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} _) }

/-- **Stacks 02KH.** Let `Y = X ×_S T` with `S` and `T` affine, `T ⟶ S` flat and `X` quasi-compact
and quasi-separated, and let `F` be a quasi-coherent module on `X`.  The homomorphism `Γ(T, ⊤) ⊗
Γ(F, ⊤) → Γ(p^* F, ⊤)` is an isomorphism. -/
theorem exists_linearEquiv_sections_baseChange
    (H : IsPullback p k iX q)
    [IsAffine S] [IsAffine T] [Flat q] [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] :
    letI := baseAlgebra q
    letI := baseModule iX F ⊤
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) ⊤
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) ⊤
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) ⊤
    ∃ e : Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(F, ⊤) ≃ₗ[Γ(T, ⊤)]
        Γ((Scheme.Modules.pullback p).obj F, ⊤), ∀ (b : Γ(T, ⊤)) (a : Γ(F, ⊤)),
      e (b ⊗ₜ[Γ(S, ⊤)] a) = b • pullbackSectionsHom p F ⊤ ⊤ (le_preimage_top p ⊤) a := by
  let algAB := baseAlgebra q
  have : Module.Flat Γ(S, ⊤) Γ(T, ⊤) :=
    Flat.flat_appLE q (isAffineOpen_top S) (isAffineOpen_top T) (le_preimage_top q ⊤)
  let modAF := fun U : X.Opens => baseModule iX F U
  let G := (Scheme.Modules.pullback p).obj F
  let modAG := fun U : X.Opens => baseModule (p ≫ iX) G (p ⁻¹ᵁ U)
  let modBG := fun U : X.Opens => baseModule k G (p ⁻¹ᵁ U)
  let towerG := fun U : X.Opens => baseTower H G (p ⁻¹ᵁ U)
  let c := sectionsComparison H F
  have haff {U : X.Opens} (hU : IsAffineOpen U) : Function.Bijective (c.baseChangeMap U) :=
    bijective_sectionsBaseChangeMap_of_isAffineOpen H F hU
  have hcpt (U : X.Opens) (hc : IsCompact (X := X) U) : Function.Injective (c.baseChangeMap U) := by
    obtain ⟨ι, _, V, hV, hVU, hUV⟩ := exists_finite_affine_cover hc
    exact c.injective_baseChangeMap_of_iSup U V hVU hUV fun i => (haff (hV i)).injective
  have htop : Function.Bijective (c.baseChangeMap ⊤) := by
    obtain ⟨ι, _, V, hV, hVU, hUV⟩ := exists_finite_affine_cover (U := (⊤ : X.Opens)) isCompact_univ
    refine c.bijective_baseChangeMap_of_iSup ⊤ V hVU hUV (fun i => haff (hV i)) fun i j => ?_
    exact hcpt _ (QuasiSeparatedSpace.inter_isCompact _ _ (V i).isOpen (hV i).isCompact
      (V j).isOpen (hV j).isCompact)
  refine ⟨LinearEquiv.ofBijective (c.baseChangeMap ⊤) htop, fun b a => ?_⟩
  change (c.cmp ⊤).liftBaseChange Γ(T, ⊤) (b ⊗ₜ[Γ(S, ⊤)] a) = _
  rw [pullbackSectionsHom_top]
  exact LinearMap.liftBaseChange_tmul _ _ _ _

end DCAG.AlgebraicGeometry.SectionsBaseChange

end
