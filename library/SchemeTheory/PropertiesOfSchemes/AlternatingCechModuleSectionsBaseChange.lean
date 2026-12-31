/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleSectionsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Base change of the sections of a quasi-coherent module

Let `g : X' ⟶ X` be a morphism of schemes and `F` a quasi-coherent module on `X`. If `W ⊆ X` and
`g ⁻¹ᵁ W` are affine, then `Γ(g^*F, g ⁻¹ᵁ W) = Γ(X', g ⁻¹ᵁ W) ⊗_{Γ(X, W)} Γ(F, W)`.

## Main definitions

* `DCAG.Cech.pullbackSections`, `DCAG.Cech.pullbackSectionsₗ`: the map `Γ(F, W) → Γ(g^*F, g ⁻¹ᵁ W)`,
  as a morphism of abelian groups and as a `Γ(X, W)`-linear map.

## Main results

* `DCAG.Cech.isBaseChange_pullbackSectionsₗ`: the statement above.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped ChangeOfRings TensorProduct

universe u

noncomputable section

namespace DCAG.Cech

/-! ### The map on sections -/

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (F : X.Modules)

/-- The map `Γ(F, W) ⟶ Γ(g^*F, g ⁻¹ᵁ W)` of the adjunction between pullback and pushforward. -/
def pullbackSections (W : X.Opens) :
    Γ(F, W) ⟶ Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app W

/-- The map `pullbackSections` commutes with restriction. -/
theorem map_comp_pullbackSections {V W : X.Opens} (h : V ≤ W) :
    F.presheaf.map (homOfLE h).op ≫ pullbackSections g F V =
      pullbackSections g F W ≫ ((Scheme.Modules.pullback g).obj F).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono g h)).op :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).mapPresheaf.naturality
    (homOfLE h).op

/-- The map `pullbackSections` commutes with restriction, on elements. -/
theorem pullbackSections_map {V W : X.Opens} (h : V ≤ W) (s : Γ(F, W)) :
    pullbackSections g F V (F.presheaf.map (homOfLE h).op s) =
      ((Scheme.Modules.pullback g).obj F).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono g h)).op (pullbackSections g F W s) :=
  congr($(map_comp_pullbackSections g F h) s)

/-- The map `pullbackSections` is semilinear along `g.app W`. -/
theorem pullbackSections_smul (W : X.Opens) (r : Γ(X, W)) (s : Γ(F, W)) :
    pullbackSections g F W (r • s) = g.app W r • pullbackSections g F W s :=
  Scheme.Modules.Hom.app_smul _ r s

/-! ### Linearity -/

/-- `Γ(X', g ⁻¹ᵁ W)` as an algebra over `Γ(X, W)`. -/
@[instance_reducible]
def algebraPullbackSections (W : X.Opens) : Algebra Γ(X, W) Γ(X', g ⁻¹ᵁ W) :=
  (g.app W).hom.toAlgebra

/-- The sections of the pullback over `g ⁻¹ᵁ W` as a module over `Γ(X, W)`. -/
@[instance_reducible]
def modulePullbackSections (W : X.Opens) :
    Module Γ(X, W) Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
  Module.compHom _ (g.app W).hom

/-- The actions of `Γ(X, W)` and `Γ(X', g ⁻¹ᵁ W)` on the sections of the pullback form a scalar
tower. -/
theorem isScalarTowerPullbackSections (W : X.Opens) :
    letI := algebraPullbackSections g W
    letI := modulePullbackSections g F W
    IsScalarTower Γ(X, W) Γ(X', g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
  let := algebraPullbackSections g W
  let := modulePullbackSections g F W
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The map `pullbackSections`, as a `Γ(X, W)`-linear map. -/
def pullbackSectionsₗ (W : X.Opens) :
    letI := modulePullbackSections g F W
    Γ(F, W) →ₗ[Γ(X, W)] Γ((Scheme.Modules.pullback g).obj F, g ⁻¹ᵁ W) :=
  letI := modulePullbackSections g F W
  { toFun := pullbackSections g F W
    map_add' := map_add _
    map_smul' := pullbackSections_smul g F W }

/-! ### The map to the sections over a smaller open -/

/-- The map `Γ(N, U) → Γ(h^*N, V)` for `V ⊆ h ⁻¹ᵁ U`. -/
private def can {A B : Scheme.{u}} (h : A ⟶ B) (N : B.Modules) (U : B.Opens) (V : A.Opens)
    (hV : V ≤ h ⁻¹ᵁ U) (m : Γ(N, U)) : Γ((Scheme.Modules.pullback h).obj N, V) :=
  ((Scheme.Modules.pullback h).obj N).presheaf.map (homOfLE hV).op
    (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app N).app U m)

/-- The map `can`, as a morphism of abelian groups. -/
private def canHom {A B : Scheme.{u}} (h : A ⟶ B) (N : B.Modules) (U : B.Opens) (V : A.Opens)
    (hV : V ≤ h ⁻¹ᵁ U) : Γ(N, U) ⟶ Γ((Scheme.Modules.pullback h).obj N, V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app N).app U ≫
    ((Scheme.Modules.pullback h).obj N).presheaf.map (homOfLE hV).op

private theorem can_add {A B : Scheme.{u}} (h : A ⟶ B) (N : B.Modules) (U : B.Opens)
    (V : A.Opens) (hV : V ≤ h ⁻¹ᵁ U) (m m' : Γ(N, U)) :
    can h N U V hV (m + m') = can h N U V hV m + can h N U V hV m' :=
  map_add (ConcreteCategory.hom (canHom h N U V hV)) m m'

private theorem can_smul {A B : Scheme.{u}} (h : A ⟶ B) (N : B.Modules) (U : B.Opens)
    (V : A.Opens) (hV : V ≤ h ⁻¹ᵁ U) (r : Γ(B, U)) (m : Γ(N, U)) :
    can h N U V hV (r • m) = h.appLE U V hV r • can h N U V hV m := by
  rw [can, show ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app N).app U (r • m) = _ from
    pullbackSections_smul h N U r m]
  exact Scheme.Modules.map_smul _ (homOfLE hV) (h.app U r) _

private theorem can_self {A B : Scheme.{u}} (h : A ⟶ B) (N : B.Modules) (U : B.Opens)
    (hV : h ⁻¹ᵁ U ≤ h ⁻¹ᵁ U) (m : Γ(N, U)) :
    can h N U (h ⁻¹ᵁ U) hV m =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app N).app U m := by
  have h1 : ((Scheme.Modules.pullback h).obj N).presheaf.map (homOfLE hV).op = 𝟙 _ := by
    rw [show homOfLE hV = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  exact congr($h1 _)

/-- The units of the pullback--pushforward adjunctions compose, along the identification
`Scheme.Modules.pullbackComp`. -/
private theorem unitComp {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (N : C.Modules)
    (U : C.Opens) (m : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp p q).hom.app N).app ((p ≫ q) ⁻¹ᵁ U)
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
          ((Scheme.Modules.pullback q).obj N)).app (q ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N).app U m)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app N).app U m := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction q).comp
      (Scheme.Modules.pullbackPushforwardAdjunction p))
    (Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q))
    (Scheme.Modules.pullbackComp p q).inv N
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have key : ((Scheme.Modules.pullbackComp p q).inv.app N).app ((p ≫ q) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app N).app U m) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
          ((Scheme.Modules.pullback q).obj N)).app (q ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N).app U m) :=
    (congr($(congrArg (fun t ↦ Scheme.Modules.Hom.app t U) h) m)).symm
  have hid : ((Scheme.Modules.pullbackComp p q).inv.app N).app ((p ≫ q) ⁻¹ᵁ U) ≫
      ((Scheme.Modules.pullbackComp p q).hom.app N).app ((p ≫ q) ⁻¹ᵁ U) = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app]
  rw [← key]
  exact congr($hid _)

private theorem can_comp_aux {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (N : C.Modules)
    (U : C.Opens) (V : B.Opens) (hV : V ≤ q ⁻¹ᵁ U) (T : A.Opens) (hT : T ≤ p ⁻¹ᵁ V)
    (hPQ : T ≤ (p ≫ q) ⁻¹ᵁ U) (z : Γ((Scheme.Modules.pullback q).obj N, q ⁻¹ᵁ U)) :
    ((Scheme.Modules.pullbackComp p q).hom.app N).app T
        (can p ((Scheme.Modules.pullback q).obj N) V T hT
          (((Scheme.Modules.pullback q).obj N).presheaf.map (homOfLE hV).op z)) =
      ((Scheme.Modules.pullback (p ≫ q)).obj N).presheaf.map (homOfLE hPQ).op
        (((Scheme.Modules.pullbackComp p q).hom.app N).app ((p ≫ q) ⁻¹ᵁ U)
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj N)).app (q ⁻¹ᵁ U)) z)) := by
  have hA := pullbackSections_map p ((Scheme.Modules.pullback q).obj N) hV z
  have hB : ∀ y : Γ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N),
        p ⁻¹ᵁ (q ⁻¹ᵁ U)),
      ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N)).presheaf.map
          (homOfLE hT).op
        (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N)).presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono p hV)).op y) =
      ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N)).presheaf.map
        (homOfLE hPQ).op y := fun y ↦
    (CategoryTheory.Functor.map_comp_apply _ _ _ y).symm
  exact (congrArg (((Scheme.Modules.pullbackComp p q).hom.app N).app T)
      ((congrArg _ hA).trans (hB _))).trans
    congr($(((Scheme.Modules.pullbackComp p q).hom.app N).mapPresheaf.naturality
      (homOfLE hPQ).op) _)

/-- The canonical maps on sections compose, along the identification
`Scheme.Modules.pullbackComp`. -/
private theorem can_comp {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (N : C.Modules)
    (U : C.Opens) (V : B.Opens) (hV : V ≤ q ⁻¹ᵁ U) (T : A.Opens) (hT : T ≤ p ⁻¹ᵁ V)
    (hPQ : T ≤ (p ≫ q) ⁻¹ᵁ U) (m : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp p q).hom.app N).app T
        (can p ((Scheme.Modules.pullback q).obj N) V T hT (can q N U V hV m)) =
      can (p ≫ q) N U T hPQ m :=
  (can_comp_aux p q N U V hV T hT hPQ
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N).app U m)).trans
    (congrArg (fun y ↦ ((Scheme.Modules.pullback (p ≫ q)).obj N).presheaf.map (homOfLE hPQ).op y)
      (unitComp p q N U m))

/-- The canonical maps on sections along equal morphisms agree, along the identification
`Scheme.Modules.pullbackCongr`. -/
private theorem can_congr {A C : Scheme.{u}} {h₁ h₂ : A ⟶ C} (hf : h₁ = h₂) (N : C.Modules)
    (U : C.Opens) (T : A.Opens) (hT₁ : T ≤ h₁ ⁻¹ᵁ U) (hT₂ : T ≤ h₂ ⁻¹ᵁ U) (m : Γ(N, U)) :
    ((Scheme.Modules.pullbackCongr hf).hom.app N).app T (can h₁ N U T hT₁ m) =
      can h₂ N U T hT₂ m := by
  subst hf
  rw [show hT₂ = hT₁ from Subsingleton.elim _ _]
  simp [Scheme.Modules.pullbackCongr, can]

private theorem appLE_fromSpec {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U)
    (V : (Spec Γ(Y, U)).Opens) (hV : V ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U V hV =
      (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ (Spec Γ(Y, U)).presheaf.map (Opens.leTop V).op := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← op_comp,
    show homOfLE hV ≫ eqToHom hU.fromSpec_preimage_self = Opens.leTop V from
      Subsingleton.elim _ _]

/-- Over an affine open, the canonical map on sections along `IsAffineOpen.fromSpec` is linear
over the ring of sections. -/
private theorem can_fromSpec_smul {Y : Scheme.{u}} (N : Y.Modules) {U : Y.Opens}
    (hU : IsAffineOpen U) (V : (Spec Γ(Y, U)).Opens) (hV : V ≤ hU.fromSpec ⁻¹ᵁ U)
    (r : Γ(Y, U)) (m : Γ(N, U)) :
    can hU.fromSpec N U V hV (r • m) = r • can hU.fromSpec N U V hV m := by
  rw [can_smul, Scheme.Modules.smul_Spec_def]
  exact congrArg (· • can hU.fromSpec N U V hV m) congr($(appLE_fromSpec hU V hV) r)

/-- The unit of the restriction adjunction and the unit of the pullback--pushforward adjunction
agree, along `Scheme.Modules.restrictFunctorIsoPullback`. -/
private theorem restrict_unit {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f]
    (N : Z.Modules) (U : Z.Opens) (m : Γ(N, U)) :
    (((Scheme.Modules.restrictFunctorIsoPullback f).hom.app N).app (f ⁻¹ᵁ U))
        (N.presheaf.map (homOfLE (f.image_preimage_le U)).op m) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U m := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) N
  exact congr($(congrArg (fun t ↦ Scheme.Modules.Hom.app t U) h) m)

/-- Restriction of sections along `V ≤ V'` is bijective when also `V' ≤ V`. -/
private theorem bijective_map_homOfLE {Y : Scheme.{u}} (N : Y.Modules) {V V' : Y.Opens}
    (h : V ≤ V') (h' : V' ≤ V) : Function.Bijective (N.presheaf.map (homOfLE h).op) := by
  rw [show homOfLE h = eqToHom (le_antisymm h h') from Subsingleton.elim _ _]
  exact ConcreteCategory.bijective_of_isIso _

/-- Over an affine open `U`, the canonical map on sections along `IsAffineOpen.fromSpec`
identifies `Γ(N, U)` with the global sections of the pullback. -/
private theorem can_fromSpec_bijective {Y : Scheme.{u}} (N : Y.Modules) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : (⊤ : (Spec Γ(Y, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    Function.Bijective (can hU.fromSpec N U ⊤ hV) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have himg : hU.fromSpec ''ᵁ (hU.fromSpec ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_idem]
  have h1 : Function.Bijective
      (N.presheaf.map (homOfLE (hU.fromSpec.image_preimage_le U)).op) :=
    bijective_map_homOfLE N _ himg.ge
  have h2 : Function.Bijective
      (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app N).app
        (hU.fromSpec ⁻¹ᵁ U)) := ConcreteCategory.bijective_of_isIso _
  have h3 : Function.Bijective
      (((Scheme.Modules.pullback hU.fromSpec).obj N).presheaf.map (homOfLE hV).op) :=
    bijective_map_homOfLE _ hV hU.fromSpec_preimage_self.le
  have hcomp : ∀ m : Γ(N, U), can hU.fromSpec N U ⊤ hV m =
      ((Scheme.Modules.pullback hU.fromSpec).obj N).presheaf.map (homOfLE hV).op
        ((((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app N).app
          (hU.fromSpec ⁻¹ᵁ U))
          (N.presheaf.map (homOfLE (hU.fromSpec.image_preimage_le U)).op m)) := by
    intro m
    rw [restrict_unit, can]
  rw [show (can hU.fromSpec N U ⊤ hV) = _ from funext hcomp]
  exact h3.comp (h2.comp h1)

/-- Over an affine open `U`, the canonical map on sections along `IsAffineOpen.fromSpec` as a
linear equivalence over the ring of sections. -/
private def canFromSpecₗ {Y : Scheme.{u}} (N : Y.Modules) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : (⊤ : (Spec Γ(Y, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    Γ(N, U) ≃ₗ[Γ(Y, U)] Γ((Scheme.Modules.pullback hU.fromSpec).obj N, ⊤) :=
  LinearEquiv.ofBijective
    { toFun := can hU.fromSpec N U ⊤ hV
      map_add' := can_add hU.fromSpec N U ⊤ hV
      map_smul' := can_fromSpec_smul N hU ⊤ hV }
    (can_fromSpec_bijective N hU hV)

/-! ### The main theorem -/

/-- For a quasi-coherent module `G` on `Spec R` and `f : R ⟶ S`, the global sections of the pullback
of `G` to `Spec S` are, by the canonical map, the base change of those of `G`. -/
private theorem exists_isBaseChange_can {R S : CommRingCat.{u}} (f : R ⟶ S)
    (G : (Spec R).Modules) [G.IsQuasicoherent] :
    letI := f.hom.toAlgebra
    letI : Module R Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤) := Module.compHom _ f.hom
    haveI : IsScalarTower R S Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    ∃ b : Γ(G, ⊤) →ₗ[R] Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤),
      (∀ y, b y = can (Spec.map f) G ⊤ ⊤ le_top y) ∧ IsBaseChange S b := by
  let := f.hom.toAlgebra
  let : Module R Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤) := Module.compHom _ f.hom
  have : IsScalarTower R S Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : (S ⊗[R] Γ(G, ⊤)) ≃ₗ[S] Γ((Scheme.Modules.pullback (Spec.map f)).obj G, ⊤) :=
    (quasicoherentPullbackSectionsIso R S f G).toLinearEquiv
  exact ⟨(e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S Γ(G, ⊤) 1),
    fun y ↦ (quasicoherentPullbackSectionsIso_hom_one_tmul R S f G y).trans
      (can_self (Spec.map f) G ⊤ le_top y).symm,
    IsBaseChange.of_equiv e fun _ ↦ rfl⟩

/-- The inverse of an isomorphism of modules is inverse to it on sections. -/
private lemma inv_app_hom_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (x : Γ(M, U)) : e.inv.app U (e.hom.app U x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
  simp

/-- For a commutative square `p ≫ q = p' ≫ g`, the canonical maps on sections along the two
composites agree, along the identifications of the pullbacks. -/
private theorem can_square {A B X X' : Scheme.{u}} {p : A ⟶ B} {q : B ⟶ X} {p' : A ⟶ X'}
    {g : X' ⟶ X} (hsq : p ≫ q = p' ≫ g) (F : X.Modules) {W : X.Opens}
    (hq : ⊤ ≤ q ⁻¹ᵁ W) (hp : ⊤ ≤ p' ⁻¹ᵁ (g ⁻¹ᵁ W)) (m : Γ(F, W)) :
    ((Scheme.Modules.pullbackComp p' g).hom.app F).app ⊤
        (can p' ((Scheme.Modules.pullback g).obj F) (g ⁻¹ᵁ W) ⊤ hp (pullbackSections g F W m)) =
      ((Scheme.Modules.pullbackCongr hsq).hom.app F).app ⊤
        (((Scheme.Modules.pullbackComp p q).hom.app F).app ⊤
          (can p ((Scheme.Modules.pullback q).obj F) ⊤ ⊤ le_top (can q F W ⊤ hq m))) := by
  rw [show pullbackSections g F W m = can g F W (g ⁻¹ᵁ W) le_rfl m from
    (can_self g F W le_rfl m).symm]
  refine (can_comp p' g F W (g ⁻¹ᵁ W) le_rfl ⊤ hp hp m).trans ?_
  rw [can_comp p q F W ⊤ hq ⊤ le_top (Scheme.Hom.preimage_mono p hq) m]
  exact (can_congr hsq F W ⊤ _ hp m).symm

/-- The sections of the pullback of a quasi-coherent module over an affine open with affine preimage
are the base change of the sections. -/
theorem isBaseChange_pullbackSectionsₗ [F.IsQuasicoherent] {W : X.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen (g ⁻¹ᵁ W)) :
    letI := algebraPullbackSections g W
    letI := modulePullbackSections g F W
    letI := isScalarTowerPullbackSections g F W
    IsBaseChange Γ(X', g ⁻¹ᵁ W) (pullbackSectionsₗ g F W) := by
  let _ := algebraPullbackSections g W
  let _ := modulePullbackSections g F W
  let _ := isScalarTowerPullbackSections g F W
  have hsq : Spec.map (g.app W) ≫ hW.fromSpec = hW'.fromSpec ≫ g := by
    simpa only [Scheme.Hom.appLE_eq_app] using IsAffineOpen.SpecMap_appLE_fromSpec g hW hW' le_rfl
  let a := canFromSpecₗ F hW hW.fromSpec_preimage_self.ge
  let c := canFromSpecₗ ((Scheme.Modules.pullback g).obj F) hW' hW'.fromSpec_preimage_self.ge
  let G := (Scheme.Modules.pullback hW.fromSpec).obj F
  let _ : Module Γ(X, W) Γ((Scheme.Modules.pullback (Spec.map (g.app W))).obj G, ⊤) :=
    Module.compHom _ (g.app W).hom
  let _ : IsScalarTower Γ(X, W) Γ(X', g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback
      (Spec.map (g.app W))).obj G, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨b, hb, hbc⟩ := exists_isBaseChange_can (g.app W) G
  let k : Γ((Scheme.Modules.pullback (Spec.map (g.app W))).obj G, ⊤) ≃ₗ[Γ(X', g ⁻¹ᵁ W)]
      Γ((Scheme.Modules.pullback hW'.fromSpec).obj ((Scheme.Modules.pullback g).obj F), ⊤) :=
    (moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.pullbackComp (Spec.map (g.app W)) hW.fromSpec).app F ≪≫
        (Scheme.Modules.pullbackCongr hsq).app F ≪≫
        ((Scheme.Modules.pullbackComp hW'.fromSpec g).app F).symm)).toLinearEquiv
  refine (IsBaseChange.iff_of_equiv_comm a.symm (k.trans c.symm)
    (LinearMap.ext <| a.surjective.forall.mpr fun m ↦ ?_)).mp hbc
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, a.symm_apply_apply]
  refine ((LinearEquiv.symm_apply_eq c).mpr ?_).symm
  rw [hb]
  exact (congrArg (((Scheme.Modules.pullbackComp hW'.fromSpec g).inv.app F).app ⊤)
    (can_square hsq F _ _ m)).symm.trans
    (inv_app_hom_app ((Scheme.Modules.pullbackComp hW'.fromSpec g).app F) ⊤ _)

end DCAG.Cech

end
