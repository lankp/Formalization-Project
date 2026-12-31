/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme

/-!
# The map of relative differentials on stalks

For a commutative square of schemes with edges `r : W ⟶ X`, `p : X ⟶ S`, `s : W ⟶ Y` and `g : Y ⟶
S`, the map `r^* Ω_{X/S} ⟶ Ω_{W/Y}` is on the stalk at `x` the map `𝒪_{W,x} ⊗ Ω[𝒪_{X,r x}⁄𝒪_{S,p r
x}] ⟶ Ω[𝒪_{W,x}⁄𝒪_{Y,s x}]`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_stalk`: if this map is an
  isomorphism for every `x`, then `r^* Ω_{X/S} ⟶ Ω_{W/Y}` is one.

## References

* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.RelativeDifferentialStalk DCAG.RelativeDifferentialStalkMap
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `eA : M ≃ Ω[A⁄R]`, `eC : N ≃ Ω[C⁄B]` and `e : P ≃ C ⊗[A] M` be linear, and let `φ : P ⟶ N`
be `C`-linear with `φ (1 ⊗ d a) = d a` under these identifications. If `1 ⊗ d a ↦ d a` defines an
isomorphism `C ⊗[A] Ω[A⁄R] ≃ Ω[C⁄B]`, then `φ` is bijective. -/
private theorem bijective_of_tmul_D {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra A C] [Algebra B C] {M N P : Type u} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module A M] [Module C N] [Module C P]
    (eA : M ≃ₗ[A] Ω[A⁄R]) (eC : N ≃ₗ[C] Ω[C⁄B]) (e : P ≃ₗ[C] C ⊗[A] M) (φ : P →ₗ[C] N)
    (E : C ⊗[A] Ω[A⁄R] ≃ₗ[C] Ω[C⁄B])
    (hE : ∀ a : A, E ((1 : C) ⊗ₜ[A] KaehlerDifferential.D R A a) =
      KaehlerDifferential.D B C (algebraMap A C a))
    (h : ∀ a : A, eC (φ (e.symm (1 ⊗ₜ[A] eA.symm (KaehlerDifferential.D R A a)))) =
      KaehlerDifferential.D B C (algebraMap A C a)) : Function.Bijective φ := by
  have key : (eC.toLinearMap ∘ₗ φ ∘ₗ e.symm.toLinearMap ∘ₗ
      (eA.symm.toLinearMap.baseChange C)) = E.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    exact LinearMap.ext_on (KaehlerDifferential.span_range_derivation R A)
      (Set.forall_mem_range.2 fun a ↦ (h a).trans (hE a).symm)
  have h2 : ⇑φ = eC.symm ∘ E ∘ (eA.baseChange A C _ _) ∘ e := by
    funext z
    refine (LinearEquiv.eq_symm_apply eC).2 ?_
    refine Eq.trans ?_ (LinearMap.congr_fun key _)
    have h3 : (eA.symm.toLinearMap.baseChange C) ((eA.baseChange A C _ _) (e z)) = e z :=
      (eA.baseChange A C _ _).symm_apply_apply (e z)
    simp [h3]
  rw [h2]
  exact eC.symm.bijective.comp (E.bijective.comp ((eA.baseChange A C _ _).bijective.comp
    e.bijective))

/-- The isomorphism of the stalk of `Ω_{X/S}` at `y` with `Ω[𝒪_{X,y}⁄𝒪_{S,p y}]` takes the germ of
`d v` to `d` of the germ of `v`. -/
private theorem relativeDifferentialsStalkKaehlerEquiv_symm_D_germ {X S : Scheme.{u}}
    (p : X ⟶ S) (y : X) [DecidableEq (OrderDual (OpenNhds y))] (U : X.Opens) (hyU : y ∈ U)
    (v : Γ(X, U)) :
    letI := algebraStalkMap p y
    (relativeDifferentialsStalkKaehlerEquiv p y).symm (KaehlerDifferential.D
        (ToType (S.presheaf.stalk (p.base y))) _ (X.sheaf.presheaf.germ U y hyU v)) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (relativeDifferentials p).val.presheaf U y hyU
        ((universalRelativeDerivation p).d v) :=
  (LinearEquiv.symm_apply_eq _).2
    (relativeDifferentialsStalkKaehlerEquiv_germ_d p y (OrderDual.toDual ⟨U, hyU⟩) v).symm

/-- On the stalk at `x`, the map `r^* Ω_{X/S} ⟶ Ω_{W/Y}` takes the pullback of the germ of `d v` to
the germ of `d (r^♯ v)`. -/
private theorem stalkLinearMapOfHom_relativeDifferentialsMap_germ {W X Y S : Scheme.{u}}
    (r : W ⟶ X) (p : X ⟶ S) (s : W ⟶ Y) (g : Y ⟶ S) (hcomm : r ≫ p = s ≫ g) (x : W)
    (U : X.Opens) (hxU : r x ∈ U) (v : Γ(X, U)) :
    DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom W.sheaf.presheaf x
        (relativeDifferentialsMap r p s g hcomm).val
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          ((Scheme.Modules.pullback r).obj (relativeDifferentials p)).val.presheaf
          (r ⁻¹ᵁ U) x hxU (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
            (relativeDifferentials p)).val.app (op U) ((universalRelativeDerivation p).d v))) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (relativeDifferentials s).val.presheaf
        (r ⁻¹ᵁ U) x hxU ((universalRelativeDerivation s).d ((r.app U).hom v)) := by
  have h := relativeDifferentialsMap_app_d (f := r) (p := p) (p' := s) g hcomm U v
  rw [Adjunction.homEquiv_unit] at h
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (r ⁻¹ᵁ U) x hxU
    ((PresheafOfModules.toPresheaf W.ringCatSheaf.obj).map
      (relativeDifferentialsMap r p s g hcomm).val) _).trans
    (congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      (relativeDifferentials s).val.presheaf (r ⁻¹ᵁ U) x hxU) h)

/-- The stalk of `r^* Ω_{X/S}` at `x` is `𝒪_{W,x} ⊗ (Ω_{X/S})_{r x}`, and `r^* Ω_{X/S} ⟶ Ω_{W/Y}`
takes `1 ⊗ d v` to `d (r^♯ v)`. -/
private theorem exists_stalkLinearEquiv_relativeDifferentialsMap {W X Y S : Scheme.{u}}
    (r : W ⟶ X) (p : X ⟶ S) (s : W ⟶ Y) (g : Y ⟶ S) (hcomm : r ≫ p = s ≫ g) (x : W) :
    let P : _root_.PresheafOfModules (W.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      ((Scheme.Modules.pullback r).obj (relativeDifferentials p)).val
    let Q : _root_.PresheafOfModules (X.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (relativeDifferentials p).val
    letI : Algebra (ToType (X.sheaf.presheaf.stalk (r.base x)))
      (ToType (W.sheaf.presheaf.stalk x)) := (r.stalkMap x).hom.toAlgebra
    ∃ e : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x)
        ≃ₗ[ToType (W.sheaf.presheaf.stalk x)] ToType (W.sheaf.presheaf.stalk x)
          ⊗[ToType (X.sheaf.presheaf.stalk (r.base x))]
            ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Q.presheaf (r.base x)),
      ∀ (U : X.Opens) (hxU : r.base x ∈ U) (v : Γ(X, U)),
        DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom W.sheaf.presheaf x
          (relativeDifferentialsMap r p s g hcomm).val (e.symm (1 ⊗ₜ
            TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Q.presheaf U (r.base x) hxU
              ((universalRelativeDerivation p).d v))) =
          TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (relativeDifferentials s).val.presheaf
            (r ⁻¹ᵁ U) x hxU ((universalRelativeDerivation s).d ((r.app U).hom v)) := by
  intro P Q
  obtain ⟨e, he⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    r.toLRSHom.toShHom (relativeDifferentials p) x
  exact ⟨e, fun U hxU v ↦ (congrArg _ ((LinearEquiv.symm_apply_eq _).2
    (he U hxU ((universalRelativeDerivation p).d v)).symm)).trans
      (stalkLinearMapOfHom_relativeDifferentialsMap_germ r p s g hcomm x U hxU v)⟩

/-- Let `r ≫ p = s ≫ g` be a commutative square of schemes. If for every point `x` of `W` the map `1
⊗ d a ↦ d (r^♯ a)` defines an isomorphism `𝒪_{W,x} ⊗ Ω[𝒪_{X,r x}⁄𝒪_{S,p r x}] ≃ Ω[𝒪_{W,x}⁄𝒪_{Y,s
x}]`, then `r^* Ω_{X/S} ⟶ Ω_{W/Y}` is an isomorphism. -/
theorem isIso_relativeDifferentialsMap_of_stalk {W X Y S : Scheme.{u}}
    (r : W ⟶ X) (p : X ⟶ S) (s : W ⟶ Y) (g : Y ⟶ S) (hcomm : r ≫ p = s ≫ g)
    (H : ∀ x : W,
      let R : Type u := ToType (S.presheaf.stalk (p.base (r.base x)))
      let A : Type u := ToType (X.presheaf.stalk (r.base x))
      let B : Type u := ToType (Y.presheaf.stalk (s.base x))
      let C : Type u := ToType (W.presheaf.stalk x)
      letI : Algebra R A := (p.stalkMap (r.base x)).hom.toAlgebra
      letI : Algebra A C := (r.stalkMap x).hom.toAlgebra
      letI : Algebra B C := (s.stalkMap x).hom.toAlgebra
      ∃ E : C ⊗[A] Ω[A⁄R] ≃ₗ[C] Ω[C⁄B],
        ∀ a : A, E ((1 : C) ⊗ₜ[A] KaehlerDifferential.D R A a) =
          KaehlerDifferential.D B C (algebraMap A C a)) :
    IsIso (relativeDifferentialsMap r p s g hcomm) := by
  classical
  refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap _).2 fun x ↦ ?_
  let : Algebra (ToType (S.presheaf.stalk (p.base (r.base x))))
    (ToType (X.sheaf.presheaf.stalk (r.base x))) := algebraStalkMap p (r.base x)
  let : Algebra (ToType (X.sheaf.presheaf.stalk (r.base x)))
    (ToType (W.sheaf.presheaf.stalk x)) := (r.stalkMap x).hom.toAlgebra
  let : Algebra (ToType (Y.presheaf.stalk (s.base x)))
    (ToType (W.sheaf.presheaf.stalk x)) := algebraStalkMap s x
  obtain ⟨e, he⟩ := exists_stalkLinearEquiv_relativeDifferentialsMap r p s g hcomm x
  obtain ⟨E, hE⟩ := H x
  let P : _root_.PresheafOfModules (W.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    ((Scheme.Modules.pullback r).obj (relativeDifferentials p)).val
  let e' : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x)
      ≃ₗ[ToType (W.sheaf.presheaf.stalk x)] ToType (W.sheaf.presheaf.stalk x)
        ⊗[ToType (X.sheaf.presheaf.stalk (r.base x))] ToType (TopCat.Presheaf.stalk
          (C := AddCommGrpCat.{u}) (relativeDifferentials p).val.presheaf (r.base x)) := e
  refine bijective_of_tmul_D (relativeDifferentialsStalkKaehlerEquiv p (r.base x))
    (relativeDifferentialsStalkKaehlerEquiv s x) e'
    (DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom W.sheaf.presheaf x
      (relativeDifferentialsMap r p s g hcomm).val) E hE fun a ↦ ?_
  obtain ⟨U, hxU, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.sheaf.presheaf a
  rw [relativeDifferentialsStalkKaehlerEquiv_symm_D_germ p (r.base x) U hxU v]
  exact (congrArg _ (he U hxU v)).trans <| (relativeDifferentialsStalkKaehlerEquiv_germ_d s x
    (OrderDual.toDual ⟨r ⁻¹ᵁ U, hxU⟩) ((r.app U).hom v)).trans
      (congrArg _ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (r.germ_stalkMap U x hxU))
        v).symm)

end AlgebraicGeometry.Scheme.Hom
