/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineBaseChangeSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Affine
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.DeRhamCohomology.RegularSequence.ModuleMorphisms
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# The affine base change morphism on associated sheaves

For a commutative square of rings `R → A → A'`, `R → R' → A'`, the base change morphism
`g^*f_* ⟶ f'_*(g')^*` of the square of spectra, taken at the sheaf associated to an `A`-module, is
the sheaf associated to the base change map `M ⊗_R R' ⟶ M ⊗_A A'` of modules.

## Main results

* `AlgebraicGeometry.tilde_baseChange_comp`: this statement, for a map into an `A'`-module.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

variable {R A R' A' : CommRingCat.{u}} {a : R ⟶ A} {b : R ⟶ R'} {c : A ⟶ A'} {d : R' ⟶ A'}

/-- The composite `P~ ⟶ (M_R)~ ≅ (Spec a)_*M~` sends the section of `x` to the section of `p x`. -/
private theorem tildeMap_comp_pushforwardTilde_toOpen (a : R ⟶ A) {P : ModuleCat.{u} R}
    {M : ModuleCat.{u} A} (p : P ⟶ (ModuleCat.restrictScalars a.hom).obj M) (x : P) :
    ((tilde.functor R).map p ≫ (pushforwardTildeNatTrans R A a).app M).val.app
      (Opposite.op ⊤) (tilde.toOpen P ⊤ x) = tilde.toOpen M ⊤ (p.hom x) :=
  (congrArg (fun g ↦ ((pushforwardTildeNatTrans R A a).app M).val.app
    (Opposite.op ⊤) (g.hom x)) (tilde.toOpen_map_app p ⊤)).trans
      (pushforwardTildeNatTrans_app_toOpen R A a M (p.hom x))

/-- The isomorphism `(R' ⊗_R P)~ ≅ (Spec b)^*P~` sends the section of `1 ⊗ x` to the pullback of the
section of `x`. -/
private theorem pullbackTildeIso_inv_app_toOpen (b : R ⟶ R') (P : ModuleCat.{u} R) (x : P) :
    ((pullbackTildeIso R R' b).inv.app P).val.app (Opposite.op ⊤)
        (tilde.toOpen ((ModuleCat.extendScalars b.hom).obj P) ⊤ ((1 : R') ⊗ₜ[R, b.hom] x)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b)).unit.app
        (tilde P)).val.app (Opposite.op ⊤) (tilde.toOpen P ⊤ x) := by
  rw [← pullbackTildeIso_hom_app_unit_toOpen R R' b P x]
  exact congrArg (fun g ↦ (g.val.app (Opposite.op (⊤ : (Spec R').Opens))).hom
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b)).unit.app
      (tilde P)).val.app (Opposite.op ⊤) (tilde.toOpen P ⊤ x)))
    ((pullbackTildeIso R R' b).hom_inv_id_app P)

/-- The composite `(Spec c)^*M~ ≅ (A' ⊗_A M)~ ⟶ N~` through the sheaf map associated to `χ` sends
the pullback of the section of `m` to the section of `χ (1 ⊗ m)`. -/
private theorem pullbackTildeIso_comp_map_app_unit_toOpen (M : ModuleCat.{u} A)
    (N : ModuleCat.{u} A') (χ : (ModuleCat.extendScalars c.hom).obj M ⟶ N) (m : M) :
    ((pullbackTildeIso A A' c).hom.app M ≫ (tilde.functor A').map χ).val.app
      (Opposite.op ⊤) (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map c)).unit.app
        (tilde M)).val.app (Opposite.op ⊤) (tilde.toOpen M ⊤ m)) =
      tilde.toOpen N ⊤ (χ.hom ((1 : A') ⊗ₜ[A, c.hom] m)) :=
  (congrArg (fun z ↦ ((tilde.functor A').map χ).val.app (Opposite.op ⊤) z)
    (pullbackTildeIso_hom_app_unit_toOpen A A' c M m)).trans
      (congrArg (fun g ↦ g.hom ((1 : A') ⊗ₜ[A, c.hom] m)) (tilde.toOpen_map_app χ ⊤))

/-- Let `p : P ⟶ M` be linear over `R → A`, `χ : A' ⊗_A M ⟶ N` linear over `A'`, and `v : R' ⊗_R P ⟶
N` the `R'`-linear map with `v (1 ⊗ x) = χ (1 ⊗ p x)`. The composite `(Spec b)^*P~ ⟶ (Spec b)^*(Spec
a)_*M~ ⟶ (Spec d)_*(Spec c)^*M~ ⟶ (Spec d)_*N~` through the base change morphism is the sheaf map
associated to `v`. -/
theorem tilde_baseChange_comp (w : Spec.map c ≫ Spec.map a = Spec.map d ≫ Spec.map b)
    (P : ModuleCat.{u} R) (M : ModuleCat.{u} A) (N : ModuleCat.{u} A')
    (p : P ⟶ (ModuleCat.restrictScalars a.hom).obj M)
    (χ : (ModuleCat.extendScalars c.hom).obj M ⟶ N)
    (v : (ModuleCat.extendScalars b.hom).obj P ⟶ (ModuleCat.restrictScalars d.hom).obj N)
    (hv : ∀ x : P, v.hom ((1 : R') ⊗ₜ[R, b.hom] x) = χ.hom ((1 : A') ⊗ₜ[A, c.hom] p.hom x)) :
    (pullbackTildeIso R R' b).inv.app P ≫
        (Scheme.Modules.pullback (Spec.map b)).map
          ((tilde.functor R).map p ≫ (pushforwardTildeNatTrans R A a).app M) ≫
        (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w).app (tilde M) ≫
        (Scheme.Modules.pushforward (Spec.map d)).map
          ((pullbackTildeIso A A' c).hom.app M ≫ (tilde.functor A').map χ) =
      (tilde.functor R').map v ≫ (pushforwardTildeNatTrans R' A' d).app N := by
  refine DCAG.RegularSequence.tilde_hom_ext _ _ ?_
  refine (cancel_epi (tilde.toOpen _ ⊤)).mp ?_
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  refine Eq.trans ?_ ((tildeMap_comp_pushforwardTilde_toOpen d v ((1 : R') ⊗ₜ[R, b.hom] x)).trans
    (congrArg (fun z ↦ tilde.toOpen N ⊤ z) (hv x))).symm
  have hn := congrArg (fun g ↦ (g.val.app (Opposite.op (⊤ : (Spec R).Opens))).hom
      (tilde.toOpen P ⊤ x))
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b)).unit.naturality
      ((tilde.functor R).map p ≫ (pushforwardTildeNatTrans R A a).app M))
  have hbc := congrArg (fun g ↦ g.hom (tilde.toOpen M ⊤ (p.hom x)))
    (DCAG.AlgebraicGeometry.AffineBaseChange.app_top_unit_comp_baseChangeNatTrans w (tilde M))
  let G := (pullbackTildeIso A A' c).hom.app M ≫ (tilde.functor A').map χ
  let F := (tilde.functor R).map p ≫ (pushforwardTildeNatTrans R A a).app M
  let β := (DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w).app (tilde M)
  calc _ = ((Scheme.Modules.pushforward (Spec.map d)).map G).val.app (Opposite.op ⊤)
          (β.val.app (Opposite.op ⊤) (((Scheme.Modules.pullback (Spec.map b)).map F).val.app
            (Opposite.op ⊤) (((pullbackTildeIso R R' b).inv.app P).val.app (Opposite.op ⊤)
              (tilde.toOpen ((ModuleCat.extendScalars b.hom).obj P) ⊤
                ((1 : R') ⊗ₜ[R, b.hom] x))))) := rfl
    _ = ((Scheme.Modules.pushforward (Spec.map d)).map G).val.app (Opposite.op ⊤)
          (β.val.app (Opposite.op ⊤) (((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map b)).unit.app ((Scheme.Modules.pushforward (Spec.map a)).obj
              (tilde M))).val.app (Opposite.op ⊤) (F.val.app (Opposite.op ⊤)
                (tilde.toOpen P ⊤ x)))) := by
        rw [pullbackTildeIso_inv_app_toOpen]
        exact congrArg _ (congrArg _ hn.symm)
    _ = _ := by
        rw [tildeMap_comp_pushforwardTilde_toOpen]
        exact (congrArg _ hbc).trans (pullbackTildeIso_comp_map_app_unit_toOpen M N χ (p.hom x))

end AlgebraicGeometry
