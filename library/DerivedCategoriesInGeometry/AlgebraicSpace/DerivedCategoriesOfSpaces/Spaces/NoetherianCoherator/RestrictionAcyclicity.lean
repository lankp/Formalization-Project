/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/RestrictionAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianCoherator.HigherDirectImageBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.DerivedCategories.Spaces.NoetherianCoherator.LerayAcyclicity
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Geometry

/-!
# Vanishing of the higher direct images of restrictions of a module

Let `M` be a quasi-coherent module on an algebraic space `U`. Suppose that for affine `V` étale over
`U` and quasi-compact open `k : P ⟶ V`, the map `M|_V ⟶ k_*(M|_P)` is an epimorphism after every
direct image to an affine algebraic space. Then the higher direct images of the restrictions of `M`
to affine algebraic spaces vanish. The proof is an induction over elementary distinguished squares.

## Main definitions

* `AlgebraicGeometry.Space.RestrictionUnitPushforwardEpi`: the condition on `M`.
* `AlgebraicGeometry.Space.RestrictionHigherDirectImagesVanish`: the vanishing for the restriction
  to one algebraic space.

## Main results

* `isZero_rightDerived_restriction_of_restrictionUnitPushforwardEpi`: the theorem, for quasi-compact
  quasi-separated algebraic spaces étale over `U`.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  isGrothendieckAbelian_modules

attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The condition on a module `M` on `U` that for every affine `V` étale over `U`, every
quasi-compact open subspace `k : P ⟶ V` and every morphism `b` from `V` to an affine algebraic
space, `b_*` maps `M|_V ⟶ k_*(M|_P)` to an epimorphism. -/
def RestrictionUnitPushforwardEpi {U : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS U.1 U.2) : Prop :=
  ∀ (V P T : AlgebraicSpaces B S hS) (e : V ⟶ U) (he : IsEtale B S hS e.hom) (k : P ⟶ V)
    (hk : IsEtale B S hS k.hom) (b : V ⟶ T), IsAffineSpace B S hS V.1 →
    IsOpenImmersion B S hS k.hom → IsQuasiCompactSpace B S hS P.1 → IsAffineSpace B S hS T.1 →
    Epi ((modulePushforward B S hS b).map ((etaleModulePullbackAdjunction B S hS k hk).unit.app
      ((etaleModulePullback.{u, u} B S hS e he).obj M)))

/-- The condition that a direct image maps the unit of a module to an epimorphism is invariant under
isomorphisms of the module. -/
theorem epi_modulePushforward_map_unit_of_iso {V P T : AlgebraicSpaces B S hS} (k : P ⟶ V)
    (hk : IsEtale B S hS k.hom) (b : V ⟶ T) {N N' : Modules.{u, u} B S hS V.1 V.2} (φ : N ≅ N')
    (h : Epi ((modulePushforward B S hS b).map
      ((etaleModulePullbackAdjunction B S hS k hk).unit.app N))) :
    Epi ((modulePushforward B S hS b).map
      ((etaleModulePullbackAdjunction B S hS k hk).unit.app N')) := by
  have hn := (etaleModulePullbackAdjunction B S hS k hk).unit.naturality φ.hom
  have e : (etaleModulePullbackAdjunction B S hS k hk).unit.app N' =
      φ.inv ≫ (etaleModulePullbackAdjunction B S hS k hk).unit.app N ≫
        (etaleModulePullback.{u, u} B S hS k hk ⋙ modulePushforward B S hS k).map φ.hom := by
    rw [← hn]
    simp
  rw [e, Functor.map_comp, Functor.map_comp]
  exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' h (IsIso.epi_of_iso _))

/-- The higher direct images along `Y ⟶ T` of the restriction of `M` along an étale `Y ⟶ U` vanish.
-/
abbrev RestrictionHigherDirectImagesVanish {Y U T : AlgebraicSpaces B S hS} (e : Y ⟶ U)
    (he : IsEtale B S hS e.hom) (h : Y ⟶ T) (M : Modules.{u, u} B S hS U.1 U.2) : Prop :=
  ∀ p : ℕ, IsZero (((modulePushforward B S hS h).rightDerived (p + 1)).obj
    ((etaleModulePullback.{u, u} B S hS e he).obj M))

/-- The condition `RestrictionHigherDirectImagesVanish` for all morphisms from an algebraic space
`W` that is étale over `U`. -/
abbrev RestrictionHigherDirectImagesVanishOn {X U T : AlgebraicSpaces B S hS} (i : X ⟶ U)
    (hi : IsEtale B S hS i.hom) (h : X ⟶ T) (M : Modules.{u, u} B S hS U.1 U.2)
    (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : Y ⟶ X.1) : Prop :=
  ∀ (hY : IsAlgebraicSpace B S hS Y) (hg : IsEtale B S hS g),
    RestrictionHigherDirectImagesVanish B S hS
      ((ObjectProperty.homMk g : (⟨Y, hY⟩ : AlgebraicSpaces B S hS) ⟶ X) ≫ i)
      (isEtale_comp B S hS hg hi)
      ((ObjectProperty.homMk g : (⟨Y, hY⟩ : AlgebraicSpaces B S hS) ⟶ X) ≫ h) M

/-- The restrictions of a module along equal étale morphisms are isomorphic. -/
def etaleModulePullbackIsoOfEq {Y U : AlgebraicSpaces B S hS} {e e' : Y ⟶ U} (hee : e = e')
    (he : IsEtale B S hS e.hom) (he' : IsEtale B S hS e'.hom) (M : Modules.{u, u} B S hS U.1 U.2) :
    (etaleModulePullback.{u, u} B S hS e he).obj M ≅
      (etaleModulePullback.{u, u} B S hS e' he').obj M := by
  subst hee
  exact Iso.refl _

/-- The vanishing of a higher direct image is invariant under isomorphisms of the module. -/
theorem isZero_rightDerived_succ_of_iso {Y T : AlgebraicSpaces B S hS} (h : Y ⟶ T)
    {N N' : Modules.{u, u} B S hS Y.1 Y.2} (φ : N ≅ N') (p : ℕ)
    (hN : IsZero (((modulePushforward B S hS h).rightDerived (p + 1)).obj N)) :
    IsZero (((modulePushforward B S hS h).rightDerived (p + 1)).obj N') :=
  hN.of_iso (((modulePushforward B S hS h).rightDerived (p + 1)).mapIso φ.symm)

/-- If `RestrictionHigherDirectImagesVanish` holds for `e` and `h`, and `e = e'` and `h = h'`, then
it holds for `e'` and `h'`. -/
theorem restrictionHigherDirectImagesVanish_of_eq {Y U T : AlgebraicSpaces B S hS}
    {e e' : Y ⟶ U} (hee : e = e') (he : IsEtale B S hS e.hom) (he' : IsEtale B S hS e'.hom)
    {h h' : Y ⟶ T} (hhh : h = h') (M : Modules.{u, u} B S hS U.1 U.2)
    (hv : RestrictionHigherDirectImagesVanish B S hS e he h M) :
    RestrictionHigherDirectImagesVanish B S hS e' he' h' M := by
  subst hee hhh
  exact hv

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P` and `V` affine,
and `M` a module that satisfies `RestrictionUnitPushforwardEpi`. The direct image to an affine
algebraic space maps `M|_V ⟶ k_*(M|_P)` to an epimorphism, for `k : P ⟶ V`. -/
private theorem epi_modulePushforward_map_unit_edsSnd
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVaff : IsAffineSpace B S hS V) {U T : AlgebraicSpaces B S hS} (hT : IsAffineSpace B S hS T.1)
    (e : W ⟶ U) (he : IsEtale B S hS e.hom) (hh : W ⟶ T) (M : Modules.{u, u} B S hS U.1 U.2)
    (hE : RestrictionUnitPushforwardEpi B S hS M) :
    Epi ((modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ hh)).map
      ((etaleModulePullbackAdjunction B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).unit.app
          ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
            (isEtale_edsEtaleHom B S hS hsq)).obj
              ((etaleModulePullback.{u, u} B S hS e he).obj M)))) := by
  have heV := isEtale_comp B S hS (isEtale_edsEtaleHom B S hS hsq) he
  have h := hE (edsEtale B S hS hsq) (edsInter B S hS hsq) T (edsEtaleHom B S hS hsq ≫ e) heV
    (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) (edsEtaleHom B S hS hsq ≫ hh) hVaff
    (isOpenImmersion_edsSnd B S hS hsq)
    (isQuasiCompactSpace_pullback B S hS Uo.ι fV hsq.isOpenSubspace.1 W.2 hUqc
      (IsAffineSpace.isQuasiCompactSpace hVaff) hWqs) hT
  refine epi_modulePushforward_map_unit_of_iso B S hS (edsSnd B S hS hsq)
    (isEtale_edsSnd B S hS hsq) (edsEtaleHom B S hS hsq ≫ hh)
    ((etaleModulePullbackFactorIso B S hS (edsEtaleHom B S hS hsq) e
      (isEtale_edsEtaleHom B S hS hsq) he rfl heV).app M).symm ?_
  convert h using 3

/-- Let `W` be étale over `U` with an elementary distinguished square. If
`RestrictionHigherDirectImagesVanish` holds for the three members of the square, then it holds for
`W`. -/
theorem restrictionHigherDirectImagesVanish_of_eds
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVaff : IsAffineSpace B S hS V) {U T : AlgebraicSpaces B S hS} (hT : IsAffineSpace B S hS T.1)
    (e : W ⟶ U) (he : IsEtale B S hS e.hom) (hh : W ⟶ T) (M : Modules.{u, u} B S hS U.1 U.2)
    (hE : RestrictionUnitPushforwardEpi B S hS M)
    (hU : RestrictionHigherDirectImagesVanish B S hS (edsOpenHom B S hS hsq ≫ e)
      (isEtale_comp B S hS (isEtale_edsOpenHom B S hS hsq) he) (edsOpenHom B S hS hsq ≫ hh) M)
    (hV : RestrictionHigherDirectImagesVanish B S hS (edsEtaleHom B S hS hsq ≫ e)
      (isEtale_comp B S hS (isEtale_edsEtaleHom B S hS hsq) he) (edsEtaleHom B S hS hsq ≫ hh) M)
    (hP : RestrictionHigherDirectImagesVanish B S hS (edsInterHom B S hS hsq ≫ e)
      (isEtale_comp B S hS (isEtale_edsInterHom B S hS hsq) he) (edsInterHom B S hS hsq ≫ hh) M) :
    RestrictionHigherDirectImagesVanish B S hS e he hh M := by
  have iso {Z : AlgebraicSpaces B S hS} (j : Z ⟶ W) (hj : IsEtale B S hS j.hom) :=
    ((etaleModulePullbackFactorIso B S hS j e hj he rfl (isEtale_comp B S hS hj he)).app M).symm
  have hU' (p : ℕ) := isZero_rightDerived_succ_of_iso B S hS (edsOpenHom B S hS hsq ≫ hh)
    (iso (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) p (hU p)
  have hV' (p : ℕ) := isZero_rightDerived_succ_of_iso B S hS (edsEtaleHom B S hS hsq ≫ hh)
    (iso (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) p (hV p)
  have hP' (p : ℕ) := isZero_rightDerived_succ_of_iso B S hS (edsInterHom B S hS hsq ≫ hh)
    (iso (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)) p (hP p)
  have hη := epi_modulePushforward_map_conjugate_edsShriekEtaleComparison B S hS hsq hh
    ((etaleModulePullback.{u, u} B S hS e he).obj M)
    (epi_modulePushforward_map_unit_edsSnd B S hS hsq hWqs hUqc hVaff hT e he hh M hE)
  have h₁ := isZero_rightDerived_one_of_eds B S hS hsq hh _ (hU' 0) (hV' 0) hη
  intro p
  cases p with
  | zero => exact h₁
  | succ q =>
    exact isZero_rightDerived_succ_of_eds B S hS hsq hh _ (q + 1) (hU' (q + 1)) (hV' (q + 1))
      (hP' q)

/-- If `RestrictionHigherDirectImagesVanishOn` holds for the members of an elementary distinguished
square on `W`, then it holds for `W`. -/
theorem restrictionHigherDirectImagesVanishOn_of_eds
    {X U T : AlgebraicSpaces B S hS} (i : X ⟶ U) (hi : IsEtale B S hS i.hom)
    (hT : IsAffineSpace B S hS T.1) (h : X ⟶ T) (M : Modules.{u, u} B S hS U.1 U.2)
    (hE : RestrictionUnitPushforwardEpi B S hS M) (W V : SpacesEtale B S hS X)
    (Uo : Subfunctor W.1.left.1) (f : V.1.left.1 ⟶ W.1.left.1)
    (hcomp : f ≫ W.1.hom.hom = V.1.hom.hom)
    (hsq : IsElementaryDistinguishedSquare B S hS W.1.left.property Uo f)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1.left.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor) (hVaff : IsAffineSpace B S hS V.1.left.1)
    (hPU : RestrictionHigherDirectImagesVanishOn B S hS i hi h M Uo.toFunctor (Uo.ι ≫ W.1.hom.hom))
    (hPV : RestrictionHigherDirectImagesVanishOn B S hS i hi h M V.1.left.1 V.1.hom.hom)
    (hPpb : RestrictionHigherDirectImagesVanishOn B S hS i hi h M (pullback Uo.ι f)
      (pullback.fst Uo.ι f ≫ Uo.ι ≫ W.1.hom.hom)) :
    RestrictionHigherDirectImagesVanishOn B S hS i hi h M W.1.left.1 W.1.hom.hom := by
  intro hY hg
  let W' : AlgebraicSpaces B S hS := ⟨W.1.left.1, hY⟩
  let gW : W' ⟶ X := ObjectProperty.homMk W.1.hom.hom
  have hsq' : IsElementaryDistinguishedSquare B S hS W'.2 Uo f := hsq
  have transport : ∀ {Y : AlgebraicSpaces B S hS} (a : Y ⟶ W') (g : Y.1 ⟶ X.1)
      (hag : a.hom ≫ W.1.hom.hom = g) (ha : IsEtale B S hS a.hom),
      (∀ hYg : IsEtale B S hS g,
        RestrictionHigherDirectImagesVanish B S hS ((ObjectProperty.homMk g : Y ⟶ X) ≫ i)
          (isEtale_comp B S hS hYg hi) ((ObjectProperty.homMk g : Y ⟶ X) ≫ h) M) →
      RestrictionHigherDirectImagesVanish B S hS (a ≫ gW ≫ i)
        (isEtale_comp B S hS ha (isEtale_comp B S hS hg hi)) (a ≫ gW ≫ h) M := by
    intro Y a g hag ha hv
    refine restrictionHigherDirectImagesVanish_of_eq B S hS ?_ _ _ ?_ M
      (hv (hag ▸ isEtale_comp B S hS ha hg)) <;>
      (ext1; change g ≫ _ = _; rw [← hag, Category.assoc]; rfl)
  exact restrictionHigherDirectImagesVanish_of_eds B S hS hsq' hWqs hUqc hVaff hT
    (gW ≫ i) (isEtale_comp B S hS hg hi) (gW ≫ h) M hE
    (transport (edsOpenHom B S hS hsq') _ rfl
      (isEtale_edsOpenHom B S hS hsq') (hPU hsq'.isOpenSubspace.1))
    (transport (edsEtaleHom B S hS hsq') _ hcomp
      (isEtale_edsEtaleHom B S hS hsq') (hPV hsq'.isAlgebraicSpace))
    (transport (edsInterHom B S hS hsq') _ rfl
      (isEtale_edsInterHom B S hS hsq') (hPpb (edsInter B S hS hsq').2))

/-- Let `M` be a quasi-coherent module on `U` that satisfies `RestrictionUnitPushforwardEpi`, and
`X` a quasi-compact quasi-separated algebraic space étale over `U`. The higher direct images of
`M|_X` along every morphism to an affine algebraic space vanish. -/
theorem isZero_rightDerived_restriction_of_restrictionUnitPushforwardEpi
    {X U T : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (i : X ⟶ U) (hi : IsEtale B S hS i.hom) (hT : IsAffineSpace B S hS T.1) (h : X ⟶ T)
    (M : Modules.{u, u} B S hS U.1 U.2) (hM : M.IsQuasicoherentOnSite)
    (hE : RestrictionUnitPushforwardEpi B S hS M) :
    RestrictionHigherDirectImagesVanish B S hS i hi h M := by
  have key := qcqs_induction_on_self B S hS X hXqc hXqs
    (RestrictionHigherDirectImagesVanishOn B S hS i hi h M)
    (fun V hV hY hg p =>
      isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS _
        (isAffineHom_of_isAffineSpace B S hS _ hV hT) _
        (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ M hM) (p + 1) p.succ_pos)
    (fun W V Uo f hcomp hsq hWqc hWqs hUqc hVaff hPU hPV hPpb =>
      restrictionHigherDirectImagesVanishOn_of_eds B S hS i hi hT h M hE W V Uo f hcomp hsq
        hWqs hUqc hVaff hPU hPV hPpb)
  unfold RestrictionHigherDirectImagesVanishOn RestrictionHigherDirectImagesVanish at key
  have hid : IsEtale B S hS (𝟙 X.1) := isEtale_of_isIso B S hS (𝟙 X.1)
  have e1 : (ObjectProperty.homMk (𝟙 X.1) : X ⟶ X) ≫ i = i := by ext1; exact Category.id_comp _
  have e2 : (ObjectProperty.homMk (𝟙 X.1) : X ⟶ X) ≫ h = h := by ext1; exact Category.id_comp _
  intro p
  have := key X.2 hid p
  rw [e2] at this
  exact isZero_rightDerived_succ_of_iso B S hS h (etaleModulePullbackIsoOfEq B S hS e1 _ _ M) p this

end AlgebraicGeometry.Space

end
