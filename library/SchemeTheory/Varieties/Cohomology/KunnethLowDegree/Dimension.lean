/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.MoreOnFlatness.FreenessOverDVR.GlobalSectionsFree
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.HigherDirectImage
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing

/-!
# Dimension of `Γ(Y, R¹π₂_* 𝒪)` for a product over a field

Let `X` and `Y` be proper over an algebraically closed field `k`, with `Y` geometrically integral,
and let `π₂ : X ×_k Y ⟶ Y` be the projection. Then `Γ(Y, R¹π₂_* 𝒪)` has dimension `h¹(X, 𝒪_X)`
over `k`. By flat base change, `R¹π₂_* 𝒪` is the inverse image of the quasi-coherent module
`R¹fX_* 𝒪_X` on `Spec k`, which is free on a basis of `H¹(X, 𝒪_X)`, and `Γ(Y, 𝒪_Y) = k`.

## Main definitions

The elided prefix is `DCAG.KunnethLowDegree`.

* `kOf`: the ring homomorphism `k → Γ(T, 𝒪_T)` of a scheme `T` over `k`.
* `isoFreeOfSpecField`: the isomorphism of a quasi-coherent module on `Spec k` with a free module.
* `sectionsRightDerivedLinearEquiv`: the isomorphism between the sections of `R¹fX_* 𝒪_X` on
  `Spec k` and `H¹(X, 𝒪_X)`.

## Main results

* `finrank_globalSections_kOf`: `Γ(T, 𝒪_T)` is one-dimensional for `T` proper and geometrically
  integral over `k`.
* `finrank_globalSections_rightDerived_snd`: `Γ(Y, R¹π₂_* 𝒪)` has dimension `h¹(X, 𝒪_X)`.

## References

* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.KunnethLowDegree

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k]

/-- The ring homomorphism `k → Γ(T, 𝒪_T)` of a scheme `T` over `k`. -/
abbrev kOf {T : Scheme.{u}} (p : T ⟶ Spec (.of k)) : k →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom

/-- The isomorphism between a quasi-coherent module `N` on the spectrum of a field `k` and the free
module on a basis of the `k`-vector space of global sections of `N`. -/
def isoFreeOfSpecField (N : (Spec (.of k)).Modules) [N.IsQuasicoherent] :
    N ≅ SheafOfModules.free (R := (Spec (.of k)).ringCatSheaf)
      (Module.Basis.ofVectorSpaceIndex k (moduleSpecΓFunctor.obj N)) :=
  (asIso N.fromTildeΓ).symm ≪≫
    (tilde.functor (CommRingCat.of k)).mapIso
      (Module.Basis.ofVectorSpace k (moduleSpecΓFunctor.obj N)).repr.toModuleIso ≪≫
    tildeFinsupp _

/-- The homomorphism `k → Γ(T, 𝒪_T)` that defines the `k`-module structure of `cohomologyOverField`
is `kOf p`. -/
theorem kOf_eq {T : Scheme.{u}} (p : T ⟶ Spec (.of k)) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom = kOf p :=
  congrArg (fun g ↦ ((Scheme.ΓSpecIso (.of k)).inv ≫ g).hom)
    (Scheme.Hom.appLE_eq_app (f := p) (U := ⊤))

/-- Let `T` be proper and geometrically integral over an algebraically closed field `k`. Then `Γ(T,
𝒪_T)` is one-dimensional over `k`. -/
theorem finrank_globalSections_kOf [IsAlgClosed k] {T : Scheme.{u}} (p : T ⟶ Spec (.of k))
    [IsProper p] [GeometricallyIntegral p] :
    letI : Module k Γ(T, ⊤) := Module.compHom _ (kOf p)
    Module.finrank k Γ(T, ⊤) = 1 := by
  have : IsIntegral T := GeometricallyIntegral.isIntegral_of_subsingleton p
  exact finrank_globalSections_eq_one k p

/-- Let `T` be proper and geometrically integral over an algebraically closed field `k`. Then `Γ(T,
𝒪_T)^r` is finite dimensional over `k`, of dimension `r`. -/
theorem finrank_pi_globalSections [IsAlgClosed k] {T : Scheme.{u}} (p : T ⟶ Spec (.of k))
    [IsProper p] [GeometricallyIntegral p] (r : ℕ) :
    Module.finrank k ((ModuleCat.restrictScalars (kOf p)).obj
      (ModuleCat.of Γ(T, ⊤) (Fin r → Γ(T, ⊤)))) = r ∧
    FiniteDimensional k ((ModuleCat.restrictScalars (kOf p)).obj
      (ModuleCat.of Γ(T, ⊤) (Fin r → Γ(T, ⊤)))) := by
  let : Algebra k Γ(T, ⊤) := (kOf p).toAlgebra
  have h1 : Module.finrank k Γ(T, ⊤) = 1 := finrank_globalSections_kOf p
  have hfin : FiniteDimensional k Γ(T, ⊤) := Module.finite_of_finrank_eq_succ h1
  let e : ((ModuleCat.restrictScalars (kOf p)).obj
      (ModuleCat.of Γ(T, ⊤) (Fin r → Γ(T, ⊤)))) ≃ₗ[k] (Fin r → Γ(T, ⊤)) :=
    { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }
  refine ⟨?_, Module.Finite.equiv e.symm⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [h1]

/-- The `k`-linear isomorphism between the global sections of `R¹fX_* 𝒪_X` on `Spec k` and `H¹(X,
𝒪_X)`, for `fX : X ⟶ Spec k` quasi-compact and quasi-separated. See also [Stacks, Tag 01XK]. -/
def sectionsRightDerivedLinearEquiv {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [QuasiCompact fX]
    [QuasiSeparated fX] :
    moduleSpecΓFunctor.obj (((Scheme.Modules.pushforward fX).rightDerived 1).obj
        (SheafOfModules.unit X.ringCatSheaf)) ≃ₗ[k]
      cohomologyOverField k fX (SheafOfModules.unit X.ringCatSheaf) 1 :=
  ((ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of k)).inv.hom).mapIso
      ((DCAG.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso fX 1).app
        ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩).symm ≪≫
    (ModuleCat.restrictScalarsComp'App _ _ (kOf fX) rfl _).symm ≪≫
    eqToIso (congrArg (fun φ ↦ (ModuleCat.restrictScalars φ).obj
      (((moduleGlobalSections X).rightDerived 1).obj (SheafOfModules.unit X.ringCatSheaf)))
      (kOf_eq fX).symm)).toLinearEquiv

/-- Let `X` and `Y` be proper over an algebraically closed field `k`, with `Y` geometrically
integral, and let `π₂ : X ×_k Y ⟶ Y` be the projection. Then `Γ(Y, R¹π₂_* 𝒪)` is finite dimensional
over `k`, of dimension `h¹(X, 𝒪_X)`. -/
theorem finrank_globalSections_rightDerived_snd [IsAlgClosed k] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k)) [IsProper fX] [IsProper fY]
    [GeometricallyIntegral fY] :
    FiniteDimensional k ((ModuleCat.restrictScalars (kOf fY)).obj ((moduleGlobalSections Y).obj
      (((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived 1).obj
        (SheafOfModules.unit (pullback fX fY).ringCatSheaf)))) ∧
    Module.finrank k ((ModuleCat.restrictScalars (kOf fY)).obj ((moduleGlobalSections Y).obj
      (((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived 1).obj
        (SheafOfModules.unit (pullback fX fY).ringCatSheaf)))) =
      Module.finrank k (cohomologyOverField k fX (SheafOfModules.unit X.ringCatSheaf) 1) := by
  classical
  have := forall_finiteDimensional_cohomologyOverField_unit k fX 1
  let N := ((Scheme.Modules.pushforward fX).rightDerived 1).obj
    (SheafOfModules.unit X.ringCatSheaf)
  have : N.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.ProperQuasicoherent.isQuasicoherent_rightDerived fX
      (SheafOfModules.unit X.ringCatSheaf) 1
  let V := moduleSpecΓFunctor.obj N
  let e := sectionsRightDerivedLinearEquiv fX
  have : FiniteDimensional k V := Module.Finite.equiv e.symm
  let b := Module.Basis.ofVectorSpace k V
  let ι := Module.Basis.ofVectorSpaceIndex k V
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let r := Module.finrank k V
  have hr : Fintype.card ι = r := (Module.finrank_eq_card_basis b).symm
  let eι : ι ≃ ULift.{u} (Fin r) := (Fintype.equivFinOfCardEq hr).trans Equiv.ulift.symm
  let E : (moduleGlobalSections Y).obj
      (((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived 1).obj
        (SheafOfModules.unit (pullback fX fY).ringCatSheaf)) ≅
      ModuleCat.of Γ(Y, ⊤) (Fin r → Γ(Y, ⊤)) :=
    (moduleGlobalSections Y).mapIso (rightDerivedSndUnitIso fX fY ≪≫
      (Scheme.Modules.pullback fY).mapIso (isoFreeOfSpecField N) ≪≫
      Scheme.Modules.pullbackFreeIso fY ι ≪≫
      (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso eι.toIso) ≪≫
    DCAG.AlgebraicGeometry.FreenessOverDVR.moduleGlobalSectionsFreeIso Y r
  let Ek := ((ModuleCat.restrictScalars (kOf fY)).mapIso E).toLinearEquiv
  obtain ⟨h1, h2⟩ := finrank_pi_globalSections fY r
  refine ⟨Module.Finite.equiv Ek.symm, ?_⟩
  rw [Ek.finrank_eq, h1, ← e.finrank_eq]

end DCAG.KunnethLowDegree
