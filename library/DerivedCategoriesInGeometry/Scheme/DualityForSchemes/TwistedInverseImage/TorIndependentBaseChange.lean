/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/TorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
public import Preliminaries.Categories.Adjunction.LiftedConjugate
public import Preliminaries.Categories.Adjunction.RestrictMates

/-!
# The twisted inverse image and base change of derived direct image

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

the transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` of [Stacks, Tag 0A9K] is the conjugate of the base
change map `Lg^* ∘ Rf_* ⟶ Rf'_* ∘ L(g')^*` on `D_QCoh`.  So `ξ` is invertible if the base change map
is.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedBaseChange`: the base change map
  `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` on `D_QCoh`.

## Main results

* `DCAG.Duality.derivedPushforwardSquareIso_hom_eq`,
  `DCAG.Duality.quasiCoherentDerivedPushforwardSquareIso_hom_eq`: the isomorphism
  `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` is the conjugate of the one of the composite derived pullbacks.
* `DCAG.Duality.twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv`: `ξ` is the conjugate of
  the base change map.
* `DCAG.Duality.isIso_twistedInverseImagePushforwardBaseChange_of_isIso`: `ξ` is invertible if the
  base change map is.

## References

* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  (hpushg' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y'.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory Y') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)
  (hpullg : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y'.Modules i).obj
      ((derivedPullback g).obj K.obj)).IsQuasicoherent)
  (hpullg' : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor X'.Modules i).obj
      ((derivedPullback g').obj K.obj)).IsQuasicoherent)

/-- The counit of the adjunction `Lf^* ⊣ Rf_*` on `D_QCoh` is the one of the adjunction on `D(𝒪)`.
-/
theorem quasiCoherentDerivedAdjunction_counit_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj
        ((derivedPullback f).obj K.obj)).IsQuasicoherent)
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (K : quasiCoherentDerivedCategory X) :
    ((quasiCoherentDerivedAdjunction f hpull hpush).counit.app K).hom =
      (derivedAdjunction f).counit.app K.obj := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (derivedAdjunction f)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (quasiCoherentDerivedPullbackCompιIso f hpull).symm
    (DerivedPushforward.quasiCoherentDerivedPushforwardCompιIso f hpush).symm K
  simp only [Iso.symm_inv] at h
  refine h.trans ?_
  change 𝟙 _ ≫ (derivedPullback f).map (𝟙 _) ≫ (derivedAdjunction f).counit.app K.obj = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- **The isomorphism `Rf₁_* ⋙ Rf₂_* ≅ R(f₁ ≫ f₂)_*` is the conjugate of the inverse of the one of
the derived pullbacks.** -/
theorem derivedPushforwardCompIso_hom_eq {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) :
    (derivedPushforwardCompIso f₁ f₂).hom =
      conjugateEquiv ((derivedAdjunction f₂).comp (derivedAdjunction f₁))
        (derivedAdjunction (f₁ ≫ f₂)) (derivedPullbackCompIso f₁ f₂).inv :=
  DCAG.CategoryTheory.rightAdjointUniq_ofNatIsoLeft_left_hom _ _ _

/-- The inverse of `Rf₁_* ⋙ Rf₂_* ≅ R(f₁ ≫ f₂)_*` is the conjugate of the isomorphism of the derived
pullbacks. -/
theorem derivedPushforwardCompIso_inv_eq {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) :
    (derivedPushforwardCompIso f₁ f₂).inv =
      conjugateEquiv (derivedAdjunction (f₁ ≫ f₂))
        ((derivedAdjunction f₂).comp (derivedAdjunction f₁))
        (derivedPullbackCompIso f₁ f₂).hom := by
  rw [← cancel_epi (derivedPushforwardCompIso f₁ f₂).hom, Iso.hom_inv_id,
    derivedPushforwardCompIso_hom_eq, conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]

/-- For equal morphisms, the isomorphism of the derived direct images is the conjugate of the one of
the derived pullbacks. -/
theorem eqToHom_derivedPushforward_eq {X Y : Scheme.{u}} {h₁ h₂ : X ⟶ Y} (e : h₁ = h₂) :
    eqToHom (congrArg (fun h : X ⟶ Y ↦ derivedPushforward h) e) =
      conjugateEquiv (derivedAdjunction h₁) (derivedAdjunction h₂)
        (eqToHom (congrArg (fun h : X ⟶ Y ↦ derivedPullback h) e.symm)) := by
  subst e
  simp only [eqToHom_refl, conjugateEquiv_id]

/-- **The isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` of a commutative square is the conjugate of the
isomorphism of the composite derived pullbacks.** -/
theorem derivedPushforwardSquareIso_hom_eq (w : g' ≫ f = f' ≫ g) :
    (derivedPushforwardSquareIso g' f' f g w).hom =
      conjugateEquiv ((derivedAdjunction f).comp (derivedAdjunction g'))
        ((derivedAdjunction g).comp (derivedAdjunction f'))
        ((derivedPullbackCompIso f' g).hom ≫
          eqToHom (congrArg (fun h : X' ⟶ Y ↦ derivedPullback h) w.symm) ≫
            (derivedPullbackCompIso g' f).inv) := by
  rw [derivedPushforwardSquareIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    derivedPushforwardCompIso_hom_eq, eqToHom_derivedPushforward_eq,
    derivedPushforwardCompIso_inv_eq,
    conjugateEquiv_comp, conjugateEquiv_comp, Category.assoc]
  exact w

/-- The derived pullback on `D_QCoh` acts on morphisms as the one on `D(𝒪)`. -/
theorem quasiCoherentDerivedPullback_map_hom {X Y : Scheme.{u}} (h : X ⟶ Y)
    (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj
        ((derivedPullback h).obj K.obj)).IsQuasicoherent)
    {K L : quasiCoherentDerivedCategory Y} (φ : K ⟶ L) :
    ((quasiCoherentDerivedPullback h hpull).map φ).hom = (derivedPullback h).map φ.hom :=
  rfl

/-- The isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` on `D_QCoh` has the components of the one on
`D(𝒪)`. -/
theorem quasiCoherentDerivedPushforwardSquareIso_hom_app_hom (w : g' ≫ f = f' ≫ g)
    (d : quasiCoherentDerivedCategory X') :
    ((quasiCoherentDerivedPushforwardSquareIso g' f' f g hpushg' hpushf hpushf' hpushg w).hom.app
      d).hom = (derivedPushforwardSquareIso g' f' f g w).hom.app d.obj :=
  rfl

/-- The isomorphism `Lf₂^* ⋙ Lf₁^* ≅ L(f₁ ≫ f₂)^*` on `D_QCoh` has the components of the one on
`D(𝒪)`. -/
theorem quasiCoherentDerivedPullbackCompIso_hom_app_hom {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y)
    (f₂ : Y ⟶ Z) (K : quasiCoherentDerivedCategory Z) :
    ((quasiCoherentDerivedPullbackCompIso f₁ f₂).hom.app K).hom =
      (derivedPullbackCompIso f₁ f₂).hom.app K.obj :=
  rfl

/-- The inverse of `Lf₂^* ⋙ Lf₁^* ≅ L(f₁ ≫ f₂)^*` on `D_QCoh` has the components of the one on
`D(𝒪)`. -/
theorem quasiCoherentDerivedPullbackCompIso_inv_app_hom {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y)
    (f₂ : Y ⟶ Z) (K : quasiCoherentDerivedCategory Z) :
    ((quasiCoherentDerivedPullbackCompIso f₁ f₂).inv.app K).hom =
      (derivedPullbackCompIso f₁ f₂).inv.app K.obj :=
  rfl

/-- For equal morphisms, the inverse of the isomorphism of the derived pullbacks on `D_QCoh` has the
components `eqToHom`. -/
theorem quasiCoherentDerivedPullbackCongr_inv_app_hom {X Y : Scheme.{u}} {h₁ h₂ : X ⟶ Y}
    (e : h₁ = h₂) (K : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedPullbackCongr e).inv.app K).hom =
      eqToHom (congrArg (fun h : X ⟶ Y ↦ (derivedPullback h).obj K.obj) e.symm) :=
  rfl

/-- The adjunctions `Lf^* ⊣ Rf_*` on `D_QCoh` and on `D(𝒪)` correspond on counits under the
inclusion. -/
theorem counit_comm_quasiCoherentDerivedAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj
        ((derivedPullback f).obj K.obj)).IsQuasicoherent)
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (K : quasiCoherentDerivedCategory X) :
    (quasiCoherentDerivedPullbackCompιIso f hpull).symm.hom.app
        ((quasiCoherentDerivedPushforward f hpush).obj K) ≫
      (ObjectProperty.ι _).map ((quasiCoherentDerivedAdjunction f hpull hpush).counit.app K) =
      (derivedPullback f).map
          ((DerivedPushforward.quasiCoherentDerivedPushforwardCompιIso f hpush).symm.inv.app K) ≫
        (derivedAdjunction f).counit.app ((ObjectProperty.ι _).obj K) :=
  CategoryTheory.counit_comm_restrictFullyFaithful (derivedAdjunction f) _ _ _ _ K

/-- For a commutative square, the isomorphism of the composite derived pullbacks on `D_QCoh` has the
components of the one on `D(𝒪)`. -/
theorem squareCompositeIso_quasiCoherentDerivedPullbackCompIso_hom_app_hom (w : g' ≫ f = f' ≫ g)
    (K : quasiCoherentDerivedCategory Y) :
    ((DCAG.AffineProjectionFormula.squareCompositeIso (quasiCoherentDerivedPullbackCompIso f' g)
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w)).hom.app
        K).hom =
      ((derivedPullbackCompIso f' g).hom ≫
        eqToHom (congrArg (fun h : X' ⟶ Y ↦ derivedPullback h) w.symm) ≫
          (derivedPullbackCompIso g' f).inv).app K.obj := by
  have e : ((derivedPullbackCompIso f' g).hom ≫
      eqToHom (congrArg (fun h : X' ⟶ Y ↦ derivedPullback h) w.symm) ≫
        (derivedPullbackCompIso g' f).inv).app K.obj =
      (derivedPullbackCompIso f' g).hom.app K.obj ≫
        eqToHom (congrArg (fun h : X' ⟶ Y ↦ (derivedPullback h).obj K.obj) w.symm) ≫
          (derivedPullbackCompIso g' f).inv.app K.obj := by
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  exact e.symm

/-- **The isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` on `D_QCoh` is the conjugate of the isomorphism
of the composite derived pullbacks.** -/
theorem quasiCoherentDerivedPushforwardSquareIso_hom_eq (w : g' ≫ f = f' ≫ g) :
    (quasiCoherentDerivedPushforwardSquareIso g' f' f g hpushg' hpushf hpushf' hpushg w).hom =
      (DCAG.CategoryTheory.BaseChange.composedPushforwardSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpushf)
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f') hpushf')
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g) hpushg)
        (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g') hpushg')
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫
          quasiCoherentDerivedPullbackCongr w)) :=
  ObjectProperty.eq_conjugateEquiv_restrict_comp (derivedAdjunction f) (derivedAdjunction f')
    (derivedAdjunction g) (derivedAdjunction g') _ hpushf _ hpushf' _ hpushg _ hpushg' _ _
    (squareCompositeIso_quasiCoherentDerivedPullbackCompIso_hom_app_hom g' f' f g w) _
    (fun d ↦ (quasiCoherentDerivedPushforwardSquareIso_hom_app_hom g' f' f g hpushg' hpushf
      hpushf' hpushg w d).trans (by rw [derivedPushforwardSquareIso_hom_eq]))

/-- **The base change map `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` on `D_QCoh`** of a commutative square: the
mate, for `Lg^* ⊣ Rg_*` and `L(g')^* ⊣ Rg'_*`, of `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*`. -/
def quasiCoherentDerivedBaseChange (w : g' ≫ f = f' ≫ g) :
    TwoSquare (quasiCoherentDerivedPushforward f hpushf) (quasiCoherentDerivedPullback g' hpullg')
      (quasiCoherentDerivedPullback g hpullg) (quasiCoherentDerivedPushforward f' hpushf') :=
  (mateEquiv (quasiCoherentDerivedAdjunction g' hpullg' hpushg')
    (quasiCoherentDerivedAdjunction g hpullg hpushg)).symm
      (quasiCoherentDerivedPushforwardSquareIso g' f' f g hpushg' hpushf hpushf' hpushg w).hom

/-- **The base change map on `D_QCoh` is the mate, for `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the
isomorphism of the composite derived pullbacks.** -/
theorem quasiCoherentDerivedBaseChange_eq_twoSquare (w : g' ≫ f = f' ≫ g) :
    quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
      w =
      DCAG.CategoryTheory.BaseChange.twoSquare
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpushf)
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f') hpushf')
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w) := by
  apply (mateEquiv (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
    hpushg') (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
      hpushg)).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rw [← DCAG.CategoryTheory.BaseChange.composedPushforwardSquare_eq_mateEquiv]
  exact quasiCoherentDerivedPushforwardSquareIso_hom_eq g' f' f g hpushg' hpushf hpushf' hpushg w

variable [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]

/-- **The transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` is the conjugate of the base change map
`Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*`** for the composite adjunctions `L(g')^* ⋙ Rf'_* ⊣ a' ⋙ Rg'_*` and
`Rf_* ⋙ Lg^* ⊣ Rg_* ⋙ a`. -/
theorem twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv (sq : IsPullback g' f' f g) :
    twistedInverseImagePushforwardBaseChange g' f' f g hpushg' hpushf hpushf' hpushg sq =
      conjugateEquiv ((quasiCoherentDerivedAdjunction g' hpullg' hpushg').comp
          (twistedInverseImageAdjunction f' hpushf'))
        ((twistedInverseImageAdjunction f hpushf).comp
          (quasiCoherentDerivedAdjunction g hpullg hpushg))
        (quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg hpullg hpullg'
          sq.w) := by
  rw [← iterated_mateEquiv_conjugateEquiv]
  exact (congrArg (fun γ ↦ (mateEquiv (twistedInverseImageAdjunction f' hpushf')
    (twistedInverseImageAdjunction f hpushf) γ))
      ((mateEquiv (quasiCoherentDerivedAdjunction g' hpullg' hpushg')
        (quasiCoherentDerivedAdjunction g hpullg hpushg)).apply_symm_apply _)).symm

/-- **`ξ` is invertible if the base change map of derived direct image is.**  See also [Stacks, Tag
0A9K]. -/
theorem isIso_twistedInverseImagePushforwardBaseChange_of_isIso (sq : IsPullback g' f' f g)
    [IsIso (quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg hpullg hpullg'
      sq.w)] :
    IsIso (twistedInverseImagePushforwardBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      sq) := by
  rw [twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv g' f' f g hpushg' hpushf
    hpushf' hpushg hpullg hpullg' sq]
  infer_instance

end DCAG.Duality
