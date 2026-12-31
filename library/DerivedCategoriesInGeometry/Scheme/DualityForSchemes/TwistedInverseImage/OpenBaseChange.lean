/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/OpenBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiAffineQuasiCoherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange

/-!
# Base change of the twisted inverse image along an open immersion

For a cartesian square of schemes

```
U --j'--> X
|         |
f'        f
v         v
V --j---> Y
```

with `j` an open immersion, the transformation `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` between the twisted
inverse images `a`, `a'` of `f`, `f'` is an isomorphism: the case of an open immersion in
[Stacks, Tag 0A9K].

## Main definitions

* `DCAG.Duality.derivedPushforwardDerivedRestrictIso`: the isomorphism
  `Rf_* ⋙ j^* ≅ (j')^* ⋙ Rf'_*` of [Stacks, Tag 08FE].

## Main results

* `CategoryTheory.Adjunction.isIso_mateEquiv_symm`: a criterion for the invertibility of a mate.
* `DCAG.Duality.isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion`: `ξ` is
  invertible if `j` is an open immersion.

## References

* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

/-! ### Invertibility of a mate -/

section Mates

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- The mate `G ⋙ L₂ ⟶ L₁ ⋙ H` of an invertible 2-square `R₁ ⋙ G ⟶ H ⋙ R₂` is invertible if the
counit of `L₂ ⊣ R₂` is and `G ⋙ L₂` maps the unit of `L₁ ⊣ R₁` to isomorphisms. -/
theorem _root_.CategoryTheory.Adjunction.isIso_mateEquiv_symm (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare R₁ H G R₂) [IsIso α] [IsIso adj₂.counit]
    (h : ∀ c : C, IsIso (L₂.map (G.map (adj₁.unit.app c)))) :
    IsIso ((mateEquiv adj₁ adj₂).symm α) := by
  have (c : C) : IsIso (((mateEquiv adj₁ adj₂).symm α).app c) := by
    have hc : ((mateEquiv adj₁ adj₂).symm α).app c =
        L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (α.app (L₁.obj c)) ≫
          adj₂.counit.app (H.obj (L₁.obj c)) := by
      simp
    rw [hc]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end Mates

/-! ### The unit and counit of `j^* ⊣ Rj_*` on full subcategories -/

section Lift

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  (A : ObjectProperty (DerivedCategory Y.Modules))
  (B : ObjectProperty (DerivedCategory X.Modules))
  (hres : ∀ K : A.FullSubcategory, B ((OpenImmersion.derivedRestrict j).obj K.obj))
  (hpush : ∀ L : B.FullSubcategory, A ((derivedPushforward j).obj L.obj))

/-- The unit of `j^* ⊣ Rj_*` between full subcategories is the one of the adjunction on `D(𝒪_Y)`. -/
theorem map_liftDerivedRestrictPushforwardAdjunction_unit_app (E : A.FullSubcategory) :
    A.ι.map ((OpenImmersion.liftDerivedRestrictPushforwardAdjunction j A B hres hpush).unit.app
      E) = (OpenImmersion.derivedRestrictPushforwardAdjunction j).unit.app E.obj := by
  unfold OpenImmersion.liftDerivedRestrictPushforwardAdjunction
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp [ObjectProperty.liftCompιIso]

/-- The counit of `j^* ⊣ Rj_*` between full subcategories is the one of the adjunction on `D(𝒪_X)`.
-/
theorem map_liftDerivedRestrictPushforwardAdjunction_counit_app (E : B.FullSubcategory) :
    B.ι.map ((OpenImmersion.liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app
      E) = (OpenImmersion.derivedRestrictPushforwardAdjunction j).counit.app E.obj := by
  unfold OpenImmersion.liftDerivedRestrictPushforwardAdjunction
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  simp [ObjectProperty.liftCompιIso]

/-- The counit of `j^* ⊣ Rj_*` between full subcategories is invertible. -/
instance isIso_liftDerivedRestrictPushforwardAdjunction_counit :
    IsIso (OpenImmersion.liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit := by
  have (E : B.FullSubcategory) : IsIso
      ((OpenImmersion.liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app E) := by
    have : IsIso (B.ι.map
        ((OpenImmersion.liftDerivedRestrictPushforwardAdjunction j A B hres hpush).counit.app
          E)) := by
      rw [map_liftDerivedRestrictPushforwardAdjunction_counit_app]
      infer_instance
    exact isIso_of_reflects_iso _ B.ι
  exact NatIso.isIso_of_isIso_app _

end Lift

attribute [local instance] AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion

section Restrict

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]

/-- **Derived direct image commutes with restriction to opens**, [Stacks, Tag 08FE]: the isomorphism
`Rf_* ⋙ j^* ≅ (j')^* ⋙ Rf'_*` for a cartesian square of schemes with `j`, `j'` open immersions. -/
def derivedPushforwardDerivedRestrictIso (sq : IsPullback j' f' f j) :
    derivedPushforward f ⋙ OpenImmersion.derivedRestrict j ≅
      OpenImmersion.derivedRestrict j' ⋙ derivedPushforward f' :=
  have hiR : (Scheme.Modules.pullback j').mapDerivedCategory.IsRightDerivedFunctor
      (Scheme.Modules.pullback j').mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _
      (Scheme.Modules.pullback j').mapDerivedCategoryFactorsh
  have hjR : (Scheme.Modules.pullback j).mapDerivedCategory.IsRightDerivedFunctor
      (Scheme.Modules.pullback j).mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _
      (Scheme.Modules.pullback j).mapDerivedCategoryFactorsh
  have hfR : (derivedPushforward f).IsRightDerivedFunctor (derivedPushforwardUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := inferInstance
  have hf'R : (derivedPushforward f').IsRightDerivedFunctor (derivedPushforwardUnit f')
      (HomotopyCategory.quasiIso U.Modules (ComplexShape.up ℤ)) := inferInstance
  let e : derivedPushforward f ⋙ (Scheme.Modules.pullback j).mapDerivedCategory ≅
      (Scheme.Modules.pullback j').mapDerivedCategory ⋙ derivedPushforward f' :=
    @DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _
      f.toLRSHom.toShHom j'.toLRSHom.toShHom j.toLRSHom.toShHom f'.toLRSHom.toShHom
      _ _ (isPullback_toShHom j' f' f j sq) _ _ _ _ (derivedPushforward f) (derivedPushforward f')
      (Scheme.Modules.pullback j').mapDerivedCategory (Scheme.Modules.pullback j).mapDerivedCategory
      (derivedPushforwardUnit f) (derivedPushforwardUnit f')
      (Scheme.Modules.pullback j').mapDerivedCategoryFactorsh.inv
      (Scheme.Modules.pullback j).mapDerivedCategoryFactorsh.inv hfR hf'R hiR hjR
  Functor.isoWhiskerLeft _
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
        (Scheme.Modules.restrictFunctorIsoPullback j)) ≪≫ e ≪≫
    Functor.isoWhiskerRight
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
        (Scheme.Modules.restrictFunctorIsoPullback j')).symm _

/-- For a cartesian square with `j`, `j'` open immersions, `j^* ∘ Rf_*` maps the unit
`K ⟶ Rj'_*((j')^*K)` to an isomorphism. -/
theorem isIso_derivedRestrict_map_derivedPushforward_map_unit (sq : IsPullback j' f' f j)
    (K : DerivedCategory X.Modules) :
    IsIso ((OpenImmersion.derivedRestrict j).map ((derivedPushforward f).map
      ((OpenImmersion.derivedRestrictPushforwardAdjunction j').unit.app K))) := by
  have h₁ : IsIso ((OpenImmersion.derivedRestrict j').map
      ((OpenImmersion.derivedRestrictPushforwardAdjunction j').unit.app K)) := by
    have h := (OpenImmersion.derivedRestrictPushforwardAdjunction j').left_triangle_components K
    rw [IsIso.eq_inv_of_inv_hom_id h]
    infer_instance
  have e := (derivedPushforwardDerivedRestrictIso j' f' f j sq).hom.naturality
    ((OpenImmersion.derivedRestrictPushforwardAdjunction j').unit.app K)
  dsimp only [Functor.comp_map] at e
  rw [← cancel_mono ((derivedPushforwardDerivedRestrictIso j' f' f j sq).inv.app _),
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at e
  rw [e]
  infer_instance

end Restrict

section BaseChange

open OpenImmersion

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]
  (hpushj' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward j').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward j).obj K.obj)).IsQuasicoherent)
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]

/-- **[Stacks, Tag 0A9K] for an open immersion.**  For a cartesian square of schemes with
`j : V ⟶ Y` and `j' : U ⟶ X` open immersions, the transformation `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` between
the twisted inverse images of `f` and `f'` is an isomorphism. -/
instance isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion
    (sq : IsPullback j' f' f j) :
    IsIso (twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf hpushf' hpushj
      sq) := by
  let hresj := isQuasicoherent_homology_derivedRestrict j
  let hresj' := isQuasicoherent_homology_derivedRestrict j'
  let adjL := quasiCoherentDerivedRestrictAdjunction j hresj hpushj
  let adjL' := quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj'
  let α := quasiCoherentDerivedPushforwardSquareIso j' f' f j hpushj' hpushf hpushf' hpushj sq.w
  have hu (K : quasiCoherentDerivedCategory X) :
      IsIso ((quasiCoherentDerivedRestrict j hresj).map
        ((quasiCoherentDerivedPushforward f hpushf).map (adjL'.unit.app K))) := by
    have : IsIso ((derivedRestrict j).map ((derivedPushforward f).map
        ((ObjectProperty.ι _).map (adjL'.unit.app K)))) := by
      rw [map_liftDerivedRestrictPushforwardAdjunction_unit_app j' _ _ hresj' hpushj' K]
      exact isIso_derivedRestrict_map_derivedPushforward_map_unit j' f' f j sq K.obj
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) this _
  have : IsIso adjL.counit := isIso_liftDerivedRestrictPushforwardAdjunction_counit j _ _ _ _
  have hβ := Adjunction.isIso_mateEquiv_symm adjL' adjL α.hom hu
  have hξ : twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf hpushf' hpushj sq =
      conjugateEquiv (adjL'.comp (twistedInverseImageAdjunction f' hpushf'))
        ((twistedInverseImageAdjunction f hpushf).comp adjL)
          ((mateEquiv adjL' adjL).symm α.hom) := by
    rw [← iterated_mateEquiv_conjugateEquiv]
    exact (congrArg (fun γ ↦ (mateEquiv (twistedInverseImageAdjunction f' hpushf')
      (twistedInverseImageAdjunction f hpushf) γ))
        ((mateEquiv adjL' adjL).apply_symm_apply α.hom)).symm
  rw [hξ]
  infer_instance



end BaseChange

end DCAG.Duality

end
