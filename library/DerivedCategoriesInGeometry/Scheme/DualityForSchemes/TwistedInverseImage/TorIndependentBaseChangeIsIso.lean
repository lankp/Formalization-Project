/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/TorIndependentBaseChangeIsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange

/-!
# Tor independent base change on `D_QCoh`

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` quasi-compact and quasi-separated and `X`, `S'` Tor independent over `S`, the base change
map `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` is invertible for `K ∈ D_QCoh(𝒪_X)` ([Stacks, Tag 08IB]).  So the
transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` of the twisted inverse images is invertible
([Stacks, Tag 0A9K]).

## Main results

* `DCAG.Duality.isIso_quasiCoherentDerivedBaseChange`: the base change map at `K ∈ D_QCoh(𝒪_X)` is
  invertible.
* `DCAG.Duality.isIso_quasiCoherentDerivedBaseChange_natTrans`,
  `DCAG.Duality.isIso_twoSquare_of_torIndependent`: the base change map
  `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` on `D_QCoh` is invertible.
* `DCAG.Duality.isIso_quasiCoherentDerivedBaseChange_transpose`,
  `DCAG.Duality.isIso_quasiCoherentTransposedUnitBaseChange`: the same for the transposed square.
* `DCAG.Duality.isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent`: `ξ` is
  invertible.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- For equal morphisms of schemes, two forms of the isomorphism of the derived pullbacks agree. -/
private theorem eqToIso_derivedPullback_inv_eq {X S : Scheme.{u}} {h₁ h₂ : X ⟶ S} (e : h₁ = h₂)
    (e' : h₂.toLRSHom.toShHom = h₁.toLRSHom.toShHom) :
    (eqToIso (congrArg (fun h ↦ derivedPullback h) e)).inv =
      (DCAG.DerivedModel.derivedPullbackCongr e').hom := by
  subst e
  rfl

/-- If `T.inv = T'.hom`, then `A.hom ≫ (B ≪≫ T).inv = (A ≪≫ T').hom ≫ B.inv`. -/
private theorem hom_comp_trans_inv_eq {C D : Type*} [Category C] [Category D] {F₁ F₂ G₁ G₂ : C ⥤ D}
    (A : F₁ ≅ G₁) (B : F₂ ≅ G₂) (T : G₂ ≅ G₁) (T' : G₁ ≅ G₂) (h : T.inv = T'.hom) :
    A.hom ≫ (B ≪≫ T).inv = (A ≪≫ T').hom ≫ B.inv := by
  simp [h]

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The base change map at `K ∈ D_QCoh(𝒪_X)` for the locally small derived categories is invertible
if the derived base change map `Lg^* Rf_*K ⟶ Rf'_* L(g')^*K` for the standard ones is. -/
theorem isIso_quasiCoherentDerivedBaseChange_of_standard (sq : g' ≫ f = f' ≫ g)
    (K : quasiCoherentDerivedCategory X)
    (h : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
      f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom (comp_toShHom_of_comm sq)
      (K.obj : @DerivedCategory _ _ _ (HasDerivedCategory.standard
        (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)))))) :
    IsIso (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
      (derivedPullbackCompIso f' g)
      (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) sq))
      K.obj) := by
  have h' := DCAG.DerivedModel.isIso_baseChangeMap_of_isIso_derivedBaseChangeMap _ _ _ _
    (comp_toShHom_of_comm sq) _ h
  have heq : (derivedPullbackCompIso f' g).hom ≫
      (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) sq)).inv =
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f'.toLRSHom.toShHom
          g.toLRSHom.toShHom ≪≫
        DCAG.DerivedModel.derivedPullbackCongr (comp_toShHom_of_comm sq).symm).hom ≫
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g'.toLRSHom.toShHom
          f.toLRSHom.toShHom).inv :=
    hom_comp_trans_inv_eq _ _ _ _ (eqToIso_derivedPullback_inv_eq sq _)
  rw [DCAG.CategoryTheory.BaseChange.map_eq_of_hom_comp_inv_eq _ _ _ _ _ _ heq K.obj]
  exact h'

/-- **Tor independent base change**, [Stacks, Tag 08IB].  For a cartesian square with `f`
quasi-compact and quasi-separated and `X`, `S'` Tor independent over `S`, the base change map
`Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` is invertible for every `K ∈ D_QCoh(𝒪_X)`. -/
theorem isIso_quasiCoherentDerivedBaseChange (sq : IsPullback g' f' f g) [QuasiCompact f]
    [QuasiSeparated f] (hTor : TorIndependent f g) (K : quasiCoherentDerivedCategory X) :
    IsIso (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
      (derivedPullbackCompIso f' g)
      (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) sq.w))
      K.obj) :=
  isIso_quasiCoherentDerivedBaseChange_of_standard sq.w K
    (isIso_derivedBaseChangeMap_of_torIndependent sq hTor K.obj fun n ↦
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((homologyFunctorModelIso _ n).app K.obj) (K.property n))

/-- The comparison of the composite derived pullbacks with the transport written as an inverse. -/
private theorem derivedPullbackCompIso_hom_comp_eqToHom_eq (w : g' ≫ f = f' ≫ g) :
    (derivedPullbackCompIso f' g).hom ≫
        eqToHom (congrArg (fun h : X' ⟶ S ↦ derivedPullback h) w.symm) ≫
          (derivedPullbackCompIso g' f).inv =
      (derivedPullbackCompIso f' g).hom ≫
        (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) w)).inv := by
  rw [Iso.trans_inv, eqToIso.inv]

/-- The isomorphism of the composite derived pullbacks on `D_QCoh` has the components of the one on
`D(𝒪)`. -/
private theorem quasiCoherentDerivedPullbackCompIso_hom_comp_inv_app_hom (w : g' ≫ f = f' ≫ g)
    (K : quasiCoherentDerivedCategory S) :
    (((quasiCoherentDerivedPullbackCompIso f' g).hom ≫
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w).inv).app
        K).hom =
      ((derivedPullbackCompIso f' g).hom ≫
        (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) w)).inv).app
          K.obj :=
  (squareCompositeIso_quasiCoherentDerivedPullbackCompIso_hom_app_hom g' f' f g w K).trans
    (congrArg (fun t ↦ NatTrans.app t K.obj) (derivedPullbackCompIso_hom_comp_eqToHom_eq w))

section BaseChange

variable (hpushg' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor S'.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory S') (i : ℤ),
    ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)

/-- The base change map on `D_QCoh` is invertible at `K` if the one on `D(𝒪_X)` is. -/
theorem isIso_quasiCoherentDerivedBaseChange_app_of_isIso (w : g' ≫ f = f' ≫ g)
    (K : quasiCoherentDerivedCategory X)
    [hK : IsIso (DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
      (derivedPullbackCompIso f' g)
      (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) w))
      K.obj)] :
    IsIso ((quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
      w).app K) := by
  rw [quasiCoherentDerivedBaseChange_eq_twoSquare]
  have e := ObjectProperty.map_restrictFullyFaithful_hom (derivedAdjunction f)
    (derivedAdjunction f') (isQuasicoherent_homology_derivedPullback' f) hpushf
    (isQuasicoherent_homology_derivedPullback' f') hpushf'
    (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
    (derivedPullbackCompIso f' g)
    (derivedPullbackCompIso g' f ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) w))
    (quasiCoherentDerivedPullbackCompIso f' g)
    (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w)
    (quasiCoherentDerivedPullbackCompIso_hom_comp_inv_app_hom w) K
  rw [← e] at hK
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (ObjectProperty.fullyFaithfulι _) _ _ _
    hK

/-- **Tor independent base change on `D_QCoh`.**  For a cartesian square with `f` quasi-compact and
quasi-separated and `X`, `S'` Tor independent over `S`, the base change map
`Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` on `D_QCoh` is invertible. -/
theorem isIso_quasiCoherentDerivedBaseChange_natTrans (sq : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] (hTor : TorIndependent f g) :
    IsIso (quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
      sq.w) := by
  have : ∀ K, IsIso ((quasiCoherentDerivedBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g')
      sq.w).app K) := fun K ↦ by
    have := isIso_quasiCoherentDerivedBaseChange sq hTor K
    exact isIso_quasiCoherentDerivedBaseChange_app_of_isIso hpushg' hpushf hpushf' hpushg sq.w K
  exact NatIso.isIso_of_isIso_app _

end BaseChange

/-- **Tor independent base change on `D_QCoh`** for quasi-compact and quasi-separated schemes: the
base change map `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*`, as `DCAG.CategoryTheory.BaseChange.twoSquare`, is
invertible. -/
theorem isIso_twoSquare_of_torIndependent [CompactSpace X'] [QuasiSeparatedSpace X']
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace S'] [QuasiSeparatedSpace S']
    [CompactSpace S] [QuasiSeparatedSpace S] (sq : IsPullback g' f' f g)
    (hTor : TorIndependent f g) :
    IsIso (DCAG.CategoryTheory.BaseChange.twoSquare
      (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
      (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
      (quasiCoherentDerivedPullbackCompIso f' g)
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)) := by
  have h := isIso_quasiCoherentDerivedBaseChange_natTrans
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq hTor
  rwa [quasiCoherentDerivedBaseChange_eq_twoSquare] at h

/-- For the transposed square, the isomorphism of the composite derived pullbacks on `D_QCoh` has
the components of the one on `D(𝒪)`. -/
private theorem quasiCoherentDerivedPullbackCompIso_congr_hom_comp_inv_app_hom
    (w : g' ≫ f = f' ≫ g) (w' : f' ≫ g = g' ≫ f) (K : quasiCoherentDerivedCategory S) :
    (((quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr w).hom ≫
      (quasiCoherentDerivedPullbackCompIso f' g).inv).app K).hom =
      ((derivedPullbackCompIso g' f).hom ≫
        (derivedPullbackCompIso f' g ≪≫
          eqToIso (congrArg (fun h ↦ derivedPullback h) w')).inv).app K.obj := by
  have e : ((derivedPullbackCompIso g' f).hom ≫
      (derivedPullbackCompIso f' g ≪≫
        eqToIso (congrArg (fun h ↦ derivedPullback h) w')).inv).app K.obj =
      (derivedPullbackCompIso g' f).hom.app K.obj ≫
        eqToHom (congrArg (fun h : X' ⟶ S ↦ (derivedPullback h).obj K.obj) w'.symm) ≫
          (derivedPullbackCompIso f' g).inv.app K.obj := by
    rw [Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  rw [e, NatTrans.comp_app, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    quasiCoherentDerivedPullbackCompIso_hom_app_hom,
    quasiCoherentDerivedPullbackCompIso_inv_app_hom]
  exact Category.assoc _ _ _

section Transposed

variable (hpushg' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory S') (i : ℤ),
    ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)

/-- **Tor independent base change on `D_QCoh` for the transposed square.**  For a cartesian square
with `g` quasi-compact and quasi-separated and `X`, `S'` Tor independent over `S`, the base change
map `Lf^*Rg_*K ⟶ Rg'_*L(f')^*K` is invertible for every `K ∈ D_QCoh(𝒪_{S'})` ([Stacks, Tag 08IB]).
-/
theorem isIso_quasiCoherentDerivedBaseChange_transpose (sq : IsPullback g' f' f g)
    [QuasiCompact g] [QuasiSeparated g] (hTor : TorIndependent f g)
    (K : quasiCoherentDerivedCategory S') :
    IsIso (DCAG.CategoryTheory.BaseChange.map
      (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g) hpushg)
      (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g') hpushg')
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
      (quasiCoherentDerivedPullbackCompIso f' g) K) := by
  have hK := isIso_quasiCoherentDerivedBaseChange sq.flip hTor.symm K
  have e := ObjectProperty.map_restrictFullyFaithful_hom (derivedAdjunction g)
    (derivedAdjunction g') (isQuasicoherent_homology_derivedPullback' g) hpushg
    (isQuasicoherent_homology_derivedPullback' g') hpushg'
    (isQuasicoherent_homology_derivedPullback' f) (isQuasicoherent_homology_derivedPullback' f')
    (derivedPullbackCompIso g' f)
    (derivedPullbackCompIso f' g ≪≫ eqToIso (congrArg (fun h ↦ derivedPullback h) sq.flip.w))
    (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
    (quasiCoherentDerivedPullbackCompIso f' g)
    (quasiCoherentDerivedPullbackCompIso_congr_hom_comp_inv_app_hom sq.w sq.flip.w) K
  rw [← e] at hK
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (ObjectProperty.fullyFaithfulι _) _ _ _
    hK

/-- For a cartesian square with `g` quasi-compact and quasi-separated and `X`, `S'` Tor independent
over `S`, and an isomorphism `u : L(f')^*𝟙' ⟶ 𝟙''`, the map `Lf^*Rg_*𝟙' ⟶ Rg'_*L(f')^*𝟙' ⟶ Rg'_*𝟙''`
on `D_QCoh` is invertible. -/
theorem isIso_quasiCoherentTransposedUnitBaseChange (sq : IsPullback g' f' f g)
    [QuasiCompact g] [QuasiSeparated g] (hTor : TorIndependent f g)
    (o' : quasiCoherentDerivedCategory S') (o'' : quasiCoherentDerivedCategory X')
    (u : (quasiCoherentDerivedPullback' f').obj o' ⟶ o'') [IsIso u] :
    IsIso (DCAG.CategoryTheory.BaseChange.transposedUnitBaseChange
      (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g) hpushg)
      (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g') hpushg')
      (quasiCoherentDerivedPullbackCompIso f' g)
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
      o' o'' u) := by
  have := isIso_quasiCoherentDerivedBaseChange_transpose hpushg' hpushg sq hTor o'
  unfold DCAG.CategoryTheory.BaseChange.transposedUnitBaseChange
  infer_instance

end Transposed

/-! ### The twisted inverse image -/

/-- **[Stacks, Tag 0A9K].**  For a cartesian square of quasi-compact and quasi-separated schemes
with `f` and `g` Tor independent, the transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` between the right
adjoints `a`, `a'` of `Rf_*`, `Rf'_*` on `D_QCoh` is invertible. -/
@[stacks 0A9K]
theorem isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent
    {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hTor : TorIndependent f g) :
    IsIso (twistedInverseImagePushforwardBaseChange g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq) := by
  have := isIso_quasiCoherentDerivedBaseChange_natTrans
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g) sq hTor
  exact isIso_twistedInverseImagePushforwardBaseChange_of_isIso g' f' f g _ _ _ _
    (isQuasicoherent_homology_derivedPullback' g) (isQuasicoherent_homology_derivedPullback' g') sq

end DCAG.Duality
