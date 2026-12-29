/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PullbackTopDegree
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQuasicoherentPushforward
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import Preliminaries.Categories.Adjunction.Square
import Preliminaries.DerivedCategories.SingleFactorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Fraction
import TopicsForDerivedCategoriesInGeometry.Duality.Independence

/-!
# Lifting along a square of closed immersions

Let `p : Z ⟶ X` and `p' : V ⟶ X'` be morphisms of algebraic spaces and let `j : V ⟶ Z` and
`i : X' ⟶ X` be closed immersions with `j ≫ p = p' ≫ i`.  If `Φ_{p'}` is full and essentially
surjective and `F` is a coherent module on `X` that comes from `X'`, then there is a morphism
`t : Lp^*F ⟶ Rj_*G` with `G` bounded and coherent whose image under `Rp_*` is an isomorphism.

## Main results

* `DCAG.DirectImageLocalization.exists_hom_push_of_closedImmersion`: the morphism `t`, and
  its composite with the truncation of `Rj_*G`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 6.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04CJ and 06XS.

## Tags

derived direct image, closed immersion, Verdier quotient, truncation
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' Y Z V : AlgebraicSpaces B S hS}

/-- The canonical morphism `Lf^*M ⟶ f^*M` is an isomorphism on the top cohomology. -/
theorem isIso_homologyMap_toOrdinaryPullbackSingle (f : Y ⟶ X)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) (d : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ d).map
      (smallEtaleDerivedToOrdinaryPullbackSingle f M d)) :=
  have h := isIso_homologySmallEtaleDerivedModulePullbackSingleMap f M d
  @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso _ d).hom (Iso.isIso_hom _) h

/-- If a morphism of `D^{≤ m}(X)` is an isomorphism on `H^m`, then so is its image under `Lf^*`. -/
theorem isIso_homologyMap_pull_map (f : Y ⟶ X) {E E' : D B S hS X} (φ : E ⟶ E') (m : ℤ)
    (hE : E.IsLE m) (hE' : E'.IsLE m) (hφ : IsIso ((DerivedCategory.homologyFunctor _ m).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor _ m).map ((pull f).map φ)) := by
  have h := homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality f φ m hE hE'
  have h₁ := isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE
  have h₂ := isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap f E' m hE'
  have h₃ := @Functor.map_isIso _ _ _ _ _ _ (modulePullback B S hS f)
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).map φ) hφ
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ (h ▸ IsIso.comp_isIso' h₁ h₃)

/-- A morphism of modules is an isomorphism if it is one on `H^d` after placing it in degree `d`. -/
private theorem isIso_of_isIso_homologyMap_singleFunctor_map
    {M N : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)} (g : M ⟶ N) (d : ℤ)
    (h : IsIso ((DerivedCategory.homologyFunctor _ d).map
      ((DerivedCategory.singleFunctor _ d).map g))) : IsIso g :=
  (NatIso.isIso_map_iff (DerivedCategory.singleFunctorCompHomologyFunctorIso _ d) g).1 h

/-- The adjoint of `Lf^*F ⟶ f^*F` is `F ⟶ f_* f^*F ⟶ Rf_* f^*F`. -/
private theorem homEquiv_toOrdinaryPullbackSingle (f : Y ⟶ X)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :
    (pullPushAdj f).homEquiv _ _ (smallEtaleDerivedToOrdinaryPullbackSingle f F 0) =
      (DerivedCategory.singleFunctor _ 0).map ((modulePullbackAdjunction B S hS f).unit.app F) ≫
        (modulePushforwardSingleToDerived B S hS f).app ((modulePullback B S hS f).obj F) := by
  have h := homEquiv_pullPushAdj_toOrdinary_comp f F _ (𝟙 _)
  have h' := (modulePullbackAdjunction B S hS f).homEquiv_id F
  have h₀ := (congrArg (smallEtaleDerivedToOrdinaryPullbackSingle f F 0 ≫ ·)
    ((DerivedCategory.singleFunctor _ 0).map_id ((modulePullback B S hS f).obj F))).trans
      (Category.comp_id _)
  exact (congrArg _ h₀.symm).trans (h.trans (congrArg (fun k ↦
    (DerivedCategory.singleFunctor _ 0).map k ≫ _) h'))

/-- A module placed in degree `0` lies in `D^{≤ 0}`. -/
theorem isLE_singleFunctor_zero (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :
    ((DerivedCategory.singleFunctor _ 0).obj M).IsLE 0 :=
  inferInstance

/-- For a closed immersion `i` and a module `F` with `F ≅ i_* i^*F`, the adjoint
`F ⟶ Ri_* i^*F` of `Li^*F ⟶ i^*F` is an isomorphism. -/
private theorem isIso_homEquiv_toOrdinaryPullbackSingle (i : X' ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (hF : ((modulePullback B S hS i).obj F).IsQuasicoherentOnSite)
    (hF' : IsIso ((modulePullbackAdjunction B S hS i).unit.app F)) :
    IsIso ((pullPushAdj i).homEquiv _ _ (smallEtaleDerivedToOrdinaryPullbackSingle i F 0)) := by
  have hκ := isIso_modulePushforwardSingleToDerived_app_of_isAffineHom B S hS i
    (isAffineHom_of_isClosedImmersion B S hS i.hom hi) _ hF
  have h' := @Functor.map_isIso _ _ _ _ _ _ (DerivedCategory.singleFunctor _ 0)
    ((modulePullbackAdjunction B S hS i).unit.app F) hF'
  exact (congrArg IsIso (homEquiv_toOrdinaryPullbackSingle i F)).mpr (IsIso.comp_isIso' h' hκ)

/-- For a commutative square `j ≫ p = p' ≫ i`, a morphism `π : j^* p^* F ⟶ p'^* i^* F` of modules is
an isomorphism if it is compatible with an isomorphism `Lp^* ⋙ Lj^* ≅ Li^* ⋙ Lp'^*`. -/
private theorem isIso_of_pull_toOrdinaryPullbackSingle_comp_eq {i : X' ⟶ X} {j : V ⟶ Z} {p : Z ⟶ X}
    {p' : V ⟶ X'} (d : pull p ⋙ pull j ≅ pull i ⋙ pull p')
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (π : (modulePullback B S hS j).obj ((modulePullback B S hS p).obj F) ⟶
      (modulePullback B S hS p').obj ((modulePullback B S hS i).obj F))
    (h : (pull j).map (smallEtaleDerivedToOrdinaryPullbackSingle p F 0) ≫
        smallEtaleDerivedToOrdinaryPullbackSingle j _ 0 ≫
          (DerivedCategory.singleFunctor _ 0).map π =
      d.hom.app _ ≫ (pull p').map (smallEtaleDerivedToOrdinaryPullbackSingle i F 0) ≫
        smallEtaleDerivedToOrdinaryPullbackSingle p' _ 0) : IsIso π := by
  refine isIso_of_isIso_homologyMap_singleFunctor_map π 0
    (Functor.isIso_map_of_comp_eq (DerivedCategory.homologyFunctor _ 0) h ?_ ?_ ?_ ?_ ?_)
  · exact isIso_homologyMap_pull_map j _ 0 (isLE_pull p inferInstance)
      (isLE_singleFunctor_zero _) (isIso_homologyMap_toOrdinaryPullbackSingle p F 0)
  · exact isIso_homologyMap_toOrdinaryPullbackSingle j _ 0
  · exact Functor.map_isIso _ _
  · exact isIso_homologyMap_pull_map p' _ 0 (isLE_pull i inferInstance)
      (isLE_singleFunctor_zero _) (isIso_homologyMap_toOrdinaryPullbackSingle i F 0)
  · exact isIso_homologyMap_toOrdinaryPullbackSingle p' _ 0

/-- Let `p' : V ⟶ X'` be proper with `Φ_{p'}` full and essentially surjective, and let `M` be a
coherent module on `X'`.  Then there are `G ∈ D^b_coh(V)`, an isomorphism `λ : M ≅ Rp'_*G` and
`γ : G ⟶ p'^*M` such that `λ ≫ Rp'_*(γ)` is the adjoint of `Lp'^*M ⟶ p'^*M`. -/
private theorem exists_iso_push_and_comp_map_eq_homEquiv (p' : V ⟶ X')
    (hX' : IsNoetherianSpace X') (hp' : IsProperHom p')
    [(quotientPushTop p' hX' hp').Full] [(quotientPushTop p' hX' hp').EssSurj]
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X'))
    (hM : IsCoherent B S hS X'.1 X'.2 M) :
    ((modulePullback B S hS p').obj M).IsQuasicoherentOnSite ∧
      ∃ (G : D B S hS V) (_ : DbCoh V G)
        (l : (DerivedCategory.singleFunctor _ 0).obj M ≅ (push p').obj G)
        (γ : G ⟶ (DerivedCategory.singleFunctor _ 0).obj ((modulePullback B S hS p').obj M)),
        l.hom ≫ (push p').map γ =
          (pullPushAdj p').homEquiv _ _ (smallEtaleDerivedToOrdinaryPullbackSingle p' M 0) := by
  have hV : IsNoetherianSpace V := BaseChange.isNoetherianSpace_of_isProperHom p' hX' hp'
  have hK : IsCoherent B S hS V.1 V.2 ((modulePullback B S hS p').obj M) :=
    isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS p' hV.2.2 M hM
  obtain ⟨G, hG, l, γ, hl⟩ := exists_iso_push_and_comp_map_eq p' hX' hp' isClosed_univ
    (N := (DerivedCategory.singleFunctor _ 0).obj M)
    (A := (DerivedCategory.singleFunctor _ 0).obj ((modulePullback B S hS p').obj M))
    ⟨(BaseChange.dbCoh_iff_of_isNoetherian hX' _).2 (BaseChange.dbCohC_singleFunctor_obj hM),
      Set.subset_univ _⟩
    ⟨(BaseChange.dbCoh_iff_of_isNoetherian hV _).2 (BaseChange.dbCohC_singleFunctor_obj hK),
      Set.subset_univ _⟩
    ((pullPushAdj p').homEquiv _ _ (smallEtaleDerivedToOrdinaryPullbackSingle p' M 0))
  exact ⟨hK.toIsQuasicoherentOnSite, G, hG.1, l, γ, hl⟩

/-- **Theorem 6.6** (`thm:ascent`), the construction of `t : Lp^*M ⟶ Rj_*G`: consider a commutative
square `j ≫ p = p' ≫ i` with closed immersions `i` and `j`, a proper morphism `p'` for which
`Φ_{p'}` is full and essentially surjective, and a coherent module `F` with `F ≅ i_* i^*F` at which
the unit of `Lp^* ⊣ Rp_*` is an isomorphism.  Then there are `G ∈ D^b_coh(V)` and
`t : Lp^*F ⟶ Rj_*G` with `Rp_*(t)` an isomorphism, and `t` followed by a morphism from `Rj_*G` to a
module `j_*K` is `Lp^*F ⟶ p^*F` followed by `π : p^*F ⟶ j_*K` (Equation (`eq:ascent-surjection`)),
where the adjoint `j^* p^*F ⟶ K` of `π` is an isomorphism. -/
theorem exists_hom_push_of_closedImmersion {i : X' ⟶ X} {j : V ⟶ Z} {p : Z ⟶ X} {p' : V ⟶ X'}
    (w : j ≫ p = p' ≫ i) (hj : IsClosedImmersion B S hS j.hom) (hi : IsClosedImmersion B S hS i.hom)
    (hX' : IsNoetherianSpace X') (hp' : IsProperHom p')
    [(quotientPushTop p' hX' hp').Full] [(quotientPushTop p' hX' hp').EssSurj]
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (hF : IsCoherent B S hS X.1 X.2 F)
    (hF' : IsIso ((modulePullbackAdjunction B S hS i).unit.app F))
    (hη : IsIso ((pullPushAdj p).unit.app ((DerivedCategory.singleFunctor _ 0).obj F))) :
    ∃ (G : D B S hS V) (_ : DbCoh V G)
      (t : (pull p).obj ((DerivedCategory.singleFunctor _ 0).obj F) ⟶ (push j).obj G)
      (K : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS V))
      (π : (modulePullback B S hS p).obj F ⟶ (modulePushforward B S hS j).obj K)
      (g : (push j).obj G ⟶
        (DerivedCategory.singleFunctor _ 0).obj ((modulePushforward B S hS j).obj K)),
      IsIso ((push p).map t) ∧ t ≫ g =
        smallEtaleDerivedToOrdinaryPullbackSingle p F 0 ≫
          (DerivedCategory.singleFunctor _ 0).map π ∧
      IsIso (((modulePullbackAdjunction B S hS j).homEquiv _ _).symm π) := by
  have hM := isCoherent_modulePullback_of_hasEtaleLocalProperty B S hS i hX'.2.2 F hF
  obtain ⟨hK, G, hG, l, γ, hl⟩ := exists_iso_push_and_comp_map_eq_homEquiv p' hX' hp' _ hM
  have hκ := isIso_modulePushforwardSingleToDerived_app_of_isAffineHom B S hS j
    (isAffineHom_of_isClosedImmersion B S hS j.hom hj) _ hK
  let u := (pullPushAdj i).homEquiv _ _ (smallEtaleDerivedToOrdinaryPullbackSingle i F 0)
  have hu : IsIso u :=
    isIso_homEquiv_toOrdinaryPullbackSingle i hi F hM.toIsQuasicoherentOnSite hF'
  let φ : push p' ⋙ push i ≅ push j ⋙ push p := (BaseChange.canonicalPushComp p' i).symm ≪≫
    eqToIso (congrArg (fun k ↦ push k) w.symm) ≪≫ BaseChange.canonicalPushComp j p
  let t := ((pullPushAdj p).homEquiv _ _).symm (u ≫ (push i).map l.hom ≫ φ.hom.app G)
  have ht : IsIso ((push p).map t) :=
    (pullPushAdj p).isIso_map_homEquiv_symm _
      (IsIso.comp_isIso' hu (IsIso.comp_isIso' (((push i).mapIso l).isIso_hom)
        ((φ.app G).isIso_hom))) hη
  obtain ⟨κ, -, hκ'⟩ := hκ.out
  let g := (push j).map γ ≫ κ
  have hg : g ≫ (modulePushforwardSingleToDerived B S hS j).app _ = (push j).map γ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ').trans (Category.comp_id _))
  have hL := isLE_pull p (E := (DerivedCategory.singleFunctor _ 0).obj F) (m := 0) inferInstance
  obtain ⟨π, hπ⟩ := DerivedCategory.exists_comp_singleFunctor_map_eq 0
    (smallEtaleDerivedToOrdinaryPullbackSingle p F 0)
    (isIso_homologyMap_toOrdinaryPullbackSingle p F 0) (t ≫ g)
  refine ⟨G, hG, t, _, π, g, ht, hπ.symm, ?_⟩
  obtain ⟨π', rfl⟩ := ((modulePullbackAdjunction B S hS j).homEquiv _ _).surjective π
  rw [Equiv.symm_apply_apply]
  obtain ⟨d, hd⟩ := (pullPushAdj i).exists_iso_map_comp_eq_of_square (pullPushAdj p')
    (pullPushAdj p) (pullPushAdj j) φ hl hπ hg (homEquiv_pullPushAdj_toOrdinary_comp j _ _ π')
  exact isIso_of_pull_toOrdinaryPullbackSingle_comp_eq d F π' hd

end DCAG.DirectImageLocalization
