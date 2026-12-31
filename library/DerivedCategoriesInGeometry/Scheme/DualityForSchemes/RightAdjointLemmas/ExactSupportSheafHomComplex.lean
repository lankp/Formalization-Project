/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportSheafHomComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportPushforwardInternalHom
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.RealizationComparison
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The internal Hom complex along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of ringed spaces with `𝒪_Z` a quotient of `i⁻¹𝒪_X`. For
complexes `M` of `𝒪_Z`-modules and `I` of `𝒪_X`-modules there is an isomorphism
`i_* ℋom^•_Z(M, ℋom(𝒪_Z, I)) ≅ ℋom^•_X(i_* M, I)` of complexes, natural in `I`. It comes from the
isomorphism `ℋom_X(i_* N, -) ≅ i_* ℋom_Z(N, ℋom(𝒪_Z, -))` for modules.

## Main definitions

Both are in the namespace `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

* `pushforwardSheafHomRealization`: the sections of `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I))` are those of the
  internal Hom complex.
* `pushforwardSheafHomComplexIso`: the isomorphism of complexes.

## Main results

* `DCAG.SheafOfModules.SheafHomComplex.hom_ext_sections`: a morphism of internal Hom complexes is
  determined on sections.
* `pushforwardSheafHomComplexIso_natural_right`: the isomorphism is natural in `I`.

## Implementation notes

The local reducibility attributes identify the two forms of the structure sheaf, as a sheaf of rings
and as a sheaf of commutative rings.

## References

* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 0A8S](https://stacks.math.columbia.edu/tag/0A8S)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open CochainComplex CochainComplex.HomComplex

universe u

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.pushforward
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget
  TopCat.Sheaf
  structureSheafRing
  RingedSpaceModuleAdjunction.modulePushforward
  _root_.internalHom
  _root_.internalHomObj
  _root_.restrFun
  _root_.ORestr
  DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor

attribute [local instance_reducible] AlgebraicGeometry.SheafedSpace.sheaf

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- Two morphisms between internal Hom complexes are equal if they agree on sections over all open
sets. -/
theorem SheafHomComplex.hom_ext_sections
    {K I K' I' : CochainComplex (StructureSheafModules Rc) ℤ}
    (H : SheafHomComplex Rc K I) (H' : SheafHomComplex Rc K' I') (a b : H.obj ⟶ H'.obj)
    (hab : ∀ (U : Opens X) (n : ℤ) (s : (H.obj.X n).val.obj (op U)),
      AddCommGrpCat.Hom.hom ((H'.sectionsIso U).hom.f n) ((a.f n).val.app (op U) s) =
        AddCommGrpCat.Hom.hom ((H'.sectionsIso U).hom.f n) ((b.f n).val.app (op U) s)) :
    a = b :=
  HomologicalComplex.hom_ext a b fun n ↦ hom_ext Rc H' fun U s ↦ hab U n s

/-- Two morphisms between internal Hom complexes that are both given by `z ↦ g ≫ z ≫ f` on sections
are equal. -/
theorem SheafHomComplex.eq_of_isInducedMap
    {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ} (g : K' ⟶ K) (f : I' ⟶ I)
    (H : SheafHomComplex Rc K I') (H' : SheafHomComplex Rc K' I) {a b : H.obj ⟶ H'.obj}
    (ha : SheafHomComplex.IsInducedMap Rc g f H H' a)
    (hb : SheafHomComplex.IsInducedMap Rc g f H H' b) : a = b :=
  SheafHomComplex.hom_ext_sections Rc H H' a b fun U n s ↦
    Cochain.ext _ _ fun p q hpq ↦ (ha U n p q hpq s).trans (hb U n p q hpq s).symm

/-- The morphism of internal Hom complexes given by `g` and `f` on a ringed space is that on the
ringed site. -/
theorem sheafHomComplexMap_eq_homMap
    {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ} (g : K' ⟶ K) (f : I' ⟶ I) :
    sheafHomComplexMap Rc g f =
      AlgebraicGeometry.RingedSite.homMap (ringedSite Rc) g f :=
  SheafHomComplex.eq_of_isInducedMap Rc g f (sheafHomComplex Rc K I') (sheafHomComplex Rc K' I)
    (sheafHomComplexMap_isInduced Rc g f) fun U n p q hpq s ↦
      AlgebraicGeometry.RingedSite.sectionsIso_homMap_v (ringedSite Rc) g f U n p q hpq s

end DCAG.SheafOfModules

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

open DCAG.SheafOfModules DCAG.SheafOfModules.InternalHom

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The preimage in `Z` of an open subset of `X`. -/
abbrev openPreimage (U : Opens S.X) : Opens S.Z := (opensMap S.i).obj U

/-- Preimages preserve inclusions. -/
theorem openPreimage_le_openPreimage {U V : Opens S.X} (hVU : V ≤ U) :
    S.openPreimage V ≤ S.openPreimage U :=
  leOfHom ((opensMap S.i).map (homOfLE hVU))

/-- The bijection between morphisms `(i_* N)|_U ⟶ F|_U` and morphisms
`N|_{i⁻¹U} ⟶ ℋom(𝒪_Z, F)|_{i⁻¹U}`. -/
def sliceEquiv (N : SheafOfModules.{u} (structureSheafRing S.Z))
    (F : SheafOfModules.{u} (structureSheafRing S.X)) (U : Opens S.X) :
    (((modulePushforward S.i).obj N).over U ⟶ F.over U) ≃+
      (N.over (S.openPreimage U) ⟶
        (S.sheafHomExactSupport.obj F).over (S.openPreimage U)) where
  toFun w := ⟨(((S.pushforwardInternalHomIso N).hom.app F).val.app (op U)).hom w.val⟩
  invFun z := ⟨(((S.pushforwardInternalHomIso N).inv.app F).val.app (op U)).hom z.val⟩
  left_inv w := SheafOfModules.hom_ext <|
    congrArg (fun t : _ ⟶ _ ↦ (t.val.app (op U)).hom w.val)
      ((S.pushforwardInternalHomIso N).hom_inv_id_app F)
  right_inv z := SheafOfModules.hom_ext <|
    congrArg (fun t : _ ⟶ _ ↦ (t.val.app (op U)).hom z.val)
      ((S.pushforwardInternalHomIso N).inv_hom_id_app F)
  map_add' w w' := SheafOfModules.hom_ext <|
    map_add (((S.pushforwardInternalHomIso N).hom.app F).val.app (op U)).hom w.val w'.val

/-- The inverse of `sliceEquiv` maps postcomposition with `ℋom(𝒪_Z, f)` to postcomposition with `f`.
-/
theorem sliceEquiv_symm_comp
    (N : SheafOfModules.{u} (structureSheafRing S.Z))
    {F F' : SheafOfModules.{u} (structureSheafRing S.X)} (f : F ⟶ F') (U : Opens S.X)
    (z : N.over (S.openPreimage U) ⟶
      (S.sheafHomExactSupport.obj F).over (S.openPreimage U)) :
    (S.sliceEquiv N F' U).symm
        (z ≫ (S.sheafHomExactSupport.map f).over (S.openPreimage U)) =
      (S.sliceEquiv N F U).symm z ≫ f.over U :=
  SheafOfModules.hom_ext <|
    congrArg (fun t : _ ⟶ _ ↦ (t.val.app (op U)).hom z.val)
      ((S.pushforwardInternalHomIso N).inv.naturality f)

/-- The inverse of `sliceEquiv` maps precomposition with `g` to precomposition with `i_* g`. -/
theorem sliceEquiv_symm_precomp
    {N N' : SheafOfModules.{u} (structureSheafRing S.Z)} (g : N ⟶ N')
    (F : SheafOfModules.{u} (structureSheafRing S.X)) (U : Opens S.X)
    (z : N'.over (S.openPreimage U) ⟶
      (S.sheafHomExactSupport.obj F).over (S.openPreimage U)) :
    (S.sliceEquiv N F U).symm (g.over (S.openPreimage U) ≫ z) =
      ((modulePushforward S.i).map g).over U ≫ (S.sliceEquiv N' F U).symm z :=
  SheafOfModules.hom_ext
    (congrArg (fun t : _ ⟶ _ ↦ (t.val.app (op U)).hom z.val)
      (S.pushforwardInternalHomIso_inv_app_natural g F)).symm

/-- The inverse of `sliceEquiv` commutes with signs. -/
theorem sliceEquiv_symm_units_smul
    (N : SheafOfModules.{u} (structureSheafRing S.Z))
    (F : SheafOfModules.{u} (structureSheafRing S.X))
    (U : Opens S.X) (c : ℤˣ)
    (z : N.over (S.openPreimage U) ⟶
      (S.sheafHomExactSupport.obj F).over (S.openPreimage U)) :
    (S.sliceEquiv N F U).symm (c • z) = c • (S.sliceEquiv N F U).symm z := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-- The inverse isomorphism on sections commutes with restriction to a smaller open set. -/
theorem inv_app_app_restrict
    (N : SheafOfModules.{u} (structureSheafRing S.Z))
    (F : SheafOfModules.{u} (structureSheafRing S.X))
    {U V : Opens S.X} (hVU : V ≤ U)
    (zU : ((modulePushforward S.i).obj
      ((DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor.{u, u, u, u}
        (Opens.grothendieckTopology S.Z.carrier) S.Z.sheaf N).obj
          (S.sheafHomExactSupport.obj F))).val.obj (op U))
    (zV : ((modulePushforward S.i).obj
      ((DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor.{u, u, u, u}
        (Opens.grothendieckTopology S.Z.carrier) S.Z.sheaf N).obj
          (S.sheafHomExactSupport.obj F))).val.obj (op V))
    (hz : (((modulePushforward S.i).obj
      ((DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor.{u, u, u, u}
        (Opens.grothendieckTopology S.Z.carrier) S.Z.sheaf N).obj
          (S.sheafHomExactSupport.obj F))).val.map (homOfLE hVU).op) zU = zV)
    {W : Opens S.X} (hWV : W ≤ V)
    (x : ((modulePushforward S.i).obj N).val.obj (op W)) :
    PresheafOfModules.Hom.app ((((S.pushforwardInternalHomIso N).inv.app F).val.app (op U)) zU)
        (op (Over.mk (homOfLE (le_trans hWV hVU)))) x =
      PresheafOfModules.Hom.app ((((S.pushforwardInternalHomIso N).inv.app F).val.app (op V)) zV)
        (op (Over.mk (homOfLE hWV))) x := by
  subst hz
  refine Eq.trans ?_ (congrArg
    (fun t : _ ⟶ _ ↦ PresheafOfModules.Hom.app t (op (Over.mk (homOfLE hWV))) x)
      (PresheafOfModules.naturality_apply ((S.pushforwardInternalHomIso N).inv.app F).val
        (homOfLE hVU).op zU)).symm
  exact (DCAG.SheafOfModules.internalHom_map_app_apply S.X.sheaf.obj
    ((modulePushforward S.i).obj N).val F.val (homOfLE hVU).op _
    (op (Over.mk (homOfLE hWV))) x).symm

/-- The inverse isomorphism on sections is linear over `𝒪_X(U)`. -/
theorem inv_app_app_smul
    (N : SheafOfModules.{u} (structureSheafRing S.Z))
    (F : SheafOfModules.{u} (structureSheafRing S.X))
    (U : Opens S.X) (r : (structureSheafRing S.X).obj.obj (op U))
    (zr z : ((modulePushforward S.i).obj
      ((DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor.{u, u, u, u}
        (Opens.grothendieckTopology S.Z.carrier) S.Z.sheaf N).obj
          (S.sheafHomExactSupport.obj F))).val.obj (op U))
    (hz : zr = r • z)
    {W : Opens S.X} (hWU : W ≤ U) (x : ((modulePushforward S.i).obj N).val.obj (op W)) :
    PresheafOfModules.Hom.app ((((S.pushforwardInternalHomIso N).inv.app F).val.app (op U)) zr)
        (op (Over.mk (homOfLE hWU))) x =
      (structureSheafRing S.X).obj.map (homOfLE hWU).op r •
        PresheafOfModules.Hom.app ((((S.pushforwardInternalHomIso N).inv.app F).val.app (op U)) z)
          (op (Over.mk (homOfLE hWU))) x := by
  subst hz
  exact congrArg (fun t : _ ⟶ _ ↦ PresheafOfModules.Hom.app t (op (Over.mk (homOfLE hWU))) x)
    ((((S.pushforwardInternalHomIso N).inv.app F).val.app (op U)).hom.map_smul r z)

section Complexes

variable (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
  (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ)

/-- The bijection between cochains `M|_{i⁻¹U} ⟶ ℋom(𝒪_Z, I)|_{i⁻¹U}` and cochains
`(i_* M)|_U ⟶ I|_U` of degree `n`. -/
def cochainEquiv (U : Opens S.X) (n : ℤ) :
    Cochain (restrictComplex S.Z.sheaf M (S.openPreimage U))
        (restrictComplex S.Z.sheaf
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
          (S.openPreimage U)) n ≃+
      Cochain (restrictComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U)
        (restrictComplex S.X.sheaf I U) n where
  toFun z := Cochain.mk fun p q hpq ↦ (S.sliceEquiv (M.X p) (I.X q) U).symm (z.v p q hpq)
  invFun w := Cochain.mk fun p q hpq ↦ S.sliceEquiv (M.X p) (I.X q) U (w.v p q hpq)
  left_inv z := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    exact (S.sliceEquiv (M.X p) (I.X q) U).apply_symm_apply (z.v p q hpq)
  right_inv w := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    exact (S.sliceEquiv (M.X p) (I.X q) U).symm_apply_apply (w.v p q hpq)
  map_add' z z' := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    exact map_add (S.sliceEquiv (M.X p) (I.X q) U).symm (z.v p q hpq) (z'.v p q hpq)

/-- The components of `cochainEquiv` are given by `sliceEquiv`. -/
theorem cochainEquiv_apply_v (U : Opens S.X) (n : ℤ)
    (z : Cochain (restrictComplex S.Z.sheaf M (S.openPreimage U))
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)) n) (p q : ℤ) (hpq : p + n = q) :
    (S.cochainEquiv M I U n z).v p q hpq =
      (S.sliceEquiv (M.X p) (I.X q) U).symm (z.v p q hpq) :=
  rfl

/-- The inverse of `sliceEquiv` maps postcomposition with the differential of `ℋom(𝒪_Z, I)` to
postcomposition with that of `I`. -/
theorem sliceEquiv_symm_comp_d (U : Opens S.X) (p q' q : ℤ)
    (z : (restrictComplex S.Z.sheaf M (S.openPreimage U)).X p ⟶
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)).X q') :
    (S.sliceEquiv (M.X p) (I.X q) U).symm
        (z ≫ (restrictComplex S.Z.sheaf
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
          (S.openPreimage U)).d q' q) =
      (S.sliceEquiv (M.X p) (I.X q') U).symm z ≫ (restrictComplex S.X.sheaf I U).d q' q :=
  S.sliceEquiv_symm_comp (M.X p) (I.d q' q) U z

/-- The inverse of `sliceEquiv` maps precomposition with the differential of `M` to precomposition
with that of `i_* M`. -/
theorem sliceEquiv_symm_precomp_d (U : Opens S.X) (p p' q : ℤ)
    (z : (restrictComplex S.Z.sheaf M (S.openPreimage U)).X p' ⟶
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)).X q) :
    (S.sliceEquiv (M.X p) (I.X q) U).symm
        ((restrictComplex S.Z.sheaf M (S.openPreimage U)).d p p' ≫ z) =
      (restrictComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U).d p p' ≫
        (S.sliceEquiv (M.X p') (I.X q) U).symm z :=
  S.sliceEquiv_symm_precomp (M.d p p') (I.X q) U z

/-- The inverse of `sliceEquiv` is additive on morphisms between terms of the restricted complexes.
-/
private theorem sliceEquiv_symm_add (U : Opens S.X) (p q : ℤ)
    (z z' : (restrictComplex S.Z.sheaf M (S.openPreimage U)).X p ⟶
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)).X q) :
    (S.sliceEquiv (M.X p) (I.X q) U).symm (z + z') =
      (S.sliceEquiv (M.X p) (I.X q) U).symm z + (S.sliceEquiv (M.X p) (I.X q) U).symm z' :=
  map_add (S.sliceEquiv (M.X p) (I.X q) U).symm z z'

/-- The inverse of `sliceEquiv` commutes with signs on morphisms between terms of the restricted
complexes. -/
private theorem sliceEquiv_symm_units_smul_restrict (U : Opens S.X) (p q : ℤ) (c : ℤˣ)
    (z : (restrictComplex S.Z.sheaf M (S.openPreimage U)).X p ⟶
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)).X q) :
    (S.sliceEquiv (M.X p) (I.X q) U).symm (c • z) =
      c • (S.sliceEquiv (M.X p) (I.X q) U).symm z :=
  S.sliceEquiv_symm_units_smul (M.X p) (I.X q) U c z

/-- The bijections `cochainEquiv` commute with the differential. -/
theorem cochainEquiv_δ (U : Opens S.X) (n m : ℤ) (hnm : n + 1 = m)
    (z : Cochain (restrictComplex S.Z.sheaf M (S.openPreimage U))
      (restrictComplex S.Z.sheaf
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
        (S.openPreimage U)) n) :
    S.cochainEquiv M I U m (δ n m z) = δ n m (S.cochainEquiv M I U n z) := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  have hA : (S.sliceEquiv (M.X p) (I.X q) U).symm
        (z.v p (q - 1) (by lia) ≫
          (restrictComplex S.Z.sheaf
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
            (S.openPreimage U)).d (q - 1) q) =
      (S.cochainEquiv M I U n z).v p (q - 1) (by lia) ≫
        (restrictComplex S.X.sheaf I U).d (q - 1) q :=
    (S.sliceEquiv_symm_comp_d M I U p (q - 1) q (z.v p (q - 1) (by lia))).trans
      (congrArg (fun t ↦ t ≫ (restrictComplex S.X.sheaf I U).d (q - 1) q)
        (S.cochainEquiv_apply_v M I U n z p (q - 1) (by lia)).symm)
  have hB : (S.sliceEquiv (M.X p) (I.X q) U).symm
        ((restrictComplex S.Z.sheaf M (S.openPreimage U)).d p (p + 1) ≫
          z.v (p + 1) q (by lia)) =
      (restrictComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U).d
            p (p + 1) ≫
        (S.cochainEquiv M I U n z).v (p + 1) q (by lia) :=
    (S.sliceEquiv_symm_precomp_d M I U p (p + 1) q (z.v (p + 1) q (by lia))).trans
      (congrArg (fun t ↦ (restrictComplex S.X.sheaf
            (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U).d
              p (p + 1) ≫ t)
        (S.cochainEquiv_apply_v M I U n z (p + 1) q (by lia)).symm)
  rw [S.cochainEquiv_apply_v M I U m (δ n m z) p q hpq,
    δ_v n m hnm z p q hpq (q - 1) (p + 1) rfl rfl,
    δ_v n m hnm (S.cochainEquiv M I U n z) p q hpq (q - 1) (p + 1) rfl rfl,
    S.sliceEquiv_symm_add M I U p q,
    S.sliceEquiv_symm_units_smul_restrict M I U p q]
  exact congrArg₂ (fun s t ↦ s + m.negOnePow • t) hA hB

/-- The complex `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I))`. -/
abbrev pushforwardSheafHomObj : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ :=
  ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).obj

/-- The sections over `U` of `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I))` in degree `n` are the cochains
`(i_* M)|_U ⟶ I|_U` of degree `n`. -/
def pushforwardSectionsIsoApp (U : Opens S.X) (n : ℤ) :
    (DCAG.SheafOfModules.sectionComplex S.X.sheaf (S.pushforwardSheafHomObj M I) U).X n ≅
      ((DCAG.SheafOfModules.restrictComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U).HomComplex
        (DCAG.SheafOfModules.restrictComplex S.X.sheaf I U)).X n :=
  HomologicalComplex.Hom.isoApp
      ((DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).sectionsIso
          (S.openPreimage U)) n ≪≫
    { hom := AddCommGrpCat.ofHom (S.cochainEquiv M I U n).toAddMonoidHom
      inv := AddCommGrpCat.ofHom (S.cochainEquiv M I U n).symm.toAddMonoidHom
      hom_inv_id := by
        ext z
        exact (S.cochainEquiv M I U n).symm_apply_apply z
      inv_hom_id := by
        ext z
        exact (S.cochainEquiv M I U n).apply_symm_apply z }

/-- The sections over `U` of `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I))` are the Hom complex of `(i_* M)|_U` and
`I|_U`. -/
def pushforwardSectionsIso (U : Opens S.X) :
    DCAG.SheafOfModules.sectionComplex S.X.sheaf (S.pushforwardSheafHomObj M I) U ≅
      (DCAG.SheafOfModules.restrictComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) U).HomComplex
        (DCAG.SheafOfModules.restrictComplex S.X.sheaf I U) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ S.pushforwardSectionsIsoApp M I U n) (by
    intro n m hnm
    ext s
    have hz := congrArg (fun t : _ ⟶ _ ↦ AddCommGrpCat.Hom.hom t s)
      (((DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).sectionsIso
          (S.openPreimage U)).hom.comm n m)
    exact (S.cochainEquiv_δ M I U n m hnm _).symm.trans
      (congrArg (S.cochainEquiv M I U m) hz))

/-- The component at `(p, q)` of the cochain that `pushforwardSectionsIso` attaches to a section. -/
theorem pushforwardSectionsIso_hom_f_apply_v (U : Opens S.X) (n : ℤ)
    (s : ((S.pushforwardSheafHomObj M I).X n).val.obj (op U)) (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom ((S.pushforwardSectionsIso M I U).hom.f n) s).v p q hpq =
      (S.sliceEquiv (M.X p) (I.X q) U).symm
        ((AddCommGrpCat.Hom.hom
          (((DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              I)).sectionsIso (S.openPreimage U)).hom.f n) s).v p q hpq) :=
  rfl

/-- The complex `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I))` has the sections of `ℋom^•_X(i_* M, I)`, compatibly
with restriction and scalars. -/
def pushforwardSheafHomRealization :
    DCAG.SheafOfModules.SheafHomComplex S.X.sheaf
      (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I where
  obj := S.pushforwardSheafHomObj M I
  sectionsIso U := S.pushforwardSectionsIso M I U
  restrict_natural := by
    intro U V hVU n p q hpq s W hWV x
    rw [S.pushforwardSectionsIso_hom_f_apply_v M I U n s p q hpq,
      S.pushforwardSectionsIso_hom_f_apply_v M I V n _ p q hpq]
    refine S.inv_app_app_restrict (M.X p) (I.X q) hVU _ _ ?_ hWV x
    apply PresheafOfModules.hom_ext
    intro W'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).restrict_natural
        (S.openPreimage_le_openPreimage hVU) n p q hpq s (leOfHom W'.unop.hom) y
  smul_natural := by
    intro U r n p q hpq s W hWU x
    rw [S.pushforwardSectionsIso_hom_f_apply_v M I U n (r • s) p q hpq,
      S.pushforwardSectionsIso_hom_f_apply_v M I U n s p q hpq]
    refine S.inv_app_app_smul (M.X p) (I.X q) U r _ _ ?_ hWU x
    apply PresheafOfModules.hom_ext
    intro W'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).smul_natural
        (S.openPreimage U) ((structureSheafHom S.i).hom.app (op U) r) n p q hpq s
        (leOfHom W'.unop.hom) y

end Complexes

/-- The isomorphism `i_* ℋom^•_Z(M, ℋom(𝒪_Z, I)) ≅ ℋom^•_X(i_* M, I)` ([Stacks, Tag 0E2I]). -/
def pushforwardSheafHomComplexIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) :
    S.pushforwardSheafHomObj M I ≅
      (DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
        (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I).obj :=
  isoOfRealizations S.X.sheaf (S.pushforwardSheafHomRealization M I)
    (DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
      (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I)

/-- On sections, `pushforwardSheafHomComplexIso` is `pushforwardSectionsIso`. -/
theorem pushforwardSheafHomComplexIso_sections
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) (U : Opens S.X) (n : ℤ)
    (s : ((S.pushforwardSheafHomObj M I).X n).val.obj (op U)) :
    AddCommGrpCat.Hom.hom
        (((DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
            I).sectionsIso U).hom.f n)
        (((S.pushforwardSheafHomComplexIso M I).hom.f n).val.app (op U) s) =
      AddCommGrpCat.Hom.hom ((S.pushforwardSectionsIso M I U).hom.f n) s :=
  isoOfRealizations_sectionsIso S.X.sheaf (S.pushforwardSheafHomRealization M I) _ U n s

/-- The component at `(p, q)` of the cochain that `pushforwardSheafHomComplexIso` attaches to a
section. -/
theorem pushforwardSheafHomComplexIso_sections_v
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) (U : Opens S.X) (n : ℤ)
    (s : ((S.pushforwardSheafHomObj M I).X n).val.obj (op U)) (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom
        (((DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
            I).sectionsIso U).hom.f n)
        (((S.pushforwardSheafHomComplexIso M I).hom.f n).val.app (op U) s)).v p q hpq =
      (S.sliceEquiv (M.X p) (I.X q) U).symm
        ((AddCommGrpCat.Hom.hom
          (((DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              I)).sectionsIso (S.openPreimage U)).hom.f n) s).v p q hpq) := by
  rw [S.pushforwardSheafHomComplexIso_sections M I U n s]
  exact S.pushforwardSectionsIso_hom_f_apply_v M I U n s p q hpq

/-- `pushforwardSheafHomComplexIso_sections_v` for the image of a section under the direct image of
a morphism of internal Hom complexes on `Z`. -/
theorem pushforwardSheafHomComplexIso_sections_v_comp
    (M₀ M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I₀ I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ)
    (ψ : (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M₀
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I₀)).obj ⟶
      (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).obj)
    (U : Opens S.X) (n : ℤ) (s : ((S.pushforwardSheafHomObj M₀ I₀).X n).val.obj (op U))
    (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom
        (((DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
            I).sectionsIso U).hom.f n)
        (((((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ ≫
            (S.pushforwardSheafHomComplexIso M I).hom).f n).val.app (op U) s)).v p q hpq =
      (S.sliceEquiv (M.X p) (I.X q) U).symm
        ((AddCommGrpCat.Hom.hom
          (((DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              I)).sectionsIso (S.openPreimage U)).hom.f n)
          ((ψ.f n).val.app (op (S.openPreimage U)) s)).v p q hpq) :=
  S.pushforwardSheafHomComplexIso_sections_v M I U n
    (((((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ).f n).val.app
      (op U) s) p q hpq

/-- The isomorphism `pushforwardSheafHomComplexIso` is natural in `M` and `I`. -/
private theorem pushforwardSheafHomComplexIso_natural
    {M M' : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ}
    {I I' : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (g : M' ⟶ M)
    (f : I ⟶ I') :
    (S.pushforwardSheafHomComplexIso M I).hom ≫
        DCAG.SheafOfModules.sheafHomComplexMap S.X.sheaf
          (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map g) f =
      ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (DCAG.SheafOfModules.sheafHomComplexMap S.Z.sheaf g
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (S.pushforwardSheafHomComplexIso M' I').hom := by
  refine DCAG.SheafOfModules.SheafHomComplex.eq_of_isInducedMap S.X.sheaf
    (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map g) f
    (S.pushforwardSheafHomRealization M I)
    (DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
      (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M') I') ?_ ?_
  · intro U n p q hpq s
    have hstep := DCAG.SheafOfModules.sheafHomComplexMap_isInduced S.X.sheaf
      (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map g) f U n p q
      hpq (((S.pushforwardSheafHomComplexIso M I).hom.f n).val.app (op U) s)
    rw [S.pushforwardSheafHomComplexIso_sections M I U n s] at hstep
    exact hstep
  · intro U n p q hpq s
    have hZ := DCAG.SheafOfModules.sheafHomComplexMap_isInduced S.Z.sheaf g
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      (S.openPreimage U) n p q hpq s
    refine Eq.trans (S.pushforwardSheafHomComplexIso_sections_v_comp M M' I I'
      (DCAG.SheafOfModules.sheafHomComplexMap S.Z.sheaf g
        ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
      U n s p q hpq) ?_
    rw [hZ, S.sliceEquiv_symm_precomp]
    exact congrArg _ (S.sliceEquiv_symm_comp (M.X p) (f.f q) U _)

/-- The isomorphism `pushforwardSheafHomComplexIso` is natural in `I`. -/
theorem pushforwardSheafHomComplexIso_natural_right
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    {I I' : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (f : I ⟶ I') :
    (S.pushforwardSheafHomComplexIso M I).hom ≫
        DCAG.SheafOfModules.sheafHomComplexMap S.X.sheaf
          (𝟙 (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) f =
      ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (DCAG.SheafOfModules.sheafHomComplexMap S.Z.sheaf (𝟙 M)
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (S.pushforwardSheafHomComplexIso M I').hom := by
  have := S.pushforwardSheafHomComplexIso_natural (𝟙 M) f
  rwa [CategoryTheory.Functor.map_id] at this

/-- The isomorphism `pushforwardSheafHomComplexIso` is natural in `I`, for the morphisms of internal
Hom complexes on the ringed sites. -/
theorem pushforwardSheafHomComplexIso_natural_right_homMap
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    {I I' : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (f : I ⟶ I') :
    ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (AlgebraicGeometry.RingedSite.homMap (DCAG.SheafOfModules.ringedSite S.Z.sheaf)
            (𝟙 M) ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (S.pushforwardSheafHomComplexIso M I').hom =
      (S.pushforwardSheafHomComplexIso M I).hom ≫
        AlgebraicGeometry.RingedSite.homMap (DCAG.SheafOfModules.ringedSite S.X.sheaf)
          (𝟙 (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) f := by
  rw [← DCAG.SheafOfModules.sheafHomComplexMap_eq_homMap,
    ← DCAG.SheafOfModules.sheafHomComplexMap_eq_homMap]
  exact (S.pushforwardSheafHomComplexIso_natural_right M f).symm

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end
