/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeUnitSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeAffineBaseCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackSingleTor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardStalkTorVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardUnitComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.SheavesOfModules.ProjectionFormula.BaseChangeSquare
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.LimitsOfSchemes.SingleBaseChangeStep

/-!
# Tor independent base change

Let `X' = X ×_S S'` be a Cartesian square of schemes with `f : X ⟶ S` quasi-compact and
quasi-separated, and `X`, `S'` Tor independent over `S`. The base change map `Lg^*Rf_*K ⟶
Rf'_*L(g')^*K` is an isomorphism for every `K` in `D(𝒪_X)` with quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.isIso_derivedBaseChangeMap_singleUnit`: for `g` affine, `Lf^*Rg_*𝒪_{S'} ⟶
  Rg'_*Lf'^*𝒪_{S'}` is an isomorphism.
* `AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent`: the statement for schemes.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.AlgebraicGeometry.TopDegreeBaseChange
open DCAG.AlgebraicGeometry.AffineBaseChange
open DCAG.Cohomology.DerivedProjectionFormula (singleUnit)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)
open DCAG.Cohomology.DerivedBaseChange (derivedBaseChangeMap derivedBaseChangeMap_adjoint
  derivedPullbackCompIsoLeft)

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-! ### The ordinary comparison, transposed -/

/-- The transpose under `g'^* ⊣ g'_*` of the comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}` is
`g'^*f^*g_*𝒪_{S'} ≅ f'^*g^*g_*𝒪_{S'} ⟶ f'^*𝒪_{S'} ≅ 𝒪_{X'}`. -/
theorem homEquiv_symm_pullbackPushforwardUnitHom (w : g' ≫ f = f' ≫ g) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _).symm
        (pullbackPushforwardUnitHom w) =
      (DCAG.Modules.pullbackSquareIso g g' f f' w.symm).hom.app
          ((Scheme.Modules.pushforward g).obj (unitObj S')) ≫
        (Scheme.Modules.pullback f').map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app (unitObj S')) ≫
        (pullbackUnitIso f').hom := by
  rw [pullbackPushforwardUnitHom_eq_baseChangeNatTrans w,
    Adjunction.homEquiv_naturality_right_symm, ← DCAG.Modules.homEquiv_pullbackSquareIso_comp,
    Equiv.symm_apply_apply, Category.assoc]

/-! ### The identification of the two mates -/

section Identification

attribute [local instance 100000] HasDerivedCategory.standard

/-- The comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}`, for the direct and inverse images of ringed spaces.
-/
def pullbackPushforwardUnitHomRS (w : g' ≫ f = f' ≫ g) :
    (modulePullback f.toLRSHom.toShHom).obj
        ((modulePushforward g.toLRSHom.toShHom).obj (unitObj S')) ⟶
      (modulePushforward g'.toLRSHom.toShHom).obj (unitObj X') :=
  pullbackPushforwardUnitHom w

/-- For a Cartesian square with `g` affine, the comparison `f^*g_*𝒪_{S'} ⟶ g'_*𝒪_{X'}` is an
isomorphism. -/
theorem isIso_pullbackPushforwardUnitHomRS (hsq : IsPullback g' f' f g) [IsAffineHom g] :
    IsIso (pullbackPushforwardUnitHomRS hsq.w) :=
  isIso_pullbackPushforwardUnitHom hsq

/-- The transpose of `homEquiv_symm_pullbackPushforwardUnitHom`, written through the counit of `g'^*
⊣ g'_*`. -/
theorem pullbackSquareIso_counit_eq (w : g' ≫ f = f' ≫ g) :
    (DCAG.AlgebraicGeometry.TopDegreeBaseChange.modulePullbackSquareIso
            g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
            (DCAG.Modules.toShHom_comm w)).hom.app
          ((modulePushforward g.toLRSHom.toShHom).obj (unitObj S')) ≫
        (modulePullback f'.toLRSHom.toShHom).map
            ((modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).counit.app
              (unitObj S')) ≫
          (pullbackUnitIso f').hom =
      (modulePullback g'.toLRSHom.toShHom).map (pullbackPushforwardUnitHomRS w) ≫
        (modulePullbackPushforwardAdjunction g'.toLRSHom.toShHom).counit.app (unitObj X') :=
  (homEquiv_symm_pullbackPushforwardUnitHom w).symm.trans
    (Adjunction.homEquiv_counit
      (modulePullbackPushforwardAdjunction g'.toLRSHom.toShHom) _ _
      (pullbackPushforwardUnitHomRS w))

/-! ### Direct images along affine morphisms and the inverse image of the structure sheaf -/

/-- For an affine morphism `h` and a quasi-coherent module `M`, the comparison `(h_*M)[-d] ⟶
Rh_*(M[-d])` is an isomorphism. -/
theorem isIso_singlePushforwardComparisonScheme {Y Z : Scheme.{u}} (h : Y ⟶ Z) [IsAffineHom h]
    (M : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) (hM : M.IsQuasicoherent)
    (d : ℤ) : IsIso (singlePushforwardComparison h.toLRSHom.toShHom M d) :=
  DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_singlePushforwardComparison
    h.toLRSHom.toShHom M d
    (AlgebraicGeometry.isIso_derivedPushforwardUnit_app_of_isAffineHom h
      ((CochainComplex.singleFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) d).obj M)
      (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_singleFunctor_obj_X
        d M hM))

/-- For every morphism `h : Y ⟶ Z` of schemes, the comparison `Lh^*𝒪_Z ⟶ h^*𝒪_Z` is an isomorphism.
-/
theorem isIso_derivedToOrdinaryPullbackSingleUnit {Y Z : Scheme.{u}} (h : Y ⟶ Z) :
    IsIso (derivedToOrdinaryPullbackSingle h.toLRSHom.toShHom (unitObj Z) 0) := by
  refine AlgebraicGeometry.isIso_derivedToOrdinaryPullbackSingle h.toLRSHom.toShHom
    (unitObj Z) 0 ?_
  exact DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
    h.toLRSHom.toShHom _
    (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat Z.toRingedSpace.sheaf _
      (DCAG.SheafOfModules.isFlat_unit Z.toRingedSpace.sheaf) 0)

/-! ### Base change for the structure sheaf along an affine morphism -/

/-- For a Cartesian square of schemes with `g` affine and `X`, `S'` Tor independent over `S`, the
base change map `Lf^*Rg_*𝒪_{S'} ⟶ Rg'_*Lf'^*𝒪_{S'}` is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_singleUnit (hsq : IsPullback g' f' f g) [IsAffineHom g]
    (htor : TorIndependent f g) :
    IsIso (derivedBaseChangeMap f'.toLRSHom.toShHom g'.toLRSHom.toShHom g.toLRSHom.toShHom
      f.toLRSHom.toShHom (DCAG.Modules.toShHom_comm hsq.w).symm
      (DCAG.Cohomology.DerivedProjectionFormula.singleUnit S'.toRingedSpace)) := by
  have : IsAffineHom g' := isAffineHom_of_isPullback_right hsq
  exact DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_derivedBaseChangeMap_singleUnit_of
    g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
    (DCAG.Modules.toShHom_comm hsq.w) (pullbackPushforwardUnitHomRS hsq.w)
    (pullbackUnitIso f').hom
    (pullbackSquareIso_counit_eq hsq.w)
    (isIso_singlePushforwardComparisonScheme g (unitObj S')
      (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit S') 0)
    (isIso_singlePushforwardComparisonScheme g' (unitObj X')
      (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X') 0)
    (DCAG.Cohomology.PullbackSingleTor.isIso_derivedToOrdinaryPullbackSingle_pushforward_unit
      f g (AlgebraicGeometry.stalkTorVanishing_pushforwardStructureSheaf f g htor))
    (isIso_derivedToOrdinaryPullbackSingleUnit f')
    ((pullbackUnitIso f').isIso_hom) (isIso_pullbackPushforwardUnitHomRS hsq)

/-! ### Tor-independent base change over affine bases -/

/-- Tor-independent base change for affine `S` and `S'`: the map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an
isomorphism for `E` with quasi-coherent cohomology sheaves ([Stacks, Tag 08IB]). -/
theorem derivedBaseChangeIsIsoOverAffineBase
    {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (_ : IsAffine S) (_ : IsAffine S') (hsq : IsPullback g' f' f g) (hqc : QuasiCompact f)
    (hqs : QuasiSeparated f) (htor : TorIndependent f g)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom = f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory X.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent) :
    IsIso (derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom
      g.toLRSHom.toShHom sq K) := by
  have : IsAffineHom g := isAffineHom_of_isAffine g
  exact isIso_derivedBaseChangeMap_of_isIso_transposedUnitBaseChange hsq hqc hqs sq K hK
    (isIso_derivedBaseChangeMap_singleUnit hsq htor)

/-! ### Reduction to affine bases -/

/-- A commutative square of schemes is one of ringed spaces. -/
private theorem toShHom_w {Z A B C : Scheme.{u}} {a : Z ⟶ A} {b : A ⟶ C} {c : Z ⟶ B} {d : B ⟶ C}
    (w : a ≫ b = c ≫ d) :
    a.toLRSHom.toShHom ≫ b.toLRSHom.toShHom = c.toLRSHom.toShHom ≫ d.toLRSHom.toShHom :=
  congrArg (fun φ : Z ⟶ C ↦ φ.toLRSHom.toShHom) w

/-- For a cartesian square of schemes and opens `V ⊆ S` and `V' ⊆ g⁻¹(V)`, the fibre product of
`f⁻¹(V)` and `V'` over `V` is the preimage of `V'` in `X'`. -/
private theorem exists_isPullback_restrict
    {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (hsq : IsPullback g' f' f g) (V : S.Opens) (V' : S'.Opens) (hle : V' ≤ g ⁻¹ᵁ V) :
    ∃ l : pullback (f ∣_ V) (g.resLE V V' hle) ⟶ X',
      l ≫ g' = pullback.fst (f ∣_ V) (g.resLE _ _ hle) ≫ (f ⁻¹ᵁ V).ι ∧
      l ≫ f' = pullback.snd (f ∣_ V) (g.resLE _ _ hle) ≫ V'.ι ∧
      IsPullback l (pullback.snd (f ∣_ V) (g.resLE _ _ hle)) f' V'.ι := by
  have hXV : IsPullback (f ⁻¹ᵁ V).ι (f ∣_ V) f V.ι :=
    (isPullback_morphismRestrict f V).flip
  have hgV : g.resLE V V' hle ≫ V.ι =
      V'.ι ≫ g := Scheme.Hom.resLE_comp_ι g hle
  have hZ : IsPullback (pullback.fst (f ∣_ V) (g.resLE _ _ hle))
      (pullback.snd (f ∣_ V) (g.resLE _ _ hle)) (f ∣_ V)
      (g.resLE _ _ hle) := IsPullback.of_hasPullback _ _
  have hR : IsPullback (pullback.fst (f ∣_ V) (g.resLE _ _ hle) ≫
        (f ⁻¹ᵁ V).ι) (pullback.snd (f ∣_ V) (g.resLE _ _ hle)) f
      (g.resLE V V' hle ≫ V.ι) := hZ.paste_horiz hXV
  have hw : (pullback.fst (f ∣_ V) (g.resLE _ _ hle) ≫
        (f ⁻¹ᵁ V).ι) ≫ f =
      (pullback.snd (f ∣_ V) (g.resLE _ _ hle) ≫ V'.ι) ≫ g := by
    rw [hR.w, hgV, Category.assoc]
  have hr₁ : hsq.lift _ _ hw ≫ g' =
      pullback.fst (f ∣_ V) (g.resLE _ _ hle) ≫ (f ⁻¹ᵁ V).ι :=
    hsq.lift_fst _ _ hw
  have hr₂ : hsq.lift _ _ hw ≫ f' =
      pullback.snd (f ∣_ V) (g.resLE _ _ hle) ≫ V'.ι :=
    hsq.lift_snd _ _ hw
  refine ⟨hsq.lift _ _ hw, hr₁, hr₂, IsPullback.of_right ?_ hr₂ hsq⟩
  rw [hr₁, ← hgV]
  exact hR

/-- For affine opens `V ⊆ S` and `V' ⊆ g⁻¹(V)`, the
derived base change map of `f` along `V' ⟶ V ⟶ S` is an isomorphism at complexes with quasi-coherent
cohomology. -/
private theorem isIso_derivedBaseChangeMap_affineOpens_comp
    {X S' S : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} (hqc : QuasiCompact f)
    (hqs : QuasiSeparated f) (htor : TorIndependent f g) (K : DerivedCategory X.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent)
    (V : S.affineOpens) (V' : S'.affineOpens) (hle : (V' : S'.Opens) ≤ g ⁻¹ᵁ (V : S.Opens))
    (sq : ((pullback.fst (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom ≫
        (f ⁻¹ᵁ (V : S.Opens)).ι.toLRSHom.toShHom) ≫ f.toLRSHom.toShHom =
      (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom ≫
        (g.resLE (V : S.Opens) (V' : S'.Opens) hle).toLRSHom.toShHom ≫
          (V : S.Opens).ι.toLRSHom.toShHom) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap _ _ _ _ sq K) := by
  have hXV : IsPullback (f ⁻¹ᵁ (V : S.Opens)).ι (f ∣_ (V : S.Opens)) f (V : S.Opens).ι :=
    (isPullback_morphismRestrict f (V : S.Opens)).flip
  exact DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_hpaste
    (pullback.fst (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom
    (f ⁻¹ᵁ (V : S.Opens)).ι.toLRSHom.toShHom
    (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom
    (f ∣_ (V : S.Opens)).toLRSHom.toShHom f.toLRSHom.toShHom
    (g.resLE (V : S.Opens) (V' : S'.Opens) hle).toLRSHom.toShHom
    (V : S.Opens).ι.toLRSHom.toShHom (toShHom_w hXV.w) (toShHom_w pullback.condition) sq K
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      (DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersion
        (f ⁻¹ᵁ (V : S.Opens)).ι (f ∣_ (V : S.Opens)) f (V : S.Opens).ι hXV K))
    (derivedBaseChangeIsIsoOverAffineBase (pullback.fst (f ∣_ (V : S.Opens)) (g.resLE _ _ hle))
      (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)) (f ∣_ (V : S.Opens))
      (g.resLE (V : S.Opens) (V' : S'.Opens) hle) V.2 V'.2 (IsPullback.of_hasPullback _ _)
      (MorphismProperty.of_isPullback (P := @QuasiCompact) hXV hqc)
      (MorphismProperty.of_isPullback (P := @QuasiSeparated) hXV hqs)
      (torIndependent_morphismRestrict_resLE f g htor hle) (toShHom_w pullback.condition) _
      fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
        (f ⁻¹ᵁ (V : S.Opens)).ι K hK j)

/-- For a cartesian square of schemes with `f` quasi-compact and quasi-separated and `f`, `g` Tor
independent, and for affine opens `V ⊆ S` and `V' ⊆ g⁻¹(V)`, the restriction of the derived base
change map to `V'` is an isomorphism at complexes with quasi-coherent cohomology. -/
private theorem isIso_derivedPullback_map_derivedBaseChangeMap_of_affineOpens
    {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (hsq : IsPullback g' f' f g) (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (htor : TorIndependent f g)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory X.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent)
    (V : S.affineOpens) (V' : S'.affineOpens)
    (hle : (V' : S'.Opens) ≤ g ⁻¹ᵁ (V : S.Opens)) :
    IsIso ((derivedPullback (V' : S'.Opens).ι.toLRSHom.toShHom).map
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K)) := by
  obtain ⟨l, hr₁, hr₂, hL⟩ := exists_isPullback_restrict hsq V V' hle
  have hgV : g.resLE (V : S.Opens) (V' : S'.Opens) hle ≫ (V : S.Opens).ι =
      (V' : S'.Opens).ι ≫ g := Scheme.Hom.resLE_comp_ι g hle
  have hR := (IsPullback.of_hasPullback (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).paste_horiz
    (isPullback_morphismRestrict f (V : S.Opens)).flip
  have houterV := isIso_derivedBaseChangeMap_affineOpens_comp hqc hqs htor K hK V V' hle
    (toShHom_w hR.w)
  have houter := (DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_congr
    (f' := (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom)
    (f := f.toLRSHom.toShHom)
    (toShHom_w hr₁).symm (toShHom_w hgV) (toShHom_w hR.w)
    (DCAG.Cohomology.DerivedBaseChange.hcomp_square _ _ _ _ _ _ _ sq (toShHom_w hr₂)) K).mp
    houterV
  exact DCAG.Cohomology.DerivedBaseChange.isIso_derivedPullback_map_derivedBaseChangeMap_hpaste
    (l).toLRSHom.toShHom g'.toLRSHom.toShHom
    (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)).toLRSHom.toShHom
    f'.toLRSHom.toShHom f.toLRSHom.toShHom (V' : S'.Opens).ι.toLRSHom.toShHom
    g.toLRSHom.toShHom sq (toShHom_w hr₂) _ K houter
    (DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersion
      (l) (pullback.snd (f ∣_ (V : S.Opens)) (g.resLE _ _ hle)) f'
      (V' : S'.Opens).ι hL _)

/-- **[Stacks, Tag 08IB].** Let `X' = X ×_S S'` be a Cartesian square of schemes with `f : X ⟶ S`
quasi-compact and quasi-separated and `X`, `S'` Tor independent over `S`, and let `K` be an object
of `D(𝒪_X)` with quasi-coherent cohomology sheaves. Then the base change map `Lg^*Rf_*K ⟶
Rf'_*L(g')^*K` is an isomorphism. -/
@[stacks 08IB, sga "6 IV 3.1.0" "more general"]
theorem derivedBaseChangeIsIsoOnQuasicoherent {X' X S' S : Scheme.{u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (hsq : IsPullback g' f' f g) (hqc : QuasiCompact f)
    (hqs : QuasiSeparated f) (htor : TorIndependent f g)
    (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom = f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom)
    (K : DerivedCategory X.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap
      g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K) := by
  obtain ⟨V', V, hle, hsup⟩ := exists_affineOpens_cover_le_preimage g
  refine DCAG.Cohomology.isIso_of_isIso_derivedPullback_ofRestrict
    (fun s' ↦ ((V' s' : S'.Opens) : TopologicalSpace.Opens S'.toRingedSpace.carrier))
    hsup _ fun s' ↦ ?_
  exact isIso_derivedPullback_map_derivedBaseChangeMap_of_affineOpens hsq hqc hqs htor sq K hK
    (V s') (V' s') (hle s')

end Identification

end AlgebraicGeometry
