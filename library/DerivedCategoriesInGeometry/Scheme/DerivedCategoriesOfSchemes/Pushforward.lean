/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.Coherence
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# The derived direct image of a complex with acyclic terms

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and `K` a complex of
quasi-coherent `𝒪_X`-modules whose terms are acyclic for `f_*`. Then the canonical map
`f_* K ⟶ Rf_* K` is an isomorphism [Stacks, Tag 0G9N].

This is local on `S`, so one may assume that `Rf_*` has bounded cohomological dimension. In a given
degree both sides then agree with those of a truncation `σ^{≥a} K`, which is bounded below.

## Main definitions

* `AlgebraicGeometry.schemeDerivedPushforward`: the derived direct image `D(𝒪_X) ⥤ D(𝒪_S)`.

## Main results

* `AlgebraicGeometry.isLE_rightDerived_obj_of_isQuasicoherent`: the derived direct image has bounded
  cohomological dimension on `D_QCoh(𝒪_X)` if `S` is quasi-compact.
* `AlgebraicGeometry.isIso_to_rightDerived_of_termwise_acyclic`: the canonical map `f_* K ⟶ Rf_* K`
  is an isomorphism.

## References

* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.SchemeCohomology (ringedSpace hom)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (pushforwardToDerivedCategory
  derivedPushforward derivedPushforwardUnit)
open DCAG.PseudoCoherence (mapDerivedCategoryCompHomologyFunctorIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- The direct image along a morphism of schemes has a right derived functor on unbounded complexes.
-/
instance pushforwardToDerivedCategory_scheme_hasRightDerivedFunctor
    {X S : Scheme.{u}} (f : X ⟶ S) :
    ((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh (C := S.Modules)).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pushforward_hasRightDerivedFunctor (hom f)

/-- The derived direct image `D(𝒪_X) ⥤ D(𝒪_S)` along a morphism of schemes. It is reducible, so that
lemmas on ringed spaces apply to it. -/
abbrev schemeDerivedPushforward {X S : Scheme.{u}} (f : X ⟶ S) :
    DerivedCategory X.Modules ⥤ DerivedCategory S.Modules :=
  derivedPushforward (hom f)

/-- The canonical map from the direct image to `schemeDerivedPushforward`. -/
abbrev schemeDerivedPushforwardUnit {X S : Scheme.{u}} (f : X ⟶ S) :
    (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ schemeDerivedPushforward f :=
  derivedPushforwardUnit (hom f)

/-- The functor `schemeDerivedPushforward f` is a right derived functor of the direct image. -/
instance schemeDerivedPushforward_isRightDerivedFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    (schemeDerivedPushforward f).IsRightDerivedFunctor (schemeDerivedPushforwardUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  inferInstanceAs ((derivedPushforward (hom f)).IsRightDerivedFunctor
    (derivedPushforwardUnit (hom f))
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing (ringedSpace X)))
      (ComplexShape.up ℤ)))

/-! ### Quasi-coherence of cohomology -/

/-- The cohomology sheaves of a complex of quasi-coherent `𝒪_X`-modules are quasi-coherent. -/
theorem isQuasicoherent_derived_homology {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (DerivedCategory.Q.obj K)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors X.Modules i).app K).symm
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_homology K i hqc)

/-- The terms of a truncation `σ^{≤a} K` of a complex of quasi-coherent modules are quasi-coherent.
-/
theorem isQuasicoherent_stupidTruncLE {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherent) (a i : ℤ) :
    ((K.stupidTrunc (ComplexShape.embeddingUpIntLE a)).X i).IsQuasicoherent := by
  by_cases hi : i ≤ a
  · have heq : (ComplexShape.embeddingUpIntLE a).f (a - i).toNat = i := by
      change a - ((a - i).toNat : ℤ) = i
      lia
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE a) heq).symm (hqc i)
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero
      (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE a) i
        (by rw [ComplexShape.notMem_range_embeddingUpIntLE_iff]; lia))

/-! ### Open immersions -/

/-- The pullback of modules along an open immersion is left exact. -/
theorem pullback_preservesFiniteLimits_of_isOpenImmersion {V S : Scheme.{u}}
    (j : V ⟶ S) [IsOpenImmersion j] :
    PreservesFiniteLimits (Scheme.Modules.pullback j) :=
  preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback j)

/-- A cartesian square of schemes over an open immersion is cartesian in sheafed spaces. -/
theorem isPullback_toShHom
    {X Y X' Y' : Scheme.{u}} (i : X' ⟶ X) (g : X' ⟶ Y')
    (f : X ⟶ Y) (j : Y' ⟶ Y) [IsOpenImmersion j]
    (h : IsPullback i g f j) :
    IsPullback i.toLRSHom.toShHom g.toLRSHom.toShHom
      f.toLRSHom.toShHom j.toLRSHom.toShHom :=
  have hL : IsPullback i.toLRSHom g.toLRSHom f.toLRSHom j.toLRSHom :=
    have : PreservesLimit (cospan f j) Scheme.forgetToLocallyRingedSpace := inferInstance
    h.map Scheme.forgetToLocallyRingedSpace
  have : PreservesLimit (cospan f.toLRSHom j.toLRSHom)
      LocallyRingedSpace.forgetToSheafedSpace :=
    LocallyRingedSpace.IsOpenImmersion.forget_preservesPullback_of_right
      j.toLRSHom f.toLRSHom
  hL.map LocallyRingedSpace.forgetToSheafedSpace

/-! ### A bound on the cohomological dimension of a derived direct image -/

/-- Let `f` be quasi-compact and quasi-separated with quasi-compact target. There is an integer `N`
such that every right derived functor `Rf` of the direct image carries objects in degrees `≤ d` with
quasi-coherent cohomology to objects in degrees `≤ d + N - 1`. -/
theorem isLE_rightDerived_obj_of_isQuasicoherent
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S]
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))] :
    ∃ N : ℤ, ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d → (Rf.obj E).IsLE (d + N - 1) := by
  let W := HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
  let eRF : Rf ≅ schemeDerivedPushforward f :=
    Functor.rightDerivedUnique Rf (schemeDerivedPushforward f) α
      (schemeDerivedPushforwardUnit f) W
  obtain ⟨N, hN⟩ := exists_isZero_homology_derivedPushforward f
  refine ⟨N, fun E d hqc hE ↦ (DerivedCategory.isLE_iff _ _).2 fun j hj ↦ ?_⟩
  exact (hN E hqc d hE j (by lia)).of_iso
    ((DerivedCategory.homologyFunctor S.Modules j).mapIso (eRF.app E))

/-- Let `Rf` be a triangulated functor on `D(𝒪_X)` that carries objects in degrees `≤ d` with
quasi-coherent cohomology to objects in degrees `≤ d + N - 1`. For a complex `K` of quasi-coherent
modules, `σ^{≥a} K ⟶ K` induces an isomorphism on `H^q(Rf -)` if `a + N ≤ q`. -/
theorem isIso_homologyFunctor_map_rightDerived_stupidTrunc
    {X : Scheme.{u}} {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory B)
    [Rf.CommShift ℤ] [Rf.IsTriangulated]
    (N : ℤ)
    (hUpper : ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d → (Rf.obj E).IsLE (d + N - 1))
    (K : CochainComplex X.Modules ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherent)
    (a q : ℤ) (ha : a + N ≤ q) :
    IsIso ((DerivedCategory.homologyFunctor B q).map
      (Rf.map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
          (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)))))) := by
  let tail := K.stupidTrunc (ComplexShape.embeddingUpIntLE (a - 1))
  let T := (DerivedCategory.Qh ⋙ Rf).mapTriangle.obj
    (CategoryTheory.Functor.stupidTruncTriangleh K (a - 1))
  have hT : T ∈ distTriang (DerivedCategory B) :=
    (DerivedCategory.Qh ⋙ Rf).map_distinguished _
      (CategoryTheory.Functor.stupidTruncTriangleh_distinguished K (a - 1))
  have : (Rf.obj (DerivedCategory.Q.obj tail)).IsLE (a - 1 + N - 1) :=
    hUpper (DerivedCategory.Q.obj tail) (a - 1)
      (isQuasicoherent_derived_homology tail (isQuasicoherent_stupidTruncLE K hqc (a - 1)))
      (DCAG.DerivedAcyclic.isLE_stupidTruncLE K (a - 1))
  have : T.obj₃.IsLE (a - 1 + N - 1) := DerivedCategory.TStructure.t.isLE_of_iso
    (Rf.mapIso ((DerivedCategory.quotientCompQhIso X.Modules).symm.app tail)) (a - 1 + N - 1)
  have hiso := DerivedCategory.isIso_homologyMap_mor₁ T hT q
    (T.obj₃.isZero_of_isLE (a - 1 + N - 1) q (by lia))
    (T.obj₃.isZero_of_isLE (a - 1 + N - 1) (q - 1) (by lia))
  have key (b : ℤ) (hb : b = a) (h : IsIso ((DerivedCategory.homologyFunctor B q).map
      (Rf.map (DerivedCategory.Qh.map ((HomotopyCategory.quotient X.Modules (.up ℤ)).map
        (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE b))))))) :
      IsIso ((DerivedCategory.homologyFunctor B q).map
        (Rf.map (DerivedCategory.Qh.map ((HomotopyCategory.quotient X.Modules (.up ℤ)).map
          (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)))))) := by
    subst hb
    exact h
  exact key (a - 1 + 1) (by lia) hiso

/-! ### The comparison after restriction to an open of the target -/

/-- The pullback along an open immersion preserves quasi-coherence of a cohomology sheaf. -/
theorem isQuasicoherent_homology_mapDerivedCategory_pullback
    {X U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    [PreservesFiniteLimits (Scheme.Modules.pullback i)] (E : DerivedCategory X.Modules) (n : ℤ)
    (hqc : ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent) :
    ((DerivedCategory.homologyFunctor U.Modules n).obj
      ((Scheme.Modules.pullback i).mapDerivedCategory.obj E)).IsQuasicoherent := by
  have hres : ((Scheme.Modules.restrictFunctor i).obj
    ((DerivedCategory.homologyFunctor X.Modules n).obj E)).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent U.ringCatSheaf).prop_of_iso
    ((mapDerivedCategoryCompHomologyFunctorIso (Scheme.Modules.pullback i) n).app E).symm
    ((SheafOfModules.isQuasicoherent U.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback i).app _) hres)

/-- In a cartesian square over an open immersion `j`, every right derived functor `Rf` of the direct
image satisfies `j^* ∘ Rf ≅ Rg_* ∘ i^*` [Stacks, Tag 08FE]. -/
def rightDerivedPullbackIso {X S U V : Scheme.{u}} (i : U ⟶ X) (g : U ⟶ V) (f : X ⟶ S) (j : V ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : IsPullback i g f j)
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
    [PreservesFiniteLimits (Scheme.Modules.pullback i)]
    [PreservesFiniteLimits (Scheme.Modules.pullback j)] :
    Rf ⋙ (Scheme.Modules.pullback j).mapDerivedCategory ≅
      (Scheme.Modules.pullback i).mapDerivedCategory ⋙ schemeDerivedPushforward g :=
  let Fi := Scheme.Modules.pullback i
  let Fj := Scheme.Modules.pullback j
  have hi : Fi.mapDerivedCategory.IsRightDerivedFunctor Fi.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ Fi.mapDerivedCategoryFactorsh
  have hj : Fj.mapDerivedCategory.IsRightDerivedFunctor Fj.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ Fj.mapDerivedCategoryFactorsh
  have hf : Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := inferInstance
  -- The instances are given because the lemma is stated for ringed spaces.
  @DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _ (hom f) (hom i) (hom j) (hom g) _ _
    (isPullback_toShHom i g f j h) _ _ _ _ Rf (schemeDerivedPushforward g)
    Fi.mapDerivedCategory Fj.mapDerivedCategory α (schemeDerivedPushforwardUnit g)
    Fi.mapDerivedCategoryFactorsh.inv Fj.mapDerivedCategoryFactorsh.inv hf
    (schemeDerivedPushforward_isRightDerivedFunctor g) hi hj

/-- Let `f` be quasi-compact and quasi-separated and `j : V ⟶ S` an open immersion with `V`
quasi-compact. There is an integer `N` such that `j^* Rf_*` carries objects in degrees `≤ d` with
quasi-coherent cohomology to objects in degrees `≤ d + N - 1`. -/
theorem isLE_rightDerived_pullback_obj
    {X S V : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (j : V ⟶ S) [IsOpenImmersion j] [CompactSpace V]
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
    [PreservesFiniteLimits (Scheme.Modules.pullback j)] :
    ∃ N : ℤ, ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d →
      (((Rf ⋙ (Scheme.Modules.pullback j).mapDerivedCategory).obj E)).IsLE (d + N - 1) := by
  let i := Limits.pullback.fst f j
  let g := Limits.pullback.snd f j
  have := pullback_preservesFiniteLimits_of_isOpenImmersion i
  let F := Scheme.Modules.pullback i
  let e := rightDerivedPullbackIso i g f j (IsPullback.of_hasPullback f j) Rf α
  obtain ⟨N, hN⟩ := isLE_rightDerived_obj_of_isQuasicoherent g
    (schemeDerivedPushforward g) (schemeDerivedPushforwardUnit g)
  refine ⟨N, fun E d hqc hE ↦ ?_⟩
  have hE' : (F.mapDerivedCategory.obj E).IsLE d := (DerivedCategory.isLE_iff _ _).2 fun n hn ↦
    (F.map_isZero (E.isZero_of_isLE d n hn)).of_iso
      ((mapDerivedCategoryCompHomologyFunctorIso F n).app E)
  have : ((F.mapDerivedCategory ⋙ schemeDerivedPushforward g).obj E).IsLE (d + N - 1) :=
    hN _ d (fun n ↦ isQuasicoherent_homology_mapDerivedCategory_pullback i E n (hqc n)) hE'
  exact DerivedCategory.TStructure.t.isLE_of_iso (e.app E).symm (d + N - 1)

/-- The inclusion of the truncation of `K` in degrees `≥ a` induces an isomorphism on the
cohomology of `j^* f_* K` in degrees `> a`. -/
private theorem isIso_homologyFunctor_map_pullback_map_stupidTrunc {X S V : Scheme.{u}}
    (F : X.Modules ⥤ S.Modules) [F.Additive] (Fj : S.Modules ⥤ V.Modules) [Fj.Additive]
    [PreservesFiniteLimits Fj] [PreservesFiniteColimits Fj]
    (K : CochainComplex X.Modules ℤ) {a q : ℤ} (ha : a < q) :
    IsIso ((Fj.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor V.Modules q).map
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
          (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a))))) := by
  have := DCAG.DerivedAcyclic.isIso_homologyFunctor_map_termwise_stupidTrunc F K a q ha
  exact (NatIso.isIso_map_iff (mapDerivedCategoryCompHomologyFunctorIso Fj q) _).2
    (Fj.map_isIso ((DerivedCategory.homologyFunctor S.Modules q).map _))

/-- Let `K` be a complex of quasi-coherent modules with terms acyclic for `f_*` and `j : V ⟶ S` an
open immersion with `V` quasi-compact. The map `j^* f_* K ⟶ j^* Rf_* K` is an isomorphism on
cohomology. -/
theorem isIso_homologyFunctor_map_pullback_app
    {X S V : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (j : V ⟶ S) [IsOpenImmersion j] [CompactSpace V]
    (K : CochainComplex X.Modules ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherent)
    (hacyclic : ∀ n, (Scheme.Modules.pushforward f).rightAcyclic (K.X n))
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
    [PreservesFiniteLimits (Scheme.Modules.pullback j)] (q : ℤ) :
    IsIso (((Scheme.Modules.pullback j).mapDerivedCategory ⋙
      DerivedCategory.homologyFunctor V.Modules q).map
        (α.app ((HomotopyCategory.quotient _ _).obj K))) := by
  let F := Scheme.Modules.pushforward f
  let Fj := Scheme.Modules.pullback j
  let Rj := Fj.mapDerivedCategory
  let Φ := Rj ⋙ DerivedCategory.homologyFunctor V.Modules q
  let : Rf.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift Rf α
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ
  have : Rf.IsTriangulated :=
    DCAG.DerivedAcyclic.isTriangulated_of_isRightDerivedFunctor F Rf α
  obtain ⟨N, hUpper⟩ := isLE_rightDerived_pullback_obj f j Rf α
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a : ℤ, a < q ∧ a + N ≤ q := ⟨min (q - 1) (q - N), by lia, by lia⟩
  let g : _ ⟶ K := K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)
  let v := (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map g
  have hleft : IsIso (Φ.map ((F.mapHomotopyCategory _ ⋙ DerivedCategory.Qh).map v)) :=
    isIso_homologyFunctor_map_pullback_map_stupidTrunc F Fj K ha₁
  have hright : IsIso (Φ.map (Rf.map (DerivedCategory.Qh.map v))) :=
    isIso_homologyFunctor_map_rightDerived_stupidTrunc (Rf ⋙ Rj) N hUpper K hqc a q ha₂
  have htail : IsIso (α.app ((HomotopyCategory.quotient _ _).obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE a)))) :=
    DCAG.DerivedAcyclic.isIso_app_of_plus_of_rightAcyclic F Rf α _
      (DCAG.DerivedAcyclic.plus_stupidTruncGE K a)
      (DCAG.DerivedAcyclic.rightAcyclic_stupidTruncGE F K hacyclic a)
  refine @IsIso.of_isIso_comp_left _ _ _ _ _
    (Φ.map ((F.mapHomotopyCategory _ ⋙ DerivedCategory.Qh).map v)) (Φ.map (α.app _)) hleft ?_
  rw [← Functor.map_comp, α.naturality v, Functor.map_comp]
  exact IsIso.comp_isIso' (Φ.map_isIso _) hright

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and `K` a complex of
quasi-coherent `𝒪_X`-modules whose terms are acyclic for `f_*`. Then the canonical map
`f_* K ⟶ Rf_* K` is an isomorphism. -/
@[stacks 0G9N]
theorem isIso_to_rightDerived_of_termwise_acyclic
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (K : CochainComplex X.Modules ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherent)
    (hacyclic : ∀ n, (Scheme.Modules.pushforward f).rightAcyclic (K.X n))
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory S.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))] :
    IsIso (α.app ((HomotopyCategory.quotient _ _).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  intro q
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _
    (fun V : S.affineOpens ↦ (V : S.Opens)) (IsOpenCover.mk (iSup_affineOpens_eq_top S))
    fun V ↦ ?_
  let j : (V : S.Opens).toScheme ⟶ S := (V : S.Opens).ι
  have : IsAffine (V : S.Opens).toScheme := V.2
  have : CompactSpace (V : S.Opens).toScheme :=
    Scheme.compactSpace_of_isAffine (V : S.Opens).toScheme
  have : PreservesFiniteLimits (Scheme.Modules.pullback j) :=
    pullback_preservesFiniteLimits_of_isOpenImmersion j
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) _).2
    ((NatIso.isIso_map_iff
      (mapDerivedCategoryCompHomologyFunctorIso (Scheme.Modules.pullback j) q)
      (α.app ((HomotopyCategory.quotient _ _).obj K))).1
      (isIso_homologyFunctor_map_pullback_app f j K hqc hacyclic Rf α q))

end AlgebraicGeometry

end
