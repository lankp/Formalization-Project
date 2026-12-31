/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/
UnboundedEquivalenceRelativeSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the equivalence
of three files; shorter proofs; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.CohomologicalDescent.BoundedBelowDescent
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms
public import Preliminaries.CohomologyOnSites.DerivedLimit.BoundedCohomologicalDimensionPushforward
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pullback as an equivalence of unbounded derived categories

Let `f : (C, O) ⟶ (C', O')` be a flat morphism of ringed sites, and let `A ⊆ Mod(O)` and
`A' ⊆ Mod(O')` be weak Serre subcategories such that `f^*` induces an equivalence `A' ⟶ A` and
`M ⟶ Rf_* f^* M` is an isomorphism for every `M` in `A'`. Suppose that the cohomology of the modules
in `A` over the objects of two classes, one on `C` and one on `C'`, is bounded. Then `Lf^*` is an
equivalence of the category `D_{A'}(O')` of the complexes with cohomology in `A'` with `D_A(O)`, and
`Rf_*` is its inverse.

The proof has three steps.  On `D⁺_A(O)` the functor `Rf_*` has values in `D⁺_{A'}(O')`, and the
counit is an isomorphism (Tag 0D7S).  The bounds on the cohomology give
`H^j(Rf_* K) = H^j(Rf_* τ_{≥ -n} K)` for `j ≥ -n`, so both hold on `D_A(O)`.  The unit is an
isomorphism on `D_{A'}(O')` by a triangle identity, for `f^*` reflects isomorphisms of `A'`.

## Main definitions

* `DCAG.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnboundedOfTruncation`: the
  equivalence for a morphism of ringed topoi whose `Rf_*` commutes with truncation as above.
* `DCAG.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnboundedRelative`: the
  equivalence for a morphism of ringed sites.

## References

* [Stacks Project, Tag 0D7W](https://stacks.math.columbia.edu/tag/0D7W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DerivedCategoryB (derivedCategoryB derivedCategoryBPlus)

namespace DCAG.Cohomology.CohomologicalDescent

universe u

attribute [local instance] HasDerivedCategory.standard

/-- If a natural transformation is an isomorphism at `L`, and a functor `H` sends the images of
`g : K ⟶ L` to isomorphisms, then `H` sends the natural transformation at `K` to an isomorphism. -/
private lemma isIso_map_app_of_isIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} (η : F ⟶ G) (H : D ⥤ E) {K L : C} (g : K ⟶ L) [IsIso (H.map (F.map g))]
    [IsIso (η.app L)] [IsIso (H.map (G.map g))] : IsIso (H.map (η.app K)) := by
  have h : H.map (F.map g) ≫ H.map (η.app L) = H.map (η.app K) ≫ H.map (G.map g) := by
    rw [← H.map_comp, ← H.map_comp, η.naturality]
  have : IsIso (H.map (η.app K) ≫ H.map (G.map g)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (H.map (G.map g))

section Exact

variable {X Y : RingedTopos.{u, u, u}} [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] (f : RingedToposSiteHom X Y)
  (A : ObjectProperty (SheafOfModules.{u} (ringSheaf X.O)))
  (A' : ObjectProperty (SheafOfModules.{u} (ringSheaf Y.O)))

/-! ### Modules -/

section

variable (hA : ∀ M, A' M → A (f.pullbackTopos.obj M))
  (hEquiv : (A.lift (A'.ι ⋙ f.pullbackTopos) (fun N ↦ hA N.obj N.property)).IsEquivalence)

include hEquiv in
omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- If `f^*` induces an equivalence `A' ⟶ A`, then it reflects isomorphisms of objects of `A'`. -/
theorem isIso_of_isIso_pullbackTopos_map {M N : SheafOfModules.{u} (ringSheaf Y.O)} (g : M ⟶ N)
    (hM : A' M) (hN : A' N) [IsIso (f.pullbackTopos.map g)] : IsIso g := by
  have := hEquiv
  let F := A.lift (A'.ι ⋙ f.pullbackTopos) (fun N ↦ hA N.obj N.property)
  let g' : (⟨M, hM⟩ : A'.FullSubcategory) ⟶ ⟨N, hN⟩ := ObjectProperty.homMk g
  have : IsIso (F.map g') := (ObjectProperty.isIso_hom_iff (F.map g')).1
    (inferInstanceAs (IsIso (f.pullbackTopos.map g)))
  exact (ObjectProperty.isIso_hom_iff g').2 (isIso_of_reflects_iso g' F)

end

variable [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos]
  [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))]
  (hA : ∀ M, A' M → A (f.pullbackTopos.obj M))

section

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

include hA in
/-- The functor `Lf^*` sends `D_{A'}(O')` to `D_A(O)`. -/
theorem derivedCategoryB_derivedPullback_obj_of_exact [A.IsWeakSerreClass]
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (hK : derivedCategoryB A' K) :
    derivedCategoryB A ((derivedPullback f).obj K) :=
  fun q ↦ A.prop_of_iso ((derivedPullbackCompHomologyFunctorIso f q).app K).symm (hA _ (hK q))

end

variable (hEquiv : (A.lift (A'.ι ⋙ f.pullbackTopos) (fun N ↦ hA N.obj N.property)).IsEquivalence)
  (hUnit : ∀ M, A' M → IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
    ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj M)))

include hEquiv hUnit

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Every module in `A` is `Lf^* N` for a module `N` in `A'`, and the unit is an isomorphism at
`N`. -/
private theorem exists_isIso_unit_app_and_nonempty_iso_of_mem
    (M : SheafOfModules.{u} (ringSheaf X.O)) (hM : A M) :
    ∃ N : SheafOfModules.{u} (ringSheaf Y.O), A' N ∧
      IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N)) ∧
      Nonempty ((derivedPullback f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N) ≅
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).obj M) := by
  have := hEquiv
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (A.lift (A'.ι ⋙ f.pullbackTopos) (fun N ↦ hA N.obj N.property)) ⟨M, hM⟩
  exact ⟨N.obj, N.property, hUnit N.obj N.property, ⟨derivedPullbackSingleFunctorObjIso f N.obj ≪≫
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).mapIso
      (A.ι.mapIso e)⟩⟩

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For a module `M` in `A` the object `Rf_* M` is a module in `A'`. -/
private theorem exists_iso_derivedPushforward_singleFunctor_obj
    (M : SheafOfModules.{u} (ringSheaf X.O)) (hM : A M) :
    ∃ N : SheafOfModules.{u} (ringSheaf Y.O), A' N ∧ Nonempty
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N ≅
        (derivedPushforward f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).obj M)) := by
  obtain ⟨N, hN, h, ⟨e⟩⟩ :=
    exists_isIso_unit_app_and_nonempty_iso_of_mem f A A' hA hEquiv hUnit M hM
  exact ⟨N, hN, ⟨@asIso _ _ _ _ _ h ≪≫ (derivedPushforward f).mapIso e⟩⟩

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For a module `M` in `A` the cohomology of `Rf_* M` is zero in positive degrees. -/
theorem isLE_derivedPushforward_singleFunctor_obj_of_exact
    (M : SheafOfModules.{u} (ringSheaf X.O)) (hM : A M) :
    ((derivedPushforward f).obj
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).obj M)).IsLE 0 :=
  let ⟨_, _, ⟨e⟩⟩ :=
    exists_iso_derivedPushforward_singleFunctor_obj f A A' hA hEquiv hUnit M hM
  DerivedCategory.TStructure.t.isLE_of_iso e 0

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For a module `M` in `A` the counit `Lf^* Rf_* M ⟶ M` is an isomorphism. -/
theorem isIso_derivedCounit_app_singleFunctor_obj_of_exact
    (M : SheafOfModules.{u} (ringSheaf X.O)) (hM : A M) :
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).obj M)) :=
  let ⟨_, _, hN, ⟨e⟩⟩ :=
    exists_isIso_unit_app_and_nonempty_iso_of_mem f A A' hA hEquiv hUnit M hM
  (NatTrans.isIso_app_iff_of_iso (derivedPullbackPushforwardAdjunctionOfExact f).counit e).1
    (Adjunction.isIso_counit_app_obj_of_isIso_unit_app
      (derivedPullbackPushforwardAdjunctionOfExact f) _ hN)

/-! ### Complexes that are bounded below -/

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The functor `Rf_*` sends `D⁺_A(O)` to `D⁺_{A'}(O')`. -/
theorem derivedCategoryBPlus_derivedPushforward_obj_of_exact [A'.IsWeakSerreClass]
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (hK : derivedCategoryBPlus A K) :
    derivedCategoryBPlus A' ((derivedPushforward f).obj K) := by
  have hA' := WeakSerre.isWeakSerre_of_isWeakSerreClass A'
  have := isTriangulated_derivedPullback f
  obtain ⟨_, _⟩ := exists_isTriangulated_adjunction f
  have := (derivedPullbackPushforwardAdjunctionOfExact f).isTriangulated_rightAdjoint
  obtain ⟨a, ha⟩ := (DerivedCategoryB.isBoundedBelow_iff_exists_isGE K).1 hK.1
  refine DerivedCategoryB.derivedCategoryBPlus_map_obj_of_isGE (derivedPushforward f) A' hA'
    (fun L m h ↦ isGE_derivedPushforward_obj f L m h) K a ha fun q ↦ ?_
  obtain ⟨N, hN, ⟨e⟩⟩ :=
    exists_iso_derivedPushforward_singleFunctor_obj f A A' hA hEquiv hUnit _ (hK.2 q)
  exact (DerivedCategoryB.derivedCategoryBPlus_isClosedUnderIsomorphisms A' hA').of_iso e
    (DerivedCategoryB.derivedCategoryBPlus_singleFunctor_obj A' hA' N hN)

/-! ### Unbounded complexes -/

variable [A.IsWeakSerreClass] [A'.IsWeakSerreClass]
  (hTrunc : ∀ K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)), derivedCategoryB A K →
    ∀ (n : ℕ) (j : ℤ), -(n : ℤ) ≤ j →
      IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringSheaf Y.O)) j).map
        ((derivedPushforward f).map
          ((DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K))))

include hTrunc

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- If `H^j(Rf_* K) = H^j(Rf_* τ_{≥ -n} K)` for `K` in `D_A(O)` and `j ≥ -n`, then `Rf_*` sends
`D_A(O)` to `D_{A'}(O')`. -/
theorem derivedCategoryB_derivedPushforward_obj_of_truncation
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (hK : derivedCategoryB A K) :
    derivedCategoryB A' ((derivedPushforward f).obj K) := by
  intro j
  have := hTrunc K hK (-j).toNat j (by lia)
  exact A'.prop_of_iso (asIso ((DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (ringSheaf Y.O)) j).map ((derivedPushforward f).map
      ((DerivedCategory.TStructure.t.truncGEπ (-((-j).toNat : ℤ))).app K)))).symm
    ((derivedCategoryBPlus_derivedPushforward_obj_of_exact f A A' hA hEquiv hUnit _
      (OlssonLaszlo.truncGETower_obj_mem_plus A K hK (-j).toNat)).2 j)

omit hEquiv hUnit [A'.IsWeakSerreClass]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- If `H^j(Rf_* K) = H^j(Rf_* τ_{≥ -n} K)` for `K` in `D_A(O)` and `j ≥ -n`, and the counit is an
isomorphism on `D⁺_A(O)`, then it is one on `D_A(O)`. -/
theorem isIso_derivedCounit_app_of_derivedCategoryB_of_truncation
    (hCounitPlus : derivedCategoryBPlus A ≤
      (derivedPullbackPushforwardAdjunctionOfExact f).counitIsIso)
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (hK : derivedCategoryB A K) :
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app K) := by
  refine (DerivedCategory.isIso_iff _ _).2 fun j ↦ ?_
  let n := (-j).toNat
  let π := (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K
  have hπ : IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringSheaf X.O)) j).map
      ((𝟭 _).map π)) := DerivedCategory.isIso_homologyMap_truncGEπ_app (-(n : ℤ)) j (by lia) K
  have hε : IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app
      ((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj K)) :=
    hCounitPlus _ (OlssonLaszlo.truncGETower_obj_mem_plus A K hK n)
  have hR := hTrunc K hK n j (by lia)
  have hLR : IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringSheaf X.O)) j).map
      ((derivedPushforward f ⋙ derivedPullback f).map π)) :=
    (NatIso.isIso_map_iff (derivedPullbackCompHomologyFunctorIso f j)
      ((derivedPushforward f).map π)).2 (inferInstanceAs (IsIso (f.pullbackTopos.map _)))
  exact isIso_map_app_of_isIso _ _ π

variable (hCounitPlus : derivedCategoryBPlus A ≤
  (derivedPullbackPushforwardAdjunctionOfExact f).counitIsIso)

include hCounitPlus

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- If `H^j(Rf_* K) = H^j(Rf_* τ_{≥ -n} K)` for `K` in `D_A(O)` and `j ≥ -n`, and the counit is an
isomorphism on `D⁺_A(O)`, then the unit is one on `D_{A'}(O')`. -/
theorem isIso_derivedUnit_app_of_derivedCategoryB_of_truncation
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) (hK : derivedCategoryB A' K) :
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app K) := by
  have hFK := derivedCategoryB_derivedPullback_obj_of_exact f A A' hA K hK
  have hε := isIso_derivedCounit_app_of_derivedCategoryB_of_truncation f A hTrunc hCounitPlus _ hFK
  have : IsIso ((derivedPullback f).map
      ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app K)) := by
    have : IsIso ((derivedPullback f).map
        ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app K) ≫
          (derivedPullbackPushforwardAdjunctionOfExact f).counit.app
            ((derivedPullback f).obj K)) := by
      rw [(derivedPullbackPushforwardAdjunctionOfExact f).left_triangle_components K]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _
      ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app ((derivedPullback f).obj K))
  refine (DerivedCategory.isIso_iff _ _).2 fun j ↦ ?_
  have : IsIso (f.pullbackTopos.map
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringSheaf Y.O)) j).map
        ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app K))) :=
    (NatIso.isIso_map_iff (derivedPullbackCompHomologyFunctorIso f j) _).1
      (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor _ j).map _)))
  exact isIso_of_isIso_pullbackTopos_map f A A' hA hEquiv _ (hK j)
    (derivedCategoryB_derivedPushforward_obj_of_truncation f A A' hA hEquiv hUnit hTrunc _ hFK j)

/-- If `H^j(Rf_* K) = H^j(Rf_* τ_{≥ -n} K)` for `K` in `D_A(O)` and `j ≥ -n`, and the counit is an
isomorphism on `D⁺_A(O)`, then `Lf^*` is an equivalence of `D_{A'}(O')` with `D_A(O)`, with inverse
`Rf_*`. -/
def derivedPullbackEquivalenceUnboundedOfTruncation :
    (derivedCategoryB A').FullSubcategory ≌ (derivedCategoryB A).FullSubcategory :=
  let adj := derivedPullbackPushforwardAdjunctionOfExact f
  let hL := adj.fullyFaithfulιCompLeftAdjointOfLE
    (isIso_derivedUnit_app_of_derivedCategoryB_of_truncation f A A' hA hEquiv hUnit hTrunc
      hCounitPlus)
  let hR := adj.fullyFaithfulιCompRightAdjointOfLE
    (isIso_derivedCounit_app_of_derivedCategoryB_of_truncation f A hTrunc hCounitPlus)
  let restricted : (derivedCategoryB A).lift ((derivedCategoryB A').ι ⋙ derivedPullback f)
        (fun K ↦ derivedCategoryB_derivedPullback_obj_of_exact f A A' hA K.obj K.property) ⊣
      (derivedCategoryB A').lift ((derivedCategoryB A).ι ⋙ derivedPushforward f)
        (fun K ↦ derivedCategoryB_derivedPushforward_obj_of_truncation f A A' hA hEquiv hUnit
          hTrunc K.obj K.property) :=
    adj.restrictFullyFaithful (derivedCategoryB A').fullyFaithfulι
      (derivedCategoryB A).fullyFaithfulι (Iso.refl _) (Iso.refl _)
  haveI := hL.full
  haveI := hL.faithful
  haveI := hR.full
  haveI := hR.faithful
  restricted.toEquivalence

end Exact

/-! ### Flat morphisms of ringed sites -/

section Relative

attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} (ringSheaf X.O))] (f : RingedSite.Hom X Y)
  (hf : SheafOfModules.IsFlatMapULift.{u, u, u}
    (DCAG.PullbackFactorization.auxHomH f.toRingedToposSiteHom).fSharp)
  (A : ObjectProperty (SheafOfModules.{u} (ringSheaf X.O)))
  (A' : ObjectProperty (SheafOfModules.{u} (ringSheaf Y.O)))
  [A.IsWeakSerreClass] [A'.IsWeakSerreClass]
  (hA : ∀ M, A' M → A (f.toRingedToposSiteHom.pullbackTopos.obj M))
  (hEquiv : (A.lift (A'.ι ⋙ f.toRingedToposSiteHom.pullbackTopos)
    (fun N ↦ hA N.obj N.property)).IsEquivalence)
  (B : Set X.C)
  (basisCover : ∀ U : X.C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ X.J U ∧ ∀ i, B (𝒰.X i))
  (degreeBound : ∀ V : X.C, B V → ℤ)
  (coverings : ∀ V : X.C, B V → DCAG.Cohomology.CofinalCoveringSystem X.J V)
  (vanishing : ∀ (V : X.C) (hV : B V) (𝒰 : PreZeroHypercover.{u} V),
    (coverings V hV).cov 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ), degreeBound V hV < (p : ℤ) →
      ∀ F : SheafOfModules.{u} (ringSheaf X.O), A F →
        IsZero (DCAG.Cohomology.moduleCohomology (ringSheaf X.O) (𝒰.X i) p F))
  (B' : Set Y.C)
  (basisCover' : ∀ U : Y.C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ Y.J U ∧ ∀ i, B' (𝒰.X i))
  (degreeBound' : ∀ V : Y.C, B' V → ℤ)
  (coverings' : ∀ V : Y.C, B' V → DCAG.Cohomology.CofinalCoveringSystem Y.J V)
  (vanishing' : ∀ (V : Y.C) (hV : B' V) (𝒰 : PreZeroHypercover.{u} V),
    (coverings' V hV).cov 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ), degreeBound' V hV < (p : ℤ) →
      ∀ F : SheafOfModules.{u} (ringSheaf X.O), A F →
        IsZero (DCAG.Cohomology.moduleCohomology (ringSheaf X.O) (f.u.obj (𝒰.X i)) p F))

/-- **Tag 0D7W.** Let `f : (C, O) ⟶ (C', O')` be a flat morphism of ringed sites, and let `A` and
`A'` be weak Serre subcategories of `Mod(O)` and `Mod(O')` such that `f^*` induces an equivalence
`A' ⟶ A` and `M ⟶ Rf_* f^* M` is an isomorphism for every `M` in `A'`. Let the objects of `C` have
coverings by objects of `B`, and those of `C'` coverings by objects of `B'`. Suppose that every
object of `B` has a cofinal system of coverings over whose members the cohomology of the modules in
`A` is zero above a common degree, and that the same holds for every object of `B'` and the images
in `C` of the members of the coverings. Then `Lf^*` is an equivalence of `D_{A'}(O')` with `D_A(O)`.
-/
@[stacks 0D7W]
def derivedPullbackEquivalenceUnboundedRelative
    (hUnit :
      letI := f.toRingedToposSiteHom.pullbackTopos_preservesFiniteLimits
        f.isMorphismOfSites_toRingedToposSiteHom hf
      letI := f.toRingedToposSiteHom.pullbackTopos_preservesFiniteColimits
      letI := pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact f.toRingedToposSiteHom
      ∀ M, A' M → IsIso
        ((derivedPullbackPushforwardAdjunctionOfExact f.toRingedToposSiteHom).unit.app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj M))) :
    (derivedCategoryB A').FullSubcategory ≌ (derivedCategoryB A).FullSubcategory :=
  letI := f.toRingedToposSiteHom.pullbackTopos_preservesFiniteLimits
    f.isMorphismOfSites_toRingedToposSiteHom hf
  letI := f.toRingedToposSiteHom.pullbackTopos_preservesFiniteColimits
  letI := pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact f.toRingedToposSiteHom
  derivedPullbackEquivalenceUnboundedOfTruncation f.toRingedToposSiteHom A A' hA hEquiv hUnit
    (fun K hK n j hj ↦
      OlssonLaszlo.isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation_of_flat
        f A B basisCover degreeBound coverings vanishing B' basisCover' degreeBound' coverings'
        vanishing' 0
        (fun p hp F hF ↦
          have := isLE_derivedPushforward_singleFunctor_obj_of_exact f.toRingedToposSiteHom A A'
            hA hEquiv hUnit F hF
          DerivedCategory.isZero_of_isLE _ 0 (p : ℤ) hp)
        K hK n j (by lia))
    (fun K hK ↦ isIso_derivedCounit_app_of_isIso_homology f.toRingedToposSiteHom
      f.isMorphismOfSites_toRingedToposSiteHom hf K
      ((DerivedCategoryB.isBoundedBelow_iff_exists_isGE K).1 hK.1) fun q ↦
        isIso_derivedCounit_app_singleFunctor_obj_of_exact f.toRingedToposSiteHom A A' hA hEquiv
          hUnit _ (hK.2 q))

end Relative

end DCAG.Cohomology.CohomologicalDescent

end
