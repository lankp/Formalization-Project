/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RecoveryExtend/FiniteLocallyFreeRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# Direct summands of finite locally free modules

## Main definitions

* `DCAG.SheafOfModules.presentationOfRetractFree`: a presentation of a retract of a free module.

## Main results

* `DCAG.SheafOfModules.isFiniteLocallyFree_of_retract`: on a space whose stalks are local rings, a
  direct summand of a finite locally free module is finite locally free.

## References

* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.SheafOfModules

/-- An isomorphism with a free module along an isomorphism of the rings. -/
private noncomputable def linearEquivOfRingEquiv
    {S K M ι : Type u} [Ring S] [Ring K] [AddCommGroup M] [Module S M] [Module K M]
    (eR : S ≃+* K) (hscalar : ∀ (s : S) (m : M), eR s • m = s • m)
    (e : M ≃ₗ[K] (ι →₀ K)) : M ≃ₗ[S] (ι →₀ S) := by
  letI : Module S K := Module.compHom K eR.toRingHom
  let e' : M ≃ₗ[S] (ι →₀ K) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' s m := calc
        e (s • m) = e (eR s • m) := by rw [hscalar]
        _ = eR s • e m := e.map_smul _ _
        _ = s • e m := rfl }
  let ce : K ≃ₗ[S] S :=
    { toFun := eR.symm
      invFun := eR
      left_inv := eR.apply_symm_apply
      right_inv := eR.symm_apply_apply
      map_add' := eR.symm.map_add
      map_smul' := by
        intro s c
        change eR.symm (eR s * c) = s * eR.symm c
        apply eR.injective
        simp }
  exact e'.trans (Finsupp.mapRange.linearEquiv (α := ι) ce)

/-- A trivialization of `F` over `U` from an isomorphism of its restriction with a free module. -/
private noncomputable def trivializationOfFreeIso
    {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {F : _root_.SheafOfModules.{u} R} (U : Opens X) (I : Type u)
    (e : _root_.SheafOfModules.free I ≅ F.over U) :
    LocallyFreeRank.Trivialization X R F U where
  ι := I
  iso :=
    (_root_.SheafOfModules.mapFreeIso (U.sheafOfModulesEquivOver R).functor I
        (U.sheafOfModulesEquivOverUnit R) ≪≫
      (U.sheafOfModulesEquivOver R).functor.mapIso e ≪≫
      (show (U.sheafOfModulesEquivOver R).functor.obj (F.over U) ≅
        LocallyFreeRank.restrictMod X U R F from Iso.refl _)).symm

/-- If the restriction of a module to `U` is free on `I`, then so are its stalks at the points of
`U`. -/
private lemma exists_stalk_linearEquiv_of_freeIso
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (H : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O))
    (U : Opens X) (I : Type u)
    (e : _root_.SheafOfModules.free I ≅ H.over U) (x : X) (hx : x ∈ U) :
    Nonempty (ToType (TopCat.Presheaf.stalk H.val.presheaf x)
      ≃ₗ[ToType (TopCat.Presheaf.stalk O.obj x)]
      (I →₀ ToType (TopCat.Presheaf.stalk O.obj x))) :=
  LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp X O H x hx
    (trivializationOfFreeIso U I e)

/-- A retraction of modules is a retraction on stalks. -/
private lemma stalkLMap_comp_eq_id
    {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {F H : _root_.SheafOfModules.{u} R}
    (i : F ⟶ H) (r : H ⟶ F) (hir : i ≫ r = 𝟙 F) (x : X) :
    (LocallyFreeRank.stalkLMap r.val x).comp (LocallyFreeRank.stalkLMap i.val x) =
      LinearMap.id := by
  have hval : i.val ≫ r.val = 𝟙 F.val := congrArg _root_.SheafOfModules.Hom.val hir
  set si := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf R.obj).map i.val) with hsi
  set sr := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf R.obj).map r.val) with hsr
  have hmorph : si ≫ sr = 𝟙 _ := by
    rw [hsi, hsr, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      hval, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  ext m
  have hm := congrArg (fun φ ↦ (ConcreteCategory.hom φ) m) hmorph
  have hEval := ConcreteCategory.comp_apply (C := AddCommGrpCat.{u}) si sr m
  have hId := ConcreteCategory.id_apply (C := AddCommGrpCat.{u})
    (X := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((PresheafOfModules.toPresheaf R.obj).obj F.val)) (x := m)
  exact hEval.symm.trans (hm.trans hId)

/-- A presentation of a retract of a free module. -/
noncomputable def presentationOfRetractFree
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : _root_.SheafOfModules.{u} R} {I : Type u}
    (i : F ⟶ _root_.SheafOfModules.free I) (r : _root_.SheafOfModules.free I ⟶ F)
    (hir : i ≫ r = 𝟙 F) : F.Presentation := by
  let f := 𝟙 (_root_.SheafOfModules.free (R := R) I) - r ≫ i
  have hfg : f ≫ r = 0 := by simp [f, hir]
  exact _root_.SheafOfModules.presentationOfIsCokernelFree f r hfg <|
    Limits.CokernelCofork.IsColimit.ofπ r hfg
      (fun k _ ↦ i ≫ k)
      (fun k hk ↦ by
        change (𝟙 _ - r ≫ i) ≫ k = 0 at hk
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hk
        simpa only [Category.assoc] using hk.symm)
      (fun k _ m hm ↦ by
        rw [← Category.id_comp m, ← hir, Category.assoc, hm])

/-- The presentation of a retract of a finite free module is finite. -/
instance presentationOfRetractFree_isFinite
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : _root_.SheafOfModules.{u} R} {I : Type u} [Finite I]
    (i : F ⟶ _root_.SheafOfModules.free I) (r : _root_.SheafOfModules.free I ⟶ F)
    (hir : i ≫ r = 𝟙 F) : (presentationOfRetractFree i r hir).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite I)⟩

/-- A retract of a finite locally free module is of finite presentation. -/
private lemma isFinitePresentation_of_retract
    {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {F H : _root_.SheafOfModules.{u} R}
    (i : F ⟶ H) (r : H ⟶ F) (hir : i ≫ r = 𝟙 F)
    (hH : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := R) H) :
    F.IsFinitePresentation := by
  classical
  obtain ⟨q, hq, hqf⟩ := hH.exists_isFiniteLocallyFreeData
  have : q.IsLocallyFreeData := hq
  have : q.IsFiniteType := hqf
  let σ : F.QuasicoherentData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      presentation j := by
        have hπ : IsIso (q.generators j).π := hq.isIso j
        refine presentationOfRetractFree
          ((_root_.SheafOfModules.overFunctor R (q.X j)).map i ≫ inv (q.generators j).π)
          ((q.generators j).π ≫ (_root_.SheafOfModules.overFunctor R (q.X j)).map r) ?_
        rw [Category.assoc, IsIso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, hir,
          CategoryTheory.Functor.map_id] }
  refine { exists_quasicoherentData := ⟨σ,
    _root_.SheafOfModules.QuasicoherentData.IsFinitePresentation.mk (q := σ) (fun j ↦ ?_)⟩ }
  dsimp [σ]
  have : Finite (q.generators j).I := (hqf.isFiniteType j).finite
  infer_instance

/-- A retract of a free module of finite rank over a local ring is free of finite rank. -/
private lemma exists_free_of_retract {S M N ι : Type u} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [Finite ι]
    (e : M ≃ₗ[S] (ι →₀ S)) (i : N →ₗ[S] M) (r : M →ₗ[S] N) (h : r ∘ₗ i = LinearMap.id) :
    ∃ n : ℕ, Nonempty (N ≃ₗ[S] (ULift.{u} (Fin n) →₀ S)) := by
  let b := (Finsupp.basisSingleOne (R := S) (ι := ι)).map e.symm
  have : Module.Free S M := Module.Free.of_basis b
  have : Module.Finite S M := Module.Finite.of_basis b
  have : Module.Flat S N := Module.Flat.of_retract i r h
  have : Module.Finite S N := Module.Finite.of_surjective r fun y ↦
    ⟨i y, LinearMap.congr_fun h y⟩
  have : Module.Free S N := Module.free_of_flat_of_isLocalRing
  let c := Module.Free.chooseBasis S N
  have : Finite (Module.Free.ChooseBasisIndex S N) := Module.Finite.finite_basis c
  let _ : Fintype (Module.Free.ChooseBasisIndex S N) := Fintype.ofFinite _
  exact ⟨_, ⟨c.repr.trans ((Finsupp.domLCongr (Fintype.equivFin _)).trans
    (Finsupp.domLCongr Equiv.ulift.symm))⟩⟩

/-- The stalks of a retract of a finite locally free module are free of finite rank. -/
private lemma exists_free_stalk_of_retract
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    {F H : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)}
    (i : F ⟶ H) (r : H ⟶ F) (hir : i ≫ r = 𝟙 F)
    (hH : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      (R := LocallyFreeRank.toRingSheaf X O) H)
    (hloc : ∀ y : X, IsLocalRing (ToType (TopCat.Presheaf.stalk O.obj y))) (x : X) :
    ∃ n : ℕ, Nonempty
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)
        ≃ₗ[ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (LocallyFreeRank.toRingSheaf X O).obj x)]
        (ULift.{u} (Fin n) →₀ ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (LocallyFreeRank.toRingSheaf X O).obj x))) := by
  let S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
    (LocallyFreeRank.toRingSheaf X O).obj x)
  let K := ToType (TopCat.Presheaf.stalk O.obj x)
  let eR : S ≃+* K := SemilinearStalk.commStalkRingEquiv O.obj x
  let _ : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun a b ↦ eR.injective (by simp only [map_mul, mul_comm]) }
  have : IsLocalRing K := hloc x
  have : IsLocalRing S := eR.symm.isLocalRing
  obtain ⟨q, hq, hqf⟩ := hH.exists_isFiniteLocallyFreeData
  obtain ⟨j, hxj⟩ := ((Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop).exists_mem x
  have hfin : Finite (q.generators j).I := (hqf.isFiniteType j).finite
  have hiso : IsIso (q.generators j).π := hq.isIso j
  obtain ⟨eH⟩ := exists_stalk_linearEquiv_of_freeIso O H (q.X j) (q.generators j).I
    (asIso (q.generators j).π) x hxj
  have e : ToType (TopCat.Presheaf.stalk H.val.presheaf x) ≃ₗ[S]
      ((q.generators j).I →₀ S) :=
    linearEquivOfRingEquiv eR (fun s m ↦ SemilinearStalk.comm_smul_eq O.obj x H.val s m) eH
  let i' := LocallyFreeRank.stalkLMap i.val x
  let r' := LocallyFreeRank.stalkLMap r.val x
  have h : r'.comp i' = LinearMap.id := stalkLMap_comp_eq_id i r hir x
  exact exists_free_of_retract e i' r' h



/-- The generating sections that an isomorphism `free I ≅ F` gives are a basis. -/
private lemma isIso_ofEpi_free_generatingSections_π
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {N : _root_.SheafOfModules.{u} R} (I : Type u)
    (p : _root_.SheafOfModules.free I ⟶ N) [IsIso p] :
    IsIso ((_root_.SheafOfModules.free.generatingSections I).ofEpi p).π := by
  have h₁ : IsIso (_root_.SheafOfModules.free.generatingSections (R := R) I).π :=
    inferInstance
  rw [_root_.SheafOfModules.GeneratingSections.ofEpi_π]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ ‹IsIso p›

/-- The generating sections that an epimorphism from a finite free module gives are finitely many.
-/
private lemma isFiniteType_ofEpi_free_generatingSections
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {N : _root_.SheafOfModules.{u} R} (I : Type u) [Finite I]
    (p : _root_.SheafOfModules.free I ⟶ N) [Epi p] :
    ((_root_.SheafOfModules.free.generatingSections I).ofEpi p).IsFiniteType :=
  ⟨inferInstanceAs (Finite I)⟩

/-- Local generators from bases near every point. -/
private noncomputable def freeChartsData
    {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (F : _root_.SheafOfModules.{u} R) (U : X → Opens X) (n : X → ℕ)
    (hxU : ∀ x, x ∈ U x)
    (he : ∀ x, Nonempty (F.over (U x) ≅ _root_.SheafOfModules.free (ULift.{u} (Fin (n x))))) :
    F.LocalGeneratorsData where
  I := X
  X := U
  coversTop := (Opens.coversTop_iff (X : Type u) U).mpr <|
    Opens.ext <| Set.eq_univ_of_forall fun x ↦ le_iSup U x (hxU x)
  generators := fun x ↦
    (_root_.SheafOfModules.free.generatingSections
      (ULift.{u} (Fin (n x)))).ofEpi (he x).some.inv

/-- A module that has a finite basis near every point is finite locally free. -/
private lemma isFiniteLocallyFree_of_free_charts
    {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (F : _root_.SheafOfModules.{u} R) (U : X → Opens X) (n : X → ℕ)
    (hxU : ∀ x, x ∈ U x)
    (he : ∀ x, Nonempty (F.over (U x) ≅ _root_.SheafOfModules.free (ULift.{u} (Fin (n x))))) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := R) F := by
  classical
  exact (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk.{u, u, u}
    (C := Opens X) (M := F)) ⟨freeChartsData F U n hxU he,
      { isIso := fun x ↦ isIso_ofEpi_free_generatingSections_π _ (he x).some.inv },
      { isFiniteType := fun x ↦ isFiniteType_ofEpi_free_generatingSections _ (he x).some.inv }⟩

/-- On a space whose stalks are local rings, a direct summand of a finite locally free module is
finite locally free. -/
@[stacks 0BCI, sga "6 I 2.15.1" "ringed space case"]
theorem isFiniteLocallyFree_of_retract
    {X : TopCat.{u}} {O : TopCat.Sheaf CommRingCat.{u} X}
    [∀ x : X, IsLocalRing (ToType (O.presheaf.stalk x))]
    {F H : _root_.SheafOfModules.{u}
      ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat)).obj O)}
    (hF : Nonempty (@Retract (_root_.SheafOfModules.{u}
      ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat)).obj O))
      _root_.SheafOfModules.instCategory F H))
    (hH : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      (R := (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat)).obj O) H) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      (R := (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat)).obj O) F := by
  classical
  obtain ⟨i, r, hir⟩ := hF.some
  have hchart : ∀ x : X, ∃ U : Opens X, ∃ m : ℕ, x ∈ U ∧
      Nonempty (F.over U ≅ _root_.SheafOfModules.free (ULift.{u} (Fin m))) := by
    intro x
    obtain ⟨m, hx⟩ := exists_free_stalk_of_retract O i r hir hH (fun y ↦ inferInstance) x
    obtain ⟨U, hxU, e⟩ := exists_iso_free_over_of_stalk_iso_free F
      (isFinitePresentation_of_retract i r hir hH) x m hx
    exact ⟨U, m, hxU, e⟩
  choose U n hxU he using hchart
  exact isFiniteLocallyFree_of_free_charts F U n hxU he

end DCAG.SheafOfModules
