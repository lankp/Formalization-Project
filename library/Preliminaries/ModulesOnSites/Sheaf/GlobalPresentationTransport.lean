/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalPresentationTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# Global presentations along a functor

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace DCAG.SheafOfModules.GlobalPresentationTransport

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A coproduct of copies of `B` is one of copies of `A ≅ B`. -/
def isColimitCofanPrecompose
    {D : Type*} [Category D] {I : Type*} {A B Z : D}
    (e : A ≅ B) (f : I → (B ⟶ Z)) (h : IsColimit (Cofan.mk Z f)) :
    IsColimit (Cofan.mk Z (fun i ↦ e.hom ≫ f i)) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ Cofan.IsColimit.desc h (fun i ↦ e.inv ≫ s.inj i)) ?_ ?_
  · intro s i
    simpa [Category.assoc] using
      congrArg (fun g ↦ e.hom ≫ g) (Cofan.IsColimit.fac h (fun i ↦ e.inv ≫ s.inj i) i)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext h
    intro i
    have hi := hm i
    dsimp at hi
    rw [Cofan.IsColimit.fac h (fun i ↦ e.inv ≫ s.inj i) i]
    simpa [Category.assoc] using congrArg (fun g ↦ e.inv ≫ g) hi

private theorem hasGlobalPresentation_of_functor_aux {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat} {C' : Type u} [Category.{v, u} C']
    {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{w}} {M : SheafOfModules.{w} R}
    {F₀ : SheafOfModules.{w} R ⥤ SheafOfModules.{w} R'}
    {F : SheafOfModules.{max u v w} R ⥤ SheafOfModules.{max u v w} R'}
    (η₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R'))
    (ηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M))
    [PreservesColimitsOfSize.{max u v w, max u v w, max (max u v) w, max (max u v) w,
        max (max (u + 1) (v + 1)) (w + 1), max (max (u + 1) (v + 1)) (w + 1)}
      F] [F.PreservesZeroMorphisms] {I K : Type (max u v w)} {P Q : SheafOfModules R}
    (ι : I → ((SheafOfModules.unit R).uliftForPresentation ⟶ P))
    (κ : K → ((SheafOfModules.unit R).uliftForPresentation ⟶ Q)) {a : Q ⟶ P}
    {b : P ⟶ M.uliftForPresentation} (hab : a ≫ b = 0)
    [hc : Nonempty (IsColimit (CokernelCofork.ofπ b hab))]
    [hP' : Nonempty (IsColimit (Cofan.mk (F.obj P) fun (i : I) ↦ η₁.inv ≫ F.map (ι i)))]
    [hQ' : Nonempty (IsColimit (Cofan.mk (F.obj Q) fun (i : K) ↦ η₁.inv ≫ F.map (κ i)))] :
    let b' : F.obj P ⟶ SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M) :=
      F.map b ≫ ηM.hom
    F.map a ≫ b' = 0 → (F₀.obj M).HasGlobalPresentation := by
  intro b' hab'
  classical
  let c' := CokernelCofork.ofπ b' hab'
  have hcMap : IsColimit (F.mapCocone (CokernelCofork.ofπ b hab)) :=
    isColimitOfPreserves F hc.some
  have hc' : IsColimit c' := by
    let d := (parallelPair a 0) ⋙ F
    let i₁ : d ≅ parallelPair (F.map a) (F.map 0) := by
      refine NatIso.ofComponents (fun j ↦ ?_) ?_
      · cases j <;> exact Iso.refl _
      rintro _ _ (_ | _ | _) <;> simp [d]
    let i₂ : parallelPair (F.map a) (F.map 0) ≅ parallelPair (F.map a) 0 :=
      parallelPairIsoMk (Iso.refl (F.obj Q)) (Iso.refl (F.obj P))
    let i := i₁ ≪≫ i₂
    exact (IsColimit.equivOfNatIsoOfIso i (F.mapCocone (CokernelCofork.ofπ b hab)) c'
      (Cocone.ext ηM (by rintro (_ | _) <;>
        simp [c', b', d, i, i₁, i₂, parallelPairIsoMk, NatIso.ofComponents_inv_app]))).toFun hcMap
  exact ⟨I, K, F.obj P, F.obj Q, _, _, hP', hQ', F.map a, b', hab', ⟨hc'⟩⟩

/-- A functor that preserves colimits and zero morphisms and takes the structure sheaf to the
structure sheaf preserves global presentations. -/
theorem hasGlobalPresentation_of_functor
    {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{w}}
    (M : SheafOfModules.{w} R)
    {F₀ : SheafOfModules.{w} R ⥤ SheafOfModules.{w} R'}
    {F : SheafOfModules.{max u v w} R ⥤ SheafOfModules.{max u v w} R'}
    (hF : PreservesColimitsOfSize.{max u v w, max u v w} F)
    (hF₀ : F.PreservesZeroMorphisms)
    (η₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R'))
    (ηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M)) :
    M.HasGlobalPresentation → (F₀.obj M).HasGlobalPresentation := by
  classical
  have := hF
  have := hF₀
  let _ : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink F
  rintro ⟨I, K, P, Q, ι, κ, hP, hQ, a, b, hab, hc⟩
  have key : ∀ (S : SheafOfModules.{max u v w} R) (T : Type (max u v w))
      (g : T → (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit R) ⟶ S)), IsColimit (Cofan.mk S g) →
      Nonempty (IsColimit (Cofan.mk (F.obj S) (fun i ↦ η₁.inv ≫ F.map (g i)))) :=
    fun S T g h ↦ ⟨isColimitCofanPrecompose η₁.symm _
      ((Cofan.isColimitMapCoconeEquiv F _ (Cofan.mk S g)).toFun (isColimitOfPreserves F h))⟩
  have hP' := key P I ι hP.some
  have hQ' := key Q K κ hQ.some
  let b' : F.obj P ⟶ SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M) :=
    F.map b ≫ ηM.hom
  have hmap : F.map a ≫ F.map b = 0 := by simpa using congrArg F.map hab
  have hab' : F.map a ≫ b' = 0 := by simp [b', reassoc_of% hmap]
  exact hasGlobalPresentation_of_functor_aux η₁ ηM ι κ hab hab'

end Transport

section Restriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Direct images of modules commute with the lift of the universe. -/
noncomputable def pushforwardUliftIso
    {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'}
    {R' : Sheaf J' RingCat.{w}} {G : C' ⥤ C} [Functor.IsContinuous G J' J]
    (φ : R' ⟶ (G.sheafPushforwardContinuous RingCat.{w} J' J).obj R)
    (N : SheafOfModules.{w} R) :
    (SheafOfModules.pushforward.{max t w} φ).obj
        (SheafOfModules.uliftForPresentation.{u, v, w, w, t} N) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, t}
        ((SheafOfModules.pushforward.{w} φ).obj N) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro X Y f; ext x; rfl))

private theorem hasGlobalPresentation_overMap_aux {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat} {M : SheafOfModules.{w} R} {X Y : C}
    {f : X ⟶ Y} (h : (M.over Y).HasGlobalPresentation)
    [hF : PreservesColimitsOfSize.{max u v w, max u v w}
      (SheafOfModules.overMap.{max u v w} R f)]
    [hF₀ : (SheafOfModules.overMap.{max u v w} R f).PreservesZeroMorphisms]
    (hη₁ : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
      (SheafOfModules.unit (R.over Y))) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
      (SheafOfModules.unit (R.over X))) :
    (M.over X).HasGlobalPresentation := by
  have hηM : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w} (M.over Y)) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        ((SheafOfModules.overMap.{w} R f).obj (M.over Y)) :=
    pushforwardUliftIso.{max u v, v, w, max u v w} (Sheaf.pushforwardOverMapIso R f).inv
      (M.over Y)
  exact SheafOfModules.HasGlobalPresentation.of_iso ((SheafOfModules.overFunctorMap R f).app M)
    (hasGlobalPresentation_of_functor.{max u v, v, w} (M.over Y)
      (F₀ := SheafOfModules.overMap.{w} R f)
      (F := SheafOfModules.overMap.{max u v w} R f) hF hF₀ hη₁ hηM h)

/-- If `M|_Y` has a global presentation, then so does `M|_X` for `X ⟶ Y`. -/
theorem hasGlobalPresentation_overMap (M : SheafOfModules.{w} R) {X Y : C} (f : X ⟶ Y)
    (h : (M.over Y).HasGlobalPresentation) : (M.over X).HasGlobalPresentation := by
  have h1 : HasSheafify (J.over X) AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over X)
  have h2 : (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over X)
  have h3 : HasSheafify (J.over Y) AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over Y)
  have h4 : (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over Y)
  have hF : PreservesColimitsOfSize.{max u v w, max u v w}
      (SheafOfModules.overMap.{max u v w} R f) :=
    DCAG.SheafOfModules.overMap_preservesColimits.{u, v, max u v w, w} R f
  have hF₀ : (SheafOfModules.overMap.{max u v w} R f).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hη₁ : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over Y))) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over X)) :=
    pushforwardUliftIso.{max u v, v, w, max u v w} (Sheaf.pushforwardOverMapIso R f).inv
        (SheafOfModules.unit (R.over Y)) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{max u v, v, w, w, max u v w}
        (SheafOfModules.overMapUnitIso f)
  exact hasGlobalPresentation_overMap_aux h hη₁

end Restriction

end DCAG.SheafOfModules.GlobalPresentationTransport
