/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardReflectsIsomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardOfComplex

/-!
# Cohomology of the derived direct image along an affine morphism of algebraic spaces

Let $f \colon X \to Y$ be an affine morphism of algebraic spaces and $E$ an object of $D(X)$ with
quasi-coherent cohomology. Then $H^i(Rf_*E) \cong f_*H^i(E)$ for every $i$, so $Rf_*E$ has
quasi-coherent cohomology. The derived direct image is any right derived functor of $f_*$.

## Main definitions

* `AlgebraicGeometry.Space.homologyDerivedModulePushforwardIsoOfIsAffineHom`: the isomorphism
  $H^i(Rf_*E) \cong f_*H^i(E)$.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_homologyFunctor_derivedPushforward_of_isAffineHom`:
  $Rf_*$ preserves quasi-coherent cohomology.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

/-- The standard derived category of the modules on an algebraic space.  As a local instance it
fixes the universe, which `HasDerivedCategory.standard` leaves open.  An abbreviation, since it is
that instance. -/
abbrev spaceModulesHasDerivedCategory (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    HasDerivedCategory (Modules.{u, u} B S hS F hF) :=
  HasDerivedCategory.standard _

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

section Pushforward

variable (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
  (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
  (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
  [Rf.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]

include α in
/-- For every morphism $f$ of algebraic spaces, $Rf_*$ preserves lower bounds of the degrees. -/
theorem isGE_obj_of_isRightDerivedFunctor_modulePushforward
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a : ℤ) (hE : E.IsGE a) :
    (Rf.obj E).IsGE a :=
  DCAG.SmallDerivedCategory.isGE_obj_of_isGE (modulePushforward B S hS f) Rf α
    (fun I hI ↦ isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh Rf α I hI)
    E a hE

include α in
/-- For every morphism $f$ of algebraic spaces and $i \le a$, the map
$H^i(Rf_*\tau_{\le a}E) \to H^i(Rf_*E)$ is an isomorphism ([Stacks, Tag 08D4] (1)). -/
theorem isIso_homologyFunctor_map_truncLEι_of_isRightDerivedFunctor
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).map
      (Rf.map ((DerivedCategory.TStructure.t.truncLEι a).app E))) := by
  let := Functor.IsRightDerivedFunctor.commShift Rf α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ
  have : Rf.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS f) Rf α
  let T := Rf.mapTriangle.obj ((DerivedCategory.TStructure.t.triangleLEGE a (a + 1) rfl).obj E)
  have hT : T ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :=
    Rf.map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E)
  have hg : T.obj₃.IsGE (a + 1) :=
    isGE_obj_of_isRightDerivedFunctor_modulePushforward B S hS f Rf α
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E) (a + 1) inferInstance
  have hz : IsZero ((DerivedCategory.homologyFunctor _ i).obj T.obj₃) :=
    T.obj₃.isZero_of_isGE (a + 1) i (by lia)
  have hz' : IsZero ((DerivedCategory.homologyFunctor _ (i - 1)).obj T.obj₃) :=
    T.obj₃.isZero_of_isGE (a + 1) (i - 1) (by lia)
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor _ 0).homologySequence_epi_shift_map_mor₁_iff
      T hT i).2 (hz.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor _ 0).homologySequence_mono_shift_map_mor₁_iff
      T hT (i - 1) i (by lia)).2 (hz'.eq_of_src _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁)

/-- The terms of a quasi-coherent module placed in one degree are quasi-coherent. -/
theorem isQuasicoherentOnSite_singleFunctor_obj_X {Z : AlgebraicSpaces B S hS} (n : ℤ)
    (M : Modules.{u, u} B S hS Z.1 Z.2) (hM : M.IsQuasicoherentOnSite) (k : ℤ) :
    (((CochainComplex.singleFunctor (Modules.{u, u} B S hS Z.1 Z.2) n).obj M).X
      k).IsQuasicoherentOnSite := by
  by_cases hk : k = n
  · subst hk
    exact (SheafOfModules.isQuasicoherentOnSite _).prop_of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M).symm hM
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M k hk)

include hf in
/-- For an affine morphism $f$ and a quasi-coherent module $M$, $(f_*M)[-n] \cong Rf_*(M[-n])$. -/
def rightDerivedModulePushforwardSingleIsoOfIsAffineHom (n : ℤ)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    (DerivedCategory.singleFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).obj
        ((modulePushforward B S hS f).obj M) ≅
      Rf.obj ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj M) :=
  let P := modulePushforward B S hS f
  let K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ :=
    (CochainComplex.singleFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj M
  have := isIso_derivedModulePushforwardUnit_app_of_isQuasicoherentOnSite B S hS f hf Rf α K
    (isQuasicoherentOnSite_singleFunctor_obj_X B S hS n M hM)
  (DerivedCategory.singleFunctorIsoCompQ (Modules.{u, u} B S hS Y.1 Y.2) n).app (P.obj M) ≪≫
    (DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) n).app M)).symm ≪≫
    ((DerivedCategory.quotientCompQhIso (Modules.{u, u} B S hS Y.1 Y.2)).app
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    (DerivedCategory.Qh.mapIso ((P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K)).symm ≪≫
    asIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
      (ComplexShape.up ℤ)).obj K)) ≪≫
    Rf.mapIso ((DerivedCategory.quotientCompQhIso (Modules.{u, u} B S hS X.1 X.2)).app K ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (Modules.{u, u} B S hS X.1 X.2) n).app M).symm)

/-- For an affine morphism $f$ and a quasi-coherent module $M$, $H^n(Rf_*(M[-n])) \cong f_*M$. -/
def homologyRightDerivedModulePushforwardSingleIsoOfIsAffineHom (n : ℤ)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).obj
        (Rf.obj ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj M)) ≅
      (modulePushforward B S hS f).obj M :=
  ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).mapIso
      (rightDerivedModulePushforwardSingleIsoOfIsAffineHom B S hS f hf Rf α n M hM)).symm ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (Modules.{u, u} B S hS Y.1 Y.2) n).app
      ((modulePushforward B S hS f).obj M)

include hf α in
/-- For an affine morphism $f$, $E$ in $D_{QCoh}(X)$ and $i \ge b$, the map $H^i(Rf_*E) \to
H^i(Rf_*\tau_{\ge b}E)$ is an isomorphism ([Stacks, Tag 08D4] (2)). -/
theorem isIso_homologyFunctor_map_derivedModulePushforward_truncGEπ
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite)
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).map
      (Rf.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))) := by
  let := Functor.IsRightDerivedFunctor.commShift Rf α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ
  have : Rf.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS f) Rf α
  let T := Rf.mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLEGE (b - 1) b (by lia)).obj E)
  have hT : T ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :=
    Rf.map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E)
  have hl : T.obj₁.IsLE (b - 1) :=
    isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf Rf α _
      (DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
        E hcoh (b - 1)) (b - 1)
      (DerivedCategory.TStructure.t.isLE_truncLE_obj E (b - 1) (b - 1) le_rfl)
  have : Mono ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).map T.mor₂) :=
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) 0
      ).homologySequence_mono_shift_map_mor₂_iff T hT i).2
        ((T.obj₁.isZero_of_isLE (b - 1) i (by lia)).eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).map T.mor₂) :=
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) 0
      ).homologySequence_epi_shift_map_mor₂_iff T hT i (i + 1) rfl).2
        ((T.obj₁.isZero_of_isLE (b - 1) (i + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).map T.mor₂)

include hf in
/-- For an affine morphism $f$ and $E$ in $D_{QCoh}(X)$ concentrated in degree $i$,
$H^i(Rf_*E) \cong f_*H^i(E)$. -/
def homologyDerivedModulePushforwardIsoOfIsGEOfIsLE
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (i : ℤ) [E.IsGE i] [E.IsLE i]
    (hE : ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite) :
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj (Rf.obj E) ≅
      (modulePushforward B S hS f).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E) :=
  let h := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE i
  let e : E ≅ (DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj h.choose :=
    h.choose_spec.some
  let eM := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (Modules.{u, u} B S hS X.1 X.2) i).app h.choose
  (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).mapIso (Rf.mapIso e) ≪≫
    homologyRightDerivedModulePushforwardSingleIsoOfIsAffineHom B S hS f hf Rf α i h.choose
      ((SheafOfModules.isQuasicoherentOnSite _).prop_of_iso eM hE) ≪≫
    ((modulePushforward B S hS f).mapIso eM).symm

include hf in
/-- For an affine morphism $f$ and $E$ in $D_{QCoh}(X)$, $H^i(Rf_*E) \cong f_*H^i(E)$ for every
$i$. -/
def homologyDerivedModulePushforwardIsoOfIsAffineHom
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj (Rf.obj E) ≅
      (modulePushforward B S hS f).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E) := by
  let PA := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  let HA := DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i
  let HB := DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i
  let E₁ := (DerivedCategory.TStructure.t.truncGE i).obj E
  let E₂ := (DerivedCategory.TStructure.t.truncLE i).obj E₁
  have hcoh₂ : PA (HA.obj E₂) :=
    DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj PA E₁
      (DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj PA E hcoh i) i i
  have : E₂.IsGE i := inferInstanceAs (((DerivedCategory.TStructure.t.truncLE i).obj E₁).IsGE i)
  have : E₂.IsLE i := inferInstanceAs (((DerivedCategory.TStructure.t.truncLE i).obj E₁).IsLE i)
  have := isIso_homologyFunctor_map_derivedModulePushforward_truncGEπ B S hS f hf Rf α
    E hcoh i i le_rfl
  have := isIso_homologyFunctor_map_truncLEι_of_isRightDerivedFunctor B S hS f Rf α E₁ i i le_rfl
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app i i le_rfl E
  have := DerivedCategory.isIso_homologyMap_truncLEι_app i i le_rfl E₁
  exact asIso (HB.map (Rf.map ((DerivedCategory.TStructure.t.truncGEπ i).app E))) ≪≫
    (asIso (HB.map (Rf.map ((DerivedCategory.TStructure.t.truncLEι i).app E₁)))).symm ≪≫
    homologyDerivedModulePushforwardIsoOfIsGEOfIsLE B S hS f hf Rf α E₂ i hcoh₂ ≪≫
    (modulePushforward B S hS f).mapIso
      (asIso (HA.map ((DerivedCategory.TStructure.t.truncLEι i).app E₁)) ≪≫
        (asIso (HA.map ((DerivedCategory.TStructure.t.truncGEπ i).app E))).symm)

include α in
/-- For an affine morphism $f$ and $E$ in $D_{QCoh}(X)$, the cohomology sheaves of $Rf_*E$ are
quasi-coherent ([Stacks, Tag 08D5] (1) for an affine morphism). -/
theorem isQuasicoherentOnSite_homologyFunctor_derivedPushforward_of_isAffineHom
    (hf : IsAffineHom B S hS f.hom) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X.1 X.2) i).obj E).IsQuasicoherentOnSite) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj
      (Rf.obj E)).IsQuasicoherentOnSite :=
  (SheafOfModules.isQuasicoherentOnSite _).prop_of_iso
    (homologyDerivedModulePushforwardIsoOfIsAffineHom B S hS f hf Rf α E hcoh i).symm
    (pushforwardPreservesQuasicoherence_of_isAffineHom B S hS f hf _ (hcoh i))

end Pushforward

end AlgebraicGeometry.Space
