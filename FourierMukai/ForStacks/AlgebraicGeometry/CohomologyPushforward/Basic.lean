/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.CohomologyPushforward.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismOnARingedSite
import FourierMukai.ForStacks.AlgebraicGeometry.CohomologyPullback.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkPullback.Basic
import StacksFrontier.Algebra.Homology.AdjunctionCounitHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreNatTransDevissage
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.AlgebraicGeometry.DerivedAffineMorphism.ReflectsIsomorphismsAffineHom
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChange

/-!
# Cohomology sheaves of the derived direct image: when the map is an isomorphism

The map $H^m(\mathbf{R}g_*L) \to g_*H^m(L)$ is an isomorphism if `L` has no cohomology in degrees
below `m`, and for every `L` with quasi-coherent cohomology if `g` is affine.  On stalks it is
compatible with the map $H^m(\mathbf{R}g_*L)_{g(x)} \to H^m(L)_x$.

## Main results

* `Stacks.Duality.isIso_cohomologyPushforwardMap_app_of_isGE`,
  `Stacks.Duality.isIso_cohomologyPushforwardMap_app_of_isAffineHom`
* `Stacks.Duality.pushforwardStalkMap_germ`
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DerivedCategory
open Stacks.ModuleSkyscraper Stacks.Cohomology.HypercohomologyEdge
open Stacks.Cohomology

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory

universe u

namespace Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B] (F : A ⥤ B) [F.Additive]
  [Limits.PreservesFiniteLimits F]

/-- For a left exact functor `F` and a complex `K` with $K^i = 0$ for $i < m$, the map
$H^m(F(K)) \to F(H^m(K))$ is an isomorphism. -/
theorem isIso_homologyComparison_of_isStrictlyGE (K : CochainComplex A ℤ) (m : ℤ)
    [K.IsStrictlyGE m] : IsIso (homologyComparison F K m) := by
  have h0 : Limits.IsZero (K.X (m - 1)) := K.isZero_of_isStrictlyGE m _ (by lia)
  have h1 : IsIso (K.homologyπ m) :=
    K.isIso_homologyπ (m - 1) m (by simp) (h0.eq_of_src _ _)
  have h2 : IsIso (((F.mapHomologicalComplex (.up ℤ)).obj K).homologyπ m) :=
    HomologicalComplex.isIso_homologyπ _ (m - 1) m (by simp) ((F.map_isZero h0).eq_of_src _ _)
  have h3 := homologyπ_comp_homologyComparison F K m
  have h4 := isIso_cyclesComparison F K m
  rw [← isIso_comp_left_iff (((F.mapHomologicalComplex (.up ℤ)).obj K).homologyπ m), h3]
  infer_instance

end Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

namespace Stacks.Duality

/-- The diagram chase of `derivedPullback_map_complexPushforwardUnit`. -/
private theorem pullback_unit_chase {D : Type*} [Category D]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ : D}
    (f₁ : o₀ ⟶ o₁) {f₂ : o₁ ⟶ o₂} {f₃ : o₂ ⟶ o₃} {f₄ : o₃ ⟶ o₄} {ε' : o₄ ⟶ o₅} {ε : o₃ ⟶ o₆}
    {r : o₆ ⟶ o₅} {c' : o₂ ⟶ o₇} {k : o₇ ⟶ o₆} {c : o₁ ⟶ o₈} {m : o₈ ⟶ o₇} {d : o₈ ⟶ o₉}
    {n : o₉ ⟶ o₆} {q : o₉ ⟶ o₁₀} {t : o₁₀ ⟶ o₅} (h1 : f₄ ≫ ε' = ε ≫ r) (h : f₃ ≫ ε = c' ≫ k)
    (h2 : f₂ ≫ c' = c ≫ m) (h4 : m ≫ k = d ≫ n) (h3 : n ≫ r = q ≫ t) :
    f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ ε' = (f₁ ≫ c ≫ d ≫ q) ≫ t := by
  rw [h1, reassoc_of% h, reassoc_of% h2, reassoc_of% h4, h3]
  simp only [Category.assoc]

/-- The diagram chase of `cohomologyPullbackMap_complexPushforwardUnit`. -/
private theorem homology_chase {D : Type*} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : D}
    {f₁ : o₀ ⟶ o₁} {f₂ : o₁ ⟶ o₂} {f₃ : o₂ ⟶ o₃} {f₄ : o₃ ⟶ o₅} {a : o₂ ⟶ o₄} {b : o₄ ⟶ o₅}
    {c : o₀ ⟶ o₆} {d : o₆ ⟶ o₄} {e : o₆ ⟶ o₅} (h1 : f₁ ≫ f₂ ≫ a = c ≫ d)
    (h3 : f₃ ≫ f₄ = a ≫ b) (h2 : d ≫ b = e) : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = c ≫ e := by
  rw [h3, reassoc_of% h1, h2]

/-- An identity between morphisms `a ⟶ R.obj n`, checked on their adjoints. -/
private theorem comp_homEquiv_comp_map {C D : Type*} [Category C] [Category D]
    {P : D ⥤ C} {R : C ⥤ D}
    (adj : P ⊣ R) {a b c : D} {m n : C} {f : a ⟶ b} {v : P.obj b ⟶ m} {r : m ⟶ n} {q : a ⟶ c}
    {s : c ⟶ R.obj n} (h : P.map f ≫ v ≫ r = P.map q ≫ P.map s ≫ adj.counit.app n) :
    f ≫ adj.homEquiv _ _ v ≫ R.map r = q ≫ s := by
  rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, h, ← Category.assoc,
    ← P.map_comp, ← adj.homEquiv_counit (g := q ≫ s), Equiv.apply_symm_apply]

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The canonical map $g_*K \to \mathbf{R}g_*K$ of the derived category, for a complex `K`. -/
def complexPushforwardUnit (K : CochainComplex X.Modules ℤ) :
    Q.obj (((Scheme.Modules.pushforward g).mapHomologicalComplex (.up ℤ)).obj K) ⟶
      (derivedPushforward g).obj (Q.obj K) :=
  (quotientCompQhIso Y.Modules).inv.app _ ≫
    Qh.map (((Scheme.Modules.pushforward g).mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
      (derivedPushforwardUnit g).app ((HomotopyCategory.quotient _ (.up ℤ)).obj K) ≫
        (derivedPushforward g).map ((quotientCompQhIso X.Modules).hom.app K)

/-- The adjoint $\mathbf{L}g^*g_*K \to K$ of the canonical map $g_*K \to \mathbf{R}g_*K$ is
$\mathbf{L}g^*g_*K \to g^*g_*K \to K$. -/
theorem derivedPullback_map_complexPushforwardUnit (K : CochainComplex X.Modules ℤ) :
    (derivedPullback g).map (complexPushforwardUnit g K) ≫ (derivedAdjunction g).counit.app _ =
      (derivedPullbackCounit g).app _ ≫ Q.map ((NatTrans.mapHomologicalComplex
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit (.up ℤ)).app K) := by
  have h : (derivedPullback g).map ((derivedPushforwardUnit g).app _) ≫
      (derivedAdjunction g).counit.app _ = _ :=
    DerivedAdjunctionOnRingedSpaces.derivedAdjunction_counit_fac
      g.toLRSHom.toShHom ((HomotopyCategory.quotient _ (.up ℤ)).obj K)
  have h1 := (derivedAdjunction g).counit.naturality ((quotientCompQhIso X.Modules).hom.app K)
  have h2 := (DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        g.toLRSHom.toShHom).naturality
          (((Scheme.Modules.pushforward g).mapHomotopyCategoryFactors (.up ℤ)).inv.app K)
  have h3 := (quotientCompQhIso X.Modules).hom.naturality ((NatTrans.mapHomologicalComplex
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit (.up ℤ)).app K)
  have h4 : (DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy
        g.toLRSHom.toShHom).map
          (((Scheme.Modules.pushforward g).mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
      Qh.map ((DerivedAdjunctionOnRingedSpaces.homotopyPullbackPushforwardAdjunction
        g.toLRSHom.toShHom).counit.app ((HomotopyCategory.quotient _ (.up ℤ)).obj K)) =
      Qh.map (((Scheme.Modules.pullback g).mapHomotopyCategoryFactors (.up ℤ)).hom.app _) ≫
        Qh.map ((HomotopyCategory.quotient _ (.up ℤ)).map ((NatTrans.mapHomologicalComplex
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit (.up ℤ)).app K)) := by
    rw [← Functor.map_comp]
    refine (Qh.map_comp _ _).symm.trans (congrArg Qh.map ?_)
    refine (((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)).trans ?_).trans
      (Category.id_comp _).symm
    rfl
  rw [complexPushforwardUnit]
  simp only [Functor.map_comp, Category.assoc]
  exact pullback_unit_chase _ h1 h h2 h4 h3

/-- The map induced on $H^m$ by $g_*K \to \mathbf{R}g_*K$, composed with
$g^*H^m(\mathbf{R}g_*K) \to H^m(K)$, is the adjoint of $H^m(g_*K) \to g_*H^m(K)$. -/
theorem cohomologyPullbackMap_complexPushforwardUnit (K : CochainComplex X.Modules ℤ) (m : ℤ) :
    (cohomologyPullbackMap g m).app _ ≫ (homologyFunctor X.Modules m).map
      ((derivedPullback g).map (complexPushforwardUnit g K) ≫ (derivedAdjunction g).counit.app _) ≫
      (homologyFunctorFactors X.Modules m).hom.app K =
    (Scheme.Modules.pullback g).map ((homologyFunctorFactors Y.Modules m).hom.app _) ≫
      (Scheme.Modules.pullback g).map
        (HomologyComparison.homologyComparison (Scheme.Modules.pushforward g) K m) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app (K.homology m) := by
  rw [derivedPullback_map_complexPushforwardUnit]
  have h1 := cohomologyPullbackMap_app_Q g m
    (((Scheme.Modules.pushforward g).mapHomologicalComplex (.up ℤ)).obj K)
  have h2 := Adjunction.homologyComparison_comp_homologyMap_counit_adjunctionCounitHomology
    (Scheme.Modules.pullbackPushforwardAdjunction g) m ((NatTrans.mapHomologicalComplex
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit (.up ℤ)).app K) fun i ↦ rfl
  have h3 := (homologyFunctorFactors X.Modules m).hom.naturality ((NatTrans.mapHomologicalComplex
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit (.up ℤ)).app K)
  rw [Functor.map_comp, Category.assoc]
  exact homology_chase h1 h3 h2

/-- For a complex `K`, the map $H^m(g_*K) \to H^m(\mathbf{R}g_*K) \to g_*H^m(K)$ is the canonical
one. -/
theorem homologyFunctor_map_complexPushforwardUnit_comp (K : CochainComplex X.Modules ℤ) (m : ℤ) :
    (homologyFunctor Y.Modules m).map (complexPushforwardUnit g K) ≫
      (cohomologyPushforwardMap g m).app _ ≫
        (Scheme.Modules.pushforward g).map ((homologyFunctorFactors X.Modules m).hom.app K) =
    (homologyFunctorFactors Y.Modules m).hom.app _ ≫
      HomologyComparison.homologyComparison (Scheme.Modules.pushforward g) K m := by
  have h := cohomologyPullbackMap_complexPushforwardUnit g K m
  have h2 := (cohomologyPullbackMap g m).naturality (complexPushforwardUnit g K)
  dsimp only [Functor.comp_map] at h2
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% h2] at h
  exact comp_homEquiv_comp_map _ ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h)

/-- The canonical map $g_*K \to \mathbf{R}g_*K$ is an isomorphism for a K-injective complex `K`. -/
theorem isIso_complexPushforwardUnit (K : CochainComplex X.Modules ℤ) [K.IsKInjective] :
    IsIso (complexPushforwardUnit g K) := by
  have : IsIso ((derivedPushforwardUnit g).app ((HomotopyCategory.quotient _ (.up ℤ)).obj K)) :=
    DerivedAdjunctionOnRingedSpaces.isIso_derivedPushforwardUnit_app_of_isKInjective
      g.toLRSHom.toShHom K ‹_›
  rw [complexPushforwardUnit]
  infer_instance

/-- The map $H^m(\mathbf{R}g_*L) \to g_*H^m(L)$ is an isomorphism if $H^i(L) = 0$ for $i < m$. -/
theorem isIso_cohomologyPushforwardMap_app_of_isGE (L : DerivedCategory X.Modules) (m : ℤ)
    [L.IsGE m] : IsIso ((cohomologyPushforwardMap g m).app L) := by
  let K := Q.objPreimage L
  let e : Q.obj K ≅ L := Q.objObjPreimageIso L
  have : (Q.obj K).IsGE m := DerivedCategory.TStructure.t.isGE_of_iso e.symm m
  have : K.IsGE m := (isGE_Q_obj_iff _ _).1 this
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE m K
  have hK : R.cocomplex.IsKInjective := CochainComplex.isKInjective_of_injective _ m
  let e' : Q.obj R.cocomplex ≅ L := (asIso (Q.map R.ι)).symm ≪≫ e
  rw [← NatTrans.isIso_app_iff_of_iso _ e']
  have h1 := isIso_complexPushforwardUnit g R.cocomplex
  have h2 := HomologyComparison.isIso_homologyComparison_of_isStrictlyGE
    (Scheme.Modules.pushforward g) R.cocomplex m
  have h3 := homologyFunctor_map_complexPushforwardUnit_comp g R.cocomplex m
  have h4 : IsIso ((homologyFunctorFactors Y.Modules m).hom.app _ ≫
      HomologyComparison.homologyComparison (Scheme.Modules.pushforward g) R.cocomplex m) :=
    IsIso.comp_isIso' inferInstance h2
  rw [← h3] at h4
  have h5 := (isIso_comp_left_iff _ _).1 h4
  have h6 : IsIso ((Scheme.Modules.pushforward g).map
    ((homologyFunctorFactors X.Modules m).hom.app R.cocomplex)) := Functor.map_isIso _ _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h6 h5

/-- For `g` affine and `L` with quasi-coherent cohomology,
$H^m(\mathbf{R}g_*L) \to H^m(\mathbf{R}g_*\tau_{\geq m}L)$ is an isomorphism. -/
theorem isIso_homologyFunctor_map_derivedPushforward_map_truncGEπ [IsAffineHom g]
    (L : DerivedCategory X.Modules)
    (hL : ∀ i, ((homologyFunctor X.Modules i).obj L).IsQuasicoherent) (m : ℤ) :
    IsIso ((homologyFunctor Y.Modules m).map ((derivedPushforward g).map
      ((DerivedCategory.TStructure.t.truncGEπ m).app L))) := by
  let P : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have : P.ContainsZero := containsZero_isQuasicoherent X
  have : P.IsClosedUnderIsomorphisms := inferInstanceAs
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  exact DerivedCategory.isIso_homologyFunctor_map_map_truncGEπ_app P (derivedPushforward g)
    (fun E hE j ↦ (AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom g
      (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) hE j).2) L hL m

/-- The map $H^m(\mathbf{R}g_*L) \to g_*H^m(L)$ is an isomorphism for `g` affine and `L` with
quasi-coherent cohomology. -/
theorem isIso_cohomologyPushforwardMap_app_of_isAffineHom [IsAffineHom g]
    (L : DerivedCategory X.Modules)
    (hL : ∀ i, ((homologyFunctor X.Modules i).obj L).IsQuasicoherent) (m : ℤ) :
    IsIso ((cohomologyPushforwardMap g m).app L) := by
  let π := (DerivedCategory.TStructure.t.truncGEπ m).app L
  have h1 := isIso_homologyFunctor_map_derivedPushforward_map_truncGEπ g L hL m
  have h2 : IsIso ((homologyFunctor X.Modules m).map π) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ m m le_rfl L
  have h3 : ((DerivedCategory.TStructure.t.truncGE m).obj L).IsGE m := inferInstance
  have h4 := isIso_cohomologyPushforwardMap_app_of_isGE g
    ((DerivedCategory.TStructure.t.truncGE m).obj L) m
  have h5 := (cohomologyPushforwardMap g m).naturality π
  have h6 : IsIso ((derivedPushforward g ⋙ homologyFunctor Y.Modules m).map π ≫
    (cohomologyPushforwardMap g m).app _) := IsIso.comp_isIso' h1 h4
  rw [h5] at h6
  have h7 : IsIso ((homologyFunctor X.Modules m ⋙ Scheme.Modules.pushforward g).map π) :=
    Functor.map_isIso (Scheme.Modules.pushforward g) _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h7 h6

instance [IsAffineHom g] (L : quasiCoherentDerivedCategory X) (m : ℤ) :
    IsIso ((cohomologyPushforwardMap g m).app L.obj) :=
  isIso_cohomologyPushforwardMap_app_of_isAffineHom g L.obj L.property m

/-- The map $H^m(\mathbf{R}g_*L)_{g(x)} \to H^m(L)_x$ sends the germ of a section over `U` to the
germ of its image in $\Gamma(g^{-1}U, H^m(L))$. -/
theorem pushforwardStalkMap_germ [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace X]
    [QuasiSeparatedSpace X] (L : quasiCoherentDerivedCategory X) (x : X) (m : ℤ) {U : Y.Opens}
    (hU : g x ∈ U) (q : Γ(cohomologySheaf ((pushforwardQCoh g).obj L).obj m, U)) :
    pushforwardStalkMap g L x m ((cohomologySheaf ((pushforwardQCoh g).obj L).obj m).presheaf.germ
        U (g x) hU q) =
      (cohomologySheaf L.obj m).presheaf.germ (g ⁻¹ᵁ U) x hU
        (((cohomologyPushforwardMap g m).app L.obj).app U q) := by
  let H := cohomologySheaf ((pushforwardQCoh g).obj L).obj m
  let v : (Scheme.Modules.pullback g).obj H ⟶ cohomologySheaf L.obj m :=
    (cohomologyPullbackMap g m).app _ ≫
      (homologyFunctor X.Modules m).map ((derivedAdjunction g).counit.app L.obj)
  have h1 := Scheme.Modules.stalkPullbackMap_germ g H x hU q
  have h2 : (cohomologyPushforwardMap g m).app L.obj =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app H ≫
        (Scheme.Modules.pushforward g).map v :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _ _
  have h3 := quasiCoherentDerivedAdjunction_counit_app_hom g
    (isQuasicoherent_homology_derivedPullback' g)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g) L
  let q' : Γ((Scheme.Modules.pullback g).obj H, g ⁻¹ᵁ U) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app H).app U q
  have h4 : pushforwardStalkMap g L x m (H.presheaf.germ U (g x) hU q) =
      (modulesStalkFunctor X x).map v
        (((Scheme.Modules.pullback g).obj H).presheaf.germ (g ⁻¹ᵁ U) x hU q') := by
    rw [pushforwardStalkMap, pullbackStalkMap, h3]
    refine (congrArg (fun w ↦ (modulesStalkFunctor X x).map ((homologyFunctor X.Modules m).map _)
      ((modulesStalkFunctor X x).map ((cohomologyPullbackMap g m).app _) w)) h1).trans ?_
    exact (ConcreteCategory.congr_hom ((modulesStalkFunctor X x).map_comp _ _) _).symm
  refine h4.trans ((modulesStalkFunctor_map_germ _ _ _ _ _).trans ?_)
  rw [h2]
  rfl

end Stacks.Duality
