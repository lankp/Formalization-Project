/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohomologyTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteTwistedTrace
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow
import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# Duality for a finite morphism in the lowest degree

Let `g : V ⟶ W` be a finite morphism of Noetherian schemes and `E` a bounded below object of
$D_{qc}(W)$ with $H^i(E) = 0$ for $i < m$ over an affine open subset `U`.  The pairing
$(c, n) \mapsto \mathrm{tr}(cn)$ identifies the sections of $H^m(g^!E)$ over $g^{-1}U$ with the
linear maps $\Gamma(g^{-1}U, \mathcal{O}_V) \to \Gamma(U, H^m(E))$.  This is AxiomMath's duality for
$E = \mathcal{O}_W$ (`DCAG.Duality.FiniteTrace.exists_trace_smul_eq`), for general `E`.

## Main results

* `DCAG.Duality.bijective_pushforward_map_comp_cohomologyTrace`: duality for morphisms.
* `DCAG.Duality.eq_zero_of_forall_cohomologyTrace_smul_eq_zero`,
  `DCAG.Duality.exists_cohomologyTrace_smul_eq`: duality for sections over `U`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DerivedCategory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory

universe u

namespace DCAG.Duality

/-- The diagram chase of `cohomologyTrace_naturality`. -/
private theorem inv_naturality_chase {D : Type*} [Category D] {a b c d e f : D} {p : a ⟶ b}
    {q' : b ⟶ c} {q : a ⟶ d} {r : d ⟶ c} {s' : b ⟶ e} {s : a ⟶ f} {t : f ⟶ e} [IsIso q] [IsIso q']
    (h1 : p ≫ q' = q ≫ r) (h3 : p ≫ s' = s ≫ t) : r ≫ inv q' ≫ s' = (inv q ≫ s) ≫ t := by
  rw [← cancel_epi q, ← reassoc_of% h1, IsIso.hom_inv_id_assoc, Category.assoc,
    IsIso.hom_inv_id_assoc, h3]

/-- The diagram chase of `bijective_pushforward_map_comp_cohomologyTrace`. -/
private theorem pushforward_iso_chase {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {a b n : C} {o c : D} (q : o ⟶ P.obj a) (i : a ≅ b) (h : a ⟶ n) (t : P.obj n ⟶ c) :
    q ≫ P.map h ≫ t = (q ≫ P.map i.hom) ≫ P.map (i.inv ≫ h) ≫ t := by
  simp

/-- Composition with an isomorphism is bijective. -/
private theorem bijective_iso_comp {D : Type*} [Category D] {a b c : D} (e : a ≅ b) :
    Function.Bijective (fun φ : b ⟶ c ↦ e.hom ≫ φ) :=
  ⟨fun _ _ h ↦ (cancel_epi e.hom).1 h, fun φ ↦ ⟨e.inv ≫ φ, by simp⟩⟩

variable {V W : Scheme.{u}} (g : V ⟶ W) [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V]
  [QuasiSeparatedSpace V] [IsAffineHom g]

/-- The trace is natural in the coefficients. -/
theorem cohomologyTrace_naturality {E E' : quasiCoherentDerivedCategory W} (φ : E ⟶ E') (m : ℤ) :
    (Scheme.Modules.pushforward g).map ((homologyFunctor V.Modules m).map
      ((properShriek g).map φ).hom) ≫ cohomologyTrace g E' m =
      cohomologyTrace g E m ≫ (homologyFunctor W.Modules m).map φ.hom := by
  have h1 := (cohomologyPushforwardMap g m).naturality ((properShriek g).map φ).hom
  have h2 := congrArg (fun ψ ↦ (homologyFunctor W.Modules m).map ψ.hom)
    ((qcqsTrace g).naturality φ)
  dsimp only [Functor.comp_map] at h1
  have h3 : (homologyFunctor W.Modules m).map ((derivedPushforward g).map
      ((properShriek g).map φ).hom) ≫ (homologyFunctor W.Modules m).map
        ((qcqsTrace g).app E').hom = (homologyFunctor W.Modules m).map
        ((qcqsTrace g).app E).hom ≫ (homologyFunctor W.Modules m).map φ.hom :=
    ((homologyFunctor W.Modules m).map_comp _ _).symm.trans (h2.trans
      ((homologyFunctor W.Modules m).map_comp _ _))
  exact inv_naturality_chase h1 h3

omit [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V] [QuasiSeparatedSpace V] in
/-- The derived direct image along an affine morphism preserves $D_{qc}^{\leq b}$. -/
theorem isLE_derivedPushforward_of_isAffineHom (L : quasiCoherentDerivedCategory V) (b : ℤ)
    [L.obj.IsLE b] : ((derivedPushforward g).obj L.obj).IsLE b := by
  rw [isLE_iff]
  intro i hi
  exact ((Scheme.Modules.pushforward g).map_isZero (isZero_of_isLE L.obj b i hi)).of_iso
    (asIso ((cohomologyPushforwardMap g i).app L.obj))

/-- For an affine morphism `g`, the functor $g^!$ preserves $D_{qc}^{\geq m}$. -/
theorem isGE_properShriek_of_isAffineHom (E : quasiCoherentDerivedCategory W) (m : ℤ)
    [hE : E.obj.IsGE m] : ((properShriek g).obj E).obj.IsGE m := by
  have h := isGE_rightAdjoint_obj g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
    (twistedInverseImageAdjunction g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)) 0
    (fun L hL b hb ↦ (add_zero b).symm ▸ isLE_derivedPushforward_of_isAffineHom g ⟨L, hL⟩ b)
    E m hE
  exact sub_zero m ▸ h

/-- Duality for an affine morphism `g` in the lowest degree: if $H^i(E) = 0$ for $i < m$ and `M` is
quasi-coherent, then $\varphi \mapsto \mathrm{tr} \circ g_*\varphi$ is a bijection from
$\mathrm{Hom}(M, H^m(g^!E))$ to $\mathrm{Hom}(g_*M, H^m(E))$. -/
theorem bijective_pushforward_map_comp_cohomologyTrace (E : quasiCoherentDerivedCategory W)
    (m : ℤ) [E.obj.IsGE m] (M : V.Modules) [M.IsQuasicoherent] :
    Function.Bijective fun φ : M ⟶ cohomologySheaf ((properShriek g).obj E).obj m ↦
      (Scheme.Modules.pushforward g).map φ ≫ cohomologyTrace g E m := by
  let S : quasiCoherentDerivedCategory V := ⟨(singleFunctor V.Modules m).obj M,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre V) m ‹_›⟩
  have hS : S.obj.IsLE m := inferInstanceAs (((singleFunctor V.Modules m).obj M).IsLE m)
  let a : cohomologySheaf S.obj m ≅ M := (singleFunctorCompHomologyFunctorIso V.Modules m).app M
  have h1 := isGE_properShriek_of_isAffineHom g E m
  have h2 : ((pushforwardQCoh g).obj S).obj.IsLE m := isLE_derivedPushforward_of_isAffineHom g S m
  let adj := twistedInverseImageAdjunction g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
  have hb1 := bijective_homologyFunctor_map_of_isLE_of_isGE S.obj ((properShriek g).obj E).obj m
  have hb2 := bijective_homologyFunctor_map_of_isLE_of_isGE ((pushforwardQCoh g).obj S).obj E.obj m
  have key (ψ : S ⟶ (properShriek g).obj E) :
      (homologyFunctor W.Modules m).map ((adj.homEquiv _ _).symm ψ).hom =
      (cohomologyPushforwardMap g m).app S.obj ≫ (Scheme.Modules.pushforward g).map
        ((homologyFunctor V.Modules m).map ψ.hom) ≫ cohomologyTrace g E m := by
    have h3 := (cohomologyPushforwardMap g m).naturality ψ.hom
    dsimp only [Functor.comp_map] at h3
    rw [cohomologyTrace, ← reassoc_of% h3, IsIso.hom_inv_id_assoc, adj.homEquiv_counit]
    exact (homologyFunctor W.Modules m).map_comp _ _
  have hA : Function.Bijective fun ψ : S ⟶ (properShriek g).obj E ↦
      a.inv ≫ (homologyFunctor V.Modules m).map ψ.hom :=
    (bijective_iso_comp a.symm).comp (hb1.comp (InducedCategory.homEquiv.bijective))
  have hB : Function.Bijective fun ψ : S ⟶ (properShriek g).obj E ↦
      (homologyFunctor W.Modules m).map ((adj.homEquiv _ _).symm ψ).hom :=
    hb2.comp ((InducedCategory.homEquiv.bijective).comp (adj.homEquiv _ _).symm.bijective)
  have hS' : IsIso ((cohomologyPushforwardMap g m).app S.obj) :=
    isIso_cohomologyPushforwardMap_app_of_isAffineHom g S.obj S.property m
  let e := asIso ((cohomologyPushforwardMap g m).app S.obj) ≪≫
    (Scheme.Modules.pushforward g).mapIso a
  refine ((bijective_iso_comp e).of_comp_iff' _).1 ((hA.of_comp_iff _).1 ?_)
  refine (congrArg Function.Bijective (funext fun ψ ↦ (key ψ).trans ?_)).mp hB
  exact pushforward_iso_chase (Scheme.Modules.pushforward g) _ a _ _

section Sections

open FiniteTrace OpenImmersion

variable {V W : Scheme.{u}} (g : V ⟶ W) [IsProper g] [IsNoetherian W] [IsNoetherian V]
  (U : W.Opens) (E : quasiCoherentDerivedCategory W) (m : ℤ)

/-- The unit $E \to \mathbf{R}j_*j^*E$ of the inclusion `j` of `U`. -/
abbrev restrictUnit : E ⟶ (pushU U).obj ((restrictU U).obj E) := (adjU U).unit.app E

/-- The map $g^!E \to g^!\mathbf{R}j_*j^*E$ is an isomorphism over $g^{-1}U$. -/
theorem isIso_restrictV_map_properShriek_map_restrictUnit
    (hE : DerivedCategoryB.IsBoundedBelow E.obj) :
    IsIso ((restrictV g U).map ((properShriek g).map (restrictUnit U E))) := by
  have sq := (isPullback_morphismRestrict g U).flip
  exact (isIso_twistedInverseImageRestrictionMap_app_iff (g ⁻¹ᵁ U).ι (g ∣_ U) g U.ι
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _) sq _).1
    (isIso_twistedInverseImageRestrictionMap_app_of_isProper (g ⁻¹ᵁ U).ι (g ∣_ U) g U.ι sq _ hE)

/-- A morphism of the derived category which is an isomorphism over `T` induces isomorphisms on the
restrictions of the cohomology sheaves to `T`. -/
theorem isIso_restrictFunctor_map_homologyFunctor_map {Z : Scheme.{u}}
    (T : Z.Opens) {A B : DerivedCategory Z.Modules} (φ : A ⟶ B)
    (h : IsIso ((derivedRestrict T.ι).map φ)) :
    IsIso ((Scheme.Modules.restrictFunctor T.ι).map ((homologyFunctor Z.Modules m).map φ)) := by
  have h₂ : IsIso ((homologyFunctor _ m).map ((derivedRestrict T.ι).map φ)) := inferInstance
  exact (NatIso.isIso_map_iff
    ((Scheme.Modules.restrictFunctor T.ι).mapDerivedCategoryHomologyIso m) _).1 h₂

/-- The map $H^m(g^!E) \to H^m(g^!\mathbf{R}j_*j^*E)$ is bijective on sections over $g^{-1}U$. -/
theorem bijective_app_homologyFunctor_map_properShriek_map_restrictUnit
    (hE : DerivedCategoryB.IsBoundedBelow E.obj) :
    Function.Bijective (((homologyFunctor V.Modules m).map
      ((properShriek g).map (restrictUnit U E)).hom).app (g ⁻¹ᵁ U)) := by
  have h := isIso_restrictV_map_properShriek_map_restrictUnit g U E hE
  have := isIso_restrictFunctor_map_homologyFunctor_map m (g ⁻¹ᵁ U)
    ((properShriek g).map (restrictUnit U E)).hom (inferInstanceAs (IsIso ((ObjectProperty.ι _).map
      ((restrictV g U).map ((properShriek g).map (restrictUnit U E))))))
  exact bijective_app_of_isIso_restrict _ _

/-- The map $H^m(E) \to H^m(\mathbf{R}j_*j^*E)$ is bijective on sections over `U`. -/
theorem bijective_app_homologyFunctor_map_restrictUnit :
    Function.Bijective (((homologyFunctor W.Modules m).map (restrictUnit U E).hom).app U) := by
  have h₁ : (restrictUnit U E).hom =
      (derivedRestrictPushforwardAdjunction U.ι).unit.app E.obj :=
    map_liftDerivedRestrictPushforwardAdjunction_unit_app U.ι _ _ _ _ _
  have := isIso_restrictFunctor_map_homologyFunctor_map m U (restrictUnit U E).hom
    (h₁ ▸ isIso_derivedRestrict_map_unit_app U.ι E.obj)
  exact bijective_app_of_isIso_restrict _ _

/-- The lowest cohomology sheaf of $\mathbf{R}j_*L$ is the direct image of its restriction. -/
theorem isIso_unit_cohomologySheaf_pushforward {Z : Scheme.{u}} (T : Z.Opens)
    (L : DerivedCategory T.toScheme.Modules) [L.IsGE m] :
    IsIso ((Scheme.Modules.restrictAdjunction T.ι).unit.app
      ((homologyFunctor Z.Modules m).obj ((derivedPushforward T.ι).obj L))) :=
  have := isIso_cohomologyPushforwardMap_app_of_isGE T.ι L m
  isIso_restrictAdjunction_unit_of_iso T (asIso ((cohomologyPushforwardMap T.ι m).app L))

variable [IsAffineHom g] [hm : ((restrictU U).obj E).obj.IsGE m]

instance : ((pushU U).obj ((restrictU U).obj E)).obj.IsGE m :=
  @isGE_derivedPushforward_obj_of_isGE _ _ _ _ m hm

/-- The lowest cohomology sheaf of $g^!\mathbf{R}j_*j^*E$ is the direct image of its restriction to
$g^{-1}U$. -/
theorem isIso_unit_cohomologySheaf_properShriek :
    IsIso ((Scheme.Modules.restrictAdjunction (g ⁻¹ᵁ U).ι).unit.app
      (cohomologySheaf ((properShriek g).obj ((pushU U).obj ((restrictU U).obj E))).obj m)) := by
  have h1 := isGE_properShriek_of_isAffineHom (g ∣_ U) ((restrictU U).obj E) m
  have := isIso_cohomologyPushforwardMap_app_of_isGE (g ⁻¹ᵁ U).ι
    ((properShriek (g ∣_ U)).obj ((restrictU U).obj E)).obj m
  exact isIso_restrictAdjunction_unit_of_iso (g ⁻¹ᵁ U)
    ((homologyFunctor V.Modules m).mapIso ((ObjectProperty.ι _).mapIso (asIso
      ((baseChangeMap g U).app ((restrictU U).obj E)))).symm ≪≫
      asIso ((cohomologyPushforwardMap (g ⁻¹ᵁ U).ι m).app
        ((properShriek (g ∣_ U)).obj ((restrictU U).obj E)).obj))

omit [IsProper g] hm in
/-- The trace over `U` is compatible with $E \to \mathbf{R}j_*j^*E$. -/
theorem trace_app_restrictUnit (n : Γ(cohomologySheaf ((properShriek g).obj E).obj m, g ⁻¹ᵁ U)) :
    (cohomologyTrace g ((pushU U).obj ((restrictU U).obj E)) m).app U
      (((homologyFunctor V.Modules m).map ((properShriek g).map (restrictUnit U E)).hom).app
        (g ⁻¹ᵁ U) n) = ((homologyFunctor W.Modules m).map (restrictUnit U E).hom).app U
          ((cohomologyTrace g E m).app U n) :=
  ConcreteCategory.congr_hom (congrArg (fun χ ↦ Scheme.Modules.Hom.app χ U)
    (cohomologyTrace_naturality g (restrictUnit U E) m)) n

/-- Let `g` be finite and let `U` be affine with $H^i(E)|_U = 0$ for $i < m$.  A section `n` of
$H^m(g^!E)$ over $g^{-1}U$ with $\mathrm{tr}(cn) = 0$ for all functions `c` on $g^{-1}U$ is zero. -/
theorem eq_zero_of_forall_cohomologyTrace_smul_eq_zero (hE : DerivedCategoryB.IsBoundedBelow E.obj)
    (hU : IsAffineOpen U) (n : Γ(cohomologySheaf ((properShriek g).obj E).obj m, g ⁻¹ᵁ U))
    (h : ∀ c : Γ(V, g ⁻¹ᵁ U), (cohomologyTrace g E m).app U (c • n) = 0) : n = 0 := by
  let E' := (pushU U).obj ((restrictU U).obj E)
  have hu := isIso_unit_cohomologySheaf_pushforward m U ((restrictU U).obj E).obj
  have : ((homologyFunctor W.Modules m).obj ((derivedPushforward U.ι).obj
    ((restrictU U).obj E).obj)).IsQuasicoherent := E'.2 m
  have hq : (cohomologySheaf ((properShriek g).obj E').obj m).IsQuasicoherent :=
    ((properShriek g).obj E').2 m
  let O : V.Modules := SheafOfModules.unit V.ringCatSheaf
  let η := (homologyFunctor V.Modules m).map ((properShriek g).map (restrictUnit U E)).hom
  obtain ⟨φ, hφ⟩ := DCAG.AlgebraicGeometry.exists_hom_app_affineOpen_of_isIso_unit (g ⁻¹ᵁ U)
    (hU.preimage g) (isIso_unit_cohomologySheaf_properShriek g U E m)
    (N := O)
    (LinearMap.toSpanSingleton Γ(V, g ⁻¹ᵁ U) _ (η.app (g ⁻¹ᵁ U) n))
  have h1 : (Scheme.Modules.pushforward g).map φ ≫ cohomologyTrace g E' m = 0 := by
    refine DCAG.AlgebraicGeometry.hom_ext_of_app_affineOpen_of_isIso_unit U hU hu
      fun (c : Γ(V, g ⁻¹ᵁ U)) ↦ ?_
    refine (congrArg ((cohomologyTrace g E' m).app U) ((hφ c).trans
      (Scheme.Modules.Hom.app_smul η c n).symm)).trans ?_
    exact (trace_app_restrictUnit g U E m (c • n)).trans ((congrArg _ (h c)).trans (map_zero _))
  have h2 : (φ : O ⟶ _) = 0 := (bijective_pushforward_map_comp_cohomologyTrace g E' m O).1
    (h1.trans (((congrArg (· ≫ _) (Functor.map_zero _ _ _)).trans Limits.zero_comp).symm))
  refine (bijective_app_homologyFunctor_map_properShriek_map_restrictUnit g U E m hE).1 ?_
  refine (LinearMap.toSpanSingleton_apply_one Γ(V, g ⁻¹ᵁ U) _ (η.app (g ⁻¹ᵁ U) n)).symm.trans ?_
  exact (hφ (unitOne _)).symm.trans ((congrArg (fun χ ↦ χ.app (g ⁻¹ᵁ U) (unitOne _)) h2).trans
    (map_zero (η.app (g ⁻¹ᵁ U)).hom).symm)

/-- Let `g` be finite and let `U` be affine with $H^i(E)|_U = 0$ for $i < m$.  Every
$\Gamma(U, \mathcal{O}_W)$-linear map $\Gamma(g^{-1}U, \mathcal{O}_V) \to \Gamma(U, H^m(E))$ is
$c \mapsto \mathrm{tr}(cn)$ for a section `n` of $H^m(g^!E)$ over $g^{-1}U$. -/
theorem exists_cohomologyTrace_smul_eq (hE : DerivedCategoryB.IsBoundedBelow E.obj)
    (hU : IsAffineOpen U)
    (l : Γ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit V.ringCatSheaf), U)
      →ₗ[Γ(W, U)] Γ(cohomologySheaf E.obj m, U)) :
    ∃ n : Γ(cohomologySheaf ((properShriek g).obj E).obj m, g ⁻¹ᵁ U),
      ∀ c : Γ(V, g ⁻¹ᵁ U), (cohomologyTrace g E m).app U (c • n) = l c := by
  let E' := (pushU U).obj ((restrictU U).obj E)
  have hu := isIso_unit_cohomologySheaf_pushforward m U ((restrictU U).obj E).obj
  have : ((homologyFunctor W.Modules m).obj ((derivedPushforward U.ι).obj
    ((restrictU U).obj E).obj)).IsQuasicoherent := E'.2 m
  let κ := (homologyFunctor W.Modules m).map (restrictUnit U E).hom
  obtain ⟨φ, hφ⟩ := DCAG.AlgebraicGeometry.exists_hom_app_affineOpen_of_isIso_unit U hU hu
    ((appLinear κ U).comp l)
  obtain ⟨ψ, hψ⟩ := (bijective_pushforward_map_comp_cohomologyTrace g E' m
    (SheafOfModules.unit V.ringCatSheaf)).2 φ
  obtain ⟨n, hn⟩ := (bijective_app_homologyFunctor_map_properShriek_map_restrictUnit g U E m hE).2
    (ψ.app (g ⁻¹ᵁ U) (unitOne _))
  refine ⟨n, fun c ↦ (bijective_app_homologyFunctor_map_restrictUnit U E m).1 ?_⟩
  refine (trace_app_restrictUnit g U E m (c • n)).symm.trans (Eq.trans ?_ (hφ c))
  rw [← hψ]
  refine congrArg ((cohomologyTrace g E' m).app U) ?_
  exact ((Scheme.Modules.Hom.app_smul _ c n).trans (congrArg (c • ·) hn)).trans
    (app_eq_smul_app_one ψ _ c).symm

end Sections

end DCAG.Duality
