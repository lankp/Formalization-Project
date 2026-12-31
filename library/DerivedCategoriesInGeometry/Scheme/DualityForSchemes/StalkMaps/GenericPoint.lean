/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPushforward.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import SchemeTheory.Divisors.Ramification.GenericStalks
import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The generic stalk of the direct image under a finite morphism

## Main definitions

* `AlgebraicGeometry.genericPushforwardStalkMap`: the map from the generic stalk of
  $H^m(\mathbf{R}g_*L)$ to a generic stalk of $H^m(L)$.

## Main results

* `AlgebraicGeometry.existsUnique_genericPushforwardStalkMap_eq`: these maps identify the generic
  stalk of $H^m(\mathbf{R}g_*L)$ with the product of the generic stalks of $H^m(L)$.
-/

public section

open CategoryTheory TopologicalSpace DCAG.ModuleSkyscraper DCAG.ModuleStalkSpecialization
open DCAG.Duality AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} (g : V ⟶ W) [IsFinite g] [IsIntegral W] [IsNormal W]
  [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V]
  (hg : IsMaximallyDominating g) {U : W.Opens}

variable [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V] [QuasiSeparatedSpace V]
  (L : quasiCoherentDerivedCategory V) (m : ℤ)

/-- The canonical map from the stalk of $H^m(\mathbf{R}g_*L)$ at the generic point of `W` to the
stalk of $H^m(L)$ at a generic point of `V`. -/
@[expose] noncomputable def genericPushforwardStalkMap (ζ : genericPoints V) :
    (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj L).obj m) →+
      (modulesStalkFunctor V ζ.1).obj (cohomologySheaf L.obj m) :=
  (pushforwardStalkMap g L ζ.1 m).hom.toAddMonoidHom.comp
    (specializationMap _ (apply_specializes_genericPoint g hg ζ))

omit [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] [IsFinite g] in
/-- The map is linear over the function field of `W`. -/
theorem genericPushforwardStalkMap_smul (ζ : genericPoints V) (k : W.functionField)
    (u : (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj L).obj m)) :
    genericPushforwardStalkMap g hg L m ζ (k • u) =
      (g.functionFieldPullback hg k : V.GenericFunctions) ζ •
        genericPushforwardStalkMap g hg L m ζ u :=
  (congrArg _ (specializationMap_smul (apply_specializes_genericPoint g hg ζ) k u)).trans
    ((pushforwardStalkMap g L ζ.1 m).hom.map_smul _ _)

omit [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] [IsFinite g] in
/-- The map sends the germ of a section over `U` to the germ of its image in
$\Gamma(g^{-1}U, H^m(L))$. -/
theorem genericPushforwardStalkMap_germ [Nonempty U] (ζ : genericPoints V)
    (hη : genericPoint W ∈ U)
    (q : Γ(cohomologySheaf ((pushforwardQCoh g).obj L).obj m, U)) :
    genericPushforwardStalkMap g hg L m ζ ((cohomologySheaf ((pushforwardQCoh g).obj L).obj
        m).presheaf.germ U _ hη q) =
      (cohomologySheaf L.obj m).presheaf.germ (g ⁻¹ᵁ U) ζ.1 (genericPoints_mem_preimage g hg ζ)
        (((cohomologyPushforwardMap g m).app L.obj).app U q) := by
  refine Eq.trans (congrArg (pushforwardStalkMap g L ζ.1 m) ?_)
    (pushforwardStalkMap_germ g L ζ.1 m (genericPoints_mem_preimage g hg ζ) q)
  exact germ_stalkSpecializes_apply _ hη (apply_specializes_genericPoint g hg ζ) q

/-- An element of the generic stalk of $H^m(Rg_*L)$ whose images in the generic stalks of $H^m(L)$
are zero is zero. -/
private theorem eq_zero_of_genericPushforwardStalkMap_eq_zero
    {u : (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj L).obj m)}
    (h : ∀ ζ, genericPushforwardStalkMap g hg L m ζ u = 0) : u = 0 := by
  obtain ⟨U, hU, hη, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := genericPoint W)
    (U := ⊤) trivial
  have : Nonempty U := ⟨_, hη⟩
  let : Field W.functionField := inferInstance
  have hF : (cohomologySheaf L.obj m).IsQuasicoherent := L.2 m
  let H := cohomologySheaf ((pushforwardQCoh g).obj L).obj m
  have hH : H.IsQuasicoherent := ((pushforwardQCoh g).obj L).2 m
  have hbij : Function.Bijective (((cohomologyPushforwardMap g m).app L.obj).app U) :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨q, c, hc, hq⟩ := exists_germ_smul_eq_germ H hU hη u
  have h1 (ζ : genericPoints V) : (cohomologySheaf L.obj m).presheaf.germ (g ⁻¹ᵁ U) ζ.1
      (genericPoints_mem_preimage g hg ζ)
        (((cohomologyPushforwardMap g m).app L.obj).app U q) = 0 := by
    refine (genericPushforwardStalkMap_germ g hg L m ζ hη q).symm.trans ?_
    refine (congrArg _ hq.symm).trans ((genericPushforwardStalkMap_smul g hg L m ζ _ _).trans ?_)
    rw [h ζ]
    exact smul_zero _
  obtain ⟨b, hb, hb'⟩ := exists_app_smul_eq_zero g hg hU (cohomologySheaf L.obj m) h1
  have h2 : b • q = 0 := hbij.1 ((Scheme.Modules.Hom.app_smul _ b q).trans
    (hb'.trans (map_zero _).symm))
  have h3 := (germ_smul H hη b q).symm.trans ((congrArg _ h2).trans (map_zero _))
  rw [← hq] at h3
  exact ((isUnit_germ hU hη hc).smul_eq_zero).1
    (((germ_genericPoint_ne_zero hη hb).isUnit.smul_eq_zero).1 h3)

/-- The stalk of $H^m(\mathbf{R}g_*L)$ at the generic point of `W` is the product of the stalks of
$H^m(L)$ at the generic points of `V`. -/
theorem existsUnique_genericPushforwardStalkMap_eq
    (t : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj (cohomologySheaf L.obj m)) :
    ∃! u, ∀ ζ, genericPushforwardStalkMap g hg L m ζ u = t ζ := by
  obtain ⟨U, hU, hη, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := genericPoint W)
    (U := ⊤) trivial
  have : Nonempty U := ⟨_, hη⟩
  let : Field W.functionField := inferInstance
  have hF : (cohomologySheaf L.obj m).IsQuasicoherent := L.2 m
  let H := cohomologySheaf ((pushforwardQCoh g).obj L).obj m
  have hH : H.IsQuasicoherent := ((pushforwardQCoh g).obj L).2 m
  have hbij : Function.Bijective (((cohomologyPushforwardMap g m).app L.obj).app U) :=
    ConcreteCategory.bijective_of_isIso _
  refine existsUnique_of_exists_of_unique ?_ fun u u' hu hu' ↦ sub_eq_zero.1 ?_
  · obtain ⟨b, hb, n, hn⟩ := exists_app_smul_eq_germ g hg hU (cohomologySheaf L.obj m) t
    obtain ⟨q, hq⟩ := hbij.2 n
    let b' : W.functionField := W.presheaf.germ U _ hη b
    have hb' : b' ≠ 0 := germ_genericPoint_ne_zero hη hb
    let v : (modulesStalkFunctor W (genericPoint W)).obj H := H.presheaf.germ U _ hη q
    refine ⟨b'⁻¹ • v, fun ζ ↦ ?_⟩
    have h1 : genericPushforwardStalkMap g hg L m ζ v = _ • t ζ :=
      (genericPushforwardStalkMap_germ g hg L m ζ hη q).trans
        ((congrArg _ hq).trans (hn ζ).symm)
    have h2 := functionFieldPullback_germ g hg hη b ζ
    refine (genericPushforwardStalkMap_smul g hg L m ζ _ v).trans ?_
    rw [h1, ← h2, smul_smul, ← Pi.mul_apply, ← map_mul, inv_mul_cancel₀ hb', map_one]
    exact one_smul _ _
  · exact eq_zero_of_genericPushforwardStalkMap_eq_zero g hg L m fun ζ ↦ by
      rw [map_sub, hu, hu', sub_self]

end AlgebraicGeometry
