/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AssociatedPointsMono/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Monomorphisms detected at associated points

Let `φ : F ⟶ G` be a map of quasi-coherent modules on a locally Noetherian scheme such that at each
point either the map on stalks is injective or the point is not associated to `F`.

## Main results

* `mono_of_stalk_injective_on_associatedPoints`: `φ` is a monomorphism.
* `injective_app_of_isAffineOpen`: `φ` is injective on the sections over an affine open.

## References

* [Stacks Project, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.AssociatedPointsMono

variable {X : Scheme.{u}}

export DCAG.ModuleStalkSpecialization (stalkModule)

export DCAG.Divisors (IsAssociatedPoint associatedPoints)

/-- On an affine open, the germ at a point of a section of a quasi-coherent module vanishes
only if some function not vanishing at that point kills the section. -/
theorem exists_smul_eq_zero_of_germ_eq_zero (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) (s : Γ(F, U))
    (hs : F.presheaf.germ U y hy s = 0) :
    ∃ a ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl, a • s = 0 := by
  obtain ⟨c, hc, hcs⟩ := DCAG.ModuleStalkSpecialization.exists_smul_eq_of_germ_eq
    F hU hy s 0 (hs.trans (map_zero _).symm)
  exact ⟨c, hc, hcs.trans (smul_zero c)⟩

/-- The point of an affine open attached to a prime of its ring of functions has that prime
as its prime ideal. -/
theorem primeIdealOf_isoSpec_inv {U : X.Opens} (hU : IsAffineOpen U) (z : Spec Γ(X, U)) :
    hU.primeIdealOf (hU.isoSpec.inv z) = z :=
  Scheme.inv_hom_apply hU.isoSpec z

variable {F G : X.Modules}

/-- A nonzero submodule of the sections of a quasi-coherent module over an affine open contains a
section whose germ at some associated point of the module is not zero. -/
private theorem exists_associatedPoint_germ_ne_zero [IsLocallyNoetherian X] [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {K : Submodule Γ(X, U) Γ(F, U)} (hK : K ≠ ⊥) :
    ∃ (u : X) (hu : u ∈ U), ∃ k ∈ K, u ∈ associatedPoints F ∧ F.presheaf.germ U u hu k ≠ 0 := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty Γ(X, U) K
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hq
  obtain ⟨hqp, k, hkq⟩ := hq
  have hann (r : Γ(X, U)) : r • (k : Γ(F, U)) = 0 ↔ r ∈ q := by
    rw [hkq, Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let u : U := hU.isoSpec.inv ⟨q, hqp⟩
  have hpq : (hU.primeIdealOf ⟨u.1, u.2⟩).asIdeal = q :=
    congrArg PrimeSpectrum.asIdeal (primeIdealOf_isoSpec_inv hU ⟨q, hqp⟩)
  refine ⟨u, u.2, k, k.2, isAssociatedPoint_of_isAssociatedPrime_sections F U hU u.2
    ⟨(hU.primeIdealOf ⟨u.1, u.2⟩).isPrime, k, ?_⟩, fun h ↦ ?_⟩
  · ext r
    rw [hpq, Submodule.mem_colon_span_singleton, Submodule.mem_bot, hann]
  · obtain ⟨a, ha, hak⟩ := exists_smul_eq_zero_of_germ_eq_zero F hU u u.2 _ h
    exact ha (hpq ▸ (hann a).1 hak)

/-- If at every point the map on stalks is injective or the point is not associated to the source,
then the map on sections over an affine open is injective ([Stacks, Tag 0AVL]). -/
theorem injective_app_of_isAffineOpen [IsLocallyNoetherian X]
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G)
    (hf : ∀ y : X, Function.Injective (ConcreteCategory.hom
        ((TopCat.Presheaf.stalkFunctor Ab.{u} y).map f.mapPresheaf)) ∨
      y ∉ associatedPoints F)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (f.app U) := by
  let φ : Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U) :=
    { toFun := f.app U
      map_add' := map_add _
      map_smul' := fun r x ↦ f.app_smul r x }
  suffices h : LinearMap.ker φ = ⊥ by
    have hφ := LinearMap.ker_eq_bot.mp h
    exact hφ
  by_contra hne
  obtain ⟨u, hu, k, hk, hass, hgerm⟩ := exists_associatedPoint_germ_ne_zero hU hne
  refine hgerm (((hf u).resolve_right fun h ↦ h hass) ?_)
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply U u hu f.mapPresheaf k,
    show (f.mapPresheaf.app (Opposite.op U)) k = 0 from hk, map_zero]
  exact (map_zero _).symm

/-- If at every point the map on stalks is injective or the point is not associated to the source,
then the map on stalks is injective at every point ([Stacks, Tag 0AVL]). -/
theorem injective_stalkFunctor_map [IsLocallyNoetherian X]
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G)
    (hf : ∀ y : X, Function.Injective (ConcreteCategory.hom
        ((TopCat.Presheaf.stalkFunctor Ab.{u} y).map f.mapPresheaf)) ∨
      y ∉ associatedPoints F)
    (x : X) :
    Function.Injective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq z
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf s,
    Scheme.Modules.mapPresheaf_app] at hz
  have hz' : G.presheaf.germ V x hxV (f.app V s) = G.presheaf.germ V x hxV (0 : Γ(G, V)) :=
    hz.trans (map_zero _).symm
  obtain ⟨W, hxW, iV, iV', hres⟩ :=
    TopCat.Presheaf.germ_eq G.presheaf x hxV hxV (f.app V s) (0 : Γ(G, V)) hz'
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, hUW'⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  have hUW : (U : X.Opens) ≤ W := hUW'
  have hUV : (U : X.Opens) ≤ V := hUW.trans iV.le
  have hres0 : G.presheaf.map (homOfLE hUV).op (f.app V s) = 0 := by
    have hfac : (homOfLE hUV : (U : X.Opens) ⟶ V) = homOfLE hUW ≫ iV :=
      Subsingleton.elim _ _
    rw [hfac, show ((homOfLE hUW ≫ iV : (U : X.Opens) ⟶ V)).op
        = iV.op ≫ (homOfLE hUW).op from rfl,
      Functor.map_comp_apply, hres, map_zero, map_zero]
  have hnat : f.app (U : X.Opens) (F.presheaf.map (homOfLE hUV).op s)
      = G.presheaf.map (homOfLE hUV).op (f.app V s) := by
    simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using
      congr($(f.mapPresheaf.naturality (homOfLE hUV).op) s)
  have hs0 : F.presheaf.map (homOfLE hUV).op s = 0 := by
    refine injective_app_of_isAffineOpen f hf hU ?_
    rw [hnat, hres0, map_zero]
  rw [← F.presheaf.germ_res_apply (homOfLE hUV) x hxU s, hs0]
  exact map_zero _

/-- A morphism of quasi-coherent modules on a locally Noetherian scheme is a monomorphism if it is
injective on the stalk at every associated point of its source. -/
@[stacks 0AVL]
theorem mono_of_stalk_injective_on_associatedPoints
    {X : Scheme.{u}} [IsLocallyNoetherian X] {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G)
    (hf : ∀ x : X,
      Function.Injective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)).hom ∨
        x ∉ associatedPoints F) :
    Mono f :=
  (Scheme.Modules.toPresheafOfModules X).mono_of_mono_map <|
    PresheafOfModules.mono_of_injective (f := f.val) fun U ↦
      TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
        (F := ⟨F.presheaf, F.isSheaf⟩) f.mapPresheaf U.unop
        fun y _ ↦ injective_stalkFunctor_map f hf y

end DCAG.AlgebraicGeometry.AssociatedPointsMono
