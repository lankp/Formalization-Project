/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NonvanishingLocusRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction

/-!
# The nonvanishing locus of a section over an open, and of its image on the open subscheme

Let `X` be a scheme, `N` an `𝒪_X`-module and `U` an open of `X`. A section `s` of `N` over `U` has a
nonvanishing locus, the points `y` of `U` at which the germ of `s` does not lie in `𝔪_y N_y`. It is
the nonvanishing locus, on the open subscheme `U`, of the global section of `N|_U` that corresponds
to `s`.

## Main definitions

* `DCAG.NonvanishingLocusRestrict.nonvanishingLocusOn`: the nonvanishing locus of a section `s` of
  `M` over the open `V`: the points `y` of `V` at which the germ of `s` does not lie in `𝔪_y M_y`
* `DCAG.NonvanishingLocusRestrict.restrictSection`: the global section of `U.ι^* N` given by a
  section of `N` over `U`

## Main results

* `DCAG.NonvanishingLocusRestrict.mem_maximalSmul_germ_pullbackUnit_iff`
* `DCAG.NonvanishingLocusRestrict.preimage_nonvanishingLocusOn`: the inverse image of the
  nonvanishing locus of `m` over `V` is the nonvanishing locus over `i^{-1} V` of the pullback of
  `m`
* `DCAG.NonvanishingLocusRestrict.mem_nonvanishingLocus_restrictSection_iff`: a point of
  `U.toScheme` lies in the nonvanishing locus of `restrictSection U N s` exactly when its image in
  `X` lies in the nonvanishing locus of `s` over `U`
* `nonvanishingLocus_restrictSection`: the nonvanishing locus of `restrictSection U N s` on
  `U.toScheme` is the preimage along `U.ι` of the nonvanishing locus of `s` over `U`
* `DCAG.NonvanishingLocusRestrict.pullbackUnit_eq_restrictIsoPullback_hom_app`: the unit of the
  pullback of modules along `U.ι` is, on sections over `U`, the isomorphism from restriction to
  pullback
* `DCAG.NonvanishingLocusRestrict.sectionOfRestrictGlobalSection_restrictSection`:
  `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection` undoes
  `DCAG.NonvanishingLocusRestrict.restrictSection`
* `restrictSection_sectionOfRestrictGlobalSection`: `DCAG.NonvanishingLocusRestrict.restrictSection`
  undoes `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`
* `DCAG.NonvanishingLocusRestrict.mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection`

## References

* [Stacks Project, Tag 0AYM](https://stacks.math.columbia.edu/tag/0AYM)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.AmplePullbackPart1 (restrictIsoPullback restrictGlobalSectionsIso
  sectionOfRestrictGlobalSection)
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingLocusRestrict

/-! ### The nonvanishing locus of a section over an open -/

section Locus

variable {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)

/-- The nonvanishing locus of a section `s` of `M` over the open `V`: the points `y` of `V` at which
the germ of `s` does not lie in `𝔪_y M_y` ([Stacks, Tag 01CY]). -/
def nonvanishingLocusOn (s : Γ(M, V)) : Set X :=
  {y | ∃ hy : y ∈ V, (M.presheaf.germ V y hy).hom s ∉ DCAG.ModuleStalk.maximalSmul M y}

/-- Membership in `V_s` at a point already known to lie in `V`. -/
theorem mem_nonvanishingLocusOn_iff {s : Γ(M, V)} {y : X} (hy : y ∈ V) :
    y ∈ nonvanishingLocusOn M V s ↔
      (M.presheaf.germ V y hy).hom s ∉ DCAG.ModuleStalk.maximalSmul M y :=
  ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- The nonvanishing locus of a section over `V` is contained in `V`. -/
theorem nonvanishingLocusOn_subset (s : Γ(M, V)) : nonvanishingLocusOn M V s ⊆ V :=
  fun _ h => h.1

/-- At `V = ⊤` this is the nonvanishing locus of a global section, the one ampleness is stated over.
-/
theorem nonvanishingLocusOn_top (s : Γ(M, ⊤)) :
    nonvanishingLocusOn M ⊤ s = DCAG.Ample.nonvanishingLocus M s :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

end Locus

/-! ### The nonvanishing locus of the pullback of a section over an open -/

section Pullback

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (M : X.Modules)

/-- For a morphism of schemes `i`, a section `m` of `M` over an open `V` of `X` and a point `x'` of
`X'` above `V`, the germ at `x'` of the pullback of `m` lies in `𝔪_{x'} (i^* M)_{x'}` exactly when
the germ of `m` at `i x'` lies in `𝔪_{i x'} M_{i x'}` ([Stacks, Tag 0H78]). -/
theorem mem_maximalSmul_germ_pullbackUnit_iff {V : X.Opens} (m : Γ(M, V)) (x' : X')
    (hx' : i.base x' ∈ V) :
    ((DCAG.AmpleLocallyClosed.pullbackModule i M).presheaf.germ (i ⁻¹ᵁ V) x' hx').hom
          (DCAG.RingedSpace.pullbackUnit i.toLRSHom.toShHom M (op V) m) ∈
        DCAG.ModuleStalk.maximalSmul (DCAG.AmpleLocallyClosed.pullbackModule i M) x' ↔
      (M.presheaf.germ V (i.base x') hx').hom m ∈
        DCAG.ModuleStalk.maximalSmul M (i.base x') := by
  refine Iff.symm ?_
  refine Iff.trans (DCAG.NonvanishingPullback.mem_maximalSmul_iff M (i.base x') _) ?_
  refine Iff.trans ?_
    (DCAG.NonvanishingPullback.mem_maximalSmul_iff
      (DCAG.AmpleLocallyClosed.pullbackModule i M) x' _).symm
  refine Iff.trans
    (DCAG.NonvanishingPullback.mem_maximalIdeal_smul_iff_one_tmul
      (instAlg := DCAG.PullbackTensorIso.commStalkAlgebra i.toLRSHom.toShHom x')
      (instLoc := DCAG.NonvanishingPullback.isLocalHom_commStalkRingMap i x')
      (instMod := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val
        (i.base x'))
      ((M.presheaf.germ V (i.base x') hx').hom m)) ?_
  refine Iff.trans
    (DCAG.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv _
      (DCAG.PullbackTensorIso.pullbackStalkEquiv i.toLRSHom.toShHom x' M) _) ?_
  exact Iff.of_eq (congrArg (fun z => z ∈
    IsLocalRing.maximalIdeal (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk
      X'.toRingedSpace x') • ⊤)
    (DCAG.PullbackTensorIso.pullbackStalkEquiv_one_tmul i.toLRSHom.toShHom x' M V hx' m))

/-- The inverse image of the nonvanishing locus of `m` over `V` is the nonvanishing locus over
`i^{-1} V` of the pullback of `m` ([Stacks, Tag 0H78]). -/
theorem preimage_nonvanishingLocusOn {V : X.Opens} (m : Γ(M, V)) :
    i.base ⁻¹' nonvanishingLocusOn M V m =
      nonvanishingLocusOn (DCAG.AmpleLocallyClosed.pullbackModule i M) (i ⁻¹ᵁ V)
        (DCAG.RingedSpace.pullbackUnit i.toLRSHom.toShHom M (op V) m) :=
  Set.ext fun x' =>
    ⟨fun h => ⟨h.1, fun hc =>
        h.2 ((mem_maximalSmul_germ_pullbackUnit_iff i M m x' h.1).mp hc)⟩,
      fun h => ⟨h.1, fun hc =>
        h.2 ((mem_maximalSmul_germ_pullbackUnit_iff i M m x' h.1).mpr hc)⟩⟩

end Pullback

/-! ### The bridge at an open subscheme -/

section Restrict

variable {X : Scheme.{u}} (U : X.Opens) (N : X.Modules)

/-- The inverse image of `U` along `U.ι` is everything. -/
theorem top_le_ι_preimage_self : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ => x.2

/-- The global section of `U.ι^* N` given by a section of `N` over `U`. -/
def restrictSection (s : Γ(N, U)) :
    Γ(DCAG.AmpleLocallyClosed.pullbackModule U.ι N, (⊤ : U.toScheme.Opens)) :=
  ((DCAG.AmpleLocallyClosed.pullbackModule U.ι N).presheaf.map
      (homOfLE (top_le_ι_preimage_self U)).op).hom
    (DCAG.RingedSpace.pullbackUnit U.ι.toLRSHom.toShHom N (op U) s)

/-- A point of `U.toScheme` lies in the nonvanishing locus of `restrictSection U N s` exactly when
its image in `X` lies in the nonvanishing locus of `s` over `U`. -/
theorem mem_nonvanishingLocus_restrictSection_iff (s : Γ(N, U)) (x : U.toScheme) :
    x ∈ DCAG.Ample.nonvanishingLocus (DCAG.AmpleLocallyClosed.pullbackModule U.ι N)
        (restrictSection U N s) ↔
      U.ι.base x ∈ nonvanishingLocusOn N U s := by
  refine Iff.trans (DCAG.Ample.mem_nonvanishingLocus_iff _ _ x) ?_
  refine Iff.trans ?_
    (mem_nonvanishingLocusOn_iff N U (show U.ι.base x ∈ U from x.2)).symm
  refine not_congr ?_
  refine Iff.trans ?_ (mem_maximalSmul_germ_pullbackUnit_iff U.ι N s x x.2)
  exact Iff.of_eq (congrArg
    (· ∈ DCAG.ModuleStalk.maximalSmul (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) x)
    (TopCat.Presheaf.germ_res_apply (C := Ab.{u})
      (DCAG.AmpleLocallyClosed.pullbackModule U.ι N).presheaf
      (homOfLE (top_le_ι_preimage_self U)) x trivial _))

/-- The nonvanishing locus of `restrictSection U N s` on `U.toScheme` is the preimage along `U.ι` of
the nonvanishing locus of `s` over `U`. -/
theorem nonvanishingLocus_restrictSection (s : Γ(N, U)) :
    DCAG.Ample.nonvanishingLocus (DCAG.AmpleLocallyClosed.pullbackModule U.ι N)
        (restrictSection U N s) =
      U.ι.base ⁻¹' nonvanishingLocusOn N U s :=
  Set.ext fun x => mem_nonvanishingLocus_restrictSection_iff U N s x

/-! ### The pullback unit at `U` is the restriction isomorphism -/

/-- The unit of the pullback of modules along `U.ι` is, on sections over `U`, the isomorphism from
restriction to pullback. -/
theorem pullbackUnit_eq_restrictIsoPullback_hom_app (s : Γ(N, U)) :
    DCAG.RingedSpace.pullbackUnit U.ι.toLRSHom.toShHom N (op U) s =
      Scheme.Modules.Hom.app (restrictIsoPullback U N).hom (U.ι ⁻¹ᵁ U)
        ((N.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op).hom s) := by
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U)
    (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
      (Scheme.Modules.pullbackPushforwardAdjunction U.ι) N)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app] at h
  exact (ConcreteCategory.congr_hom h s).symm

/-- Naturality of `DCAG.AmplePullbackPart1.restrictIsoPullback` on sections, for the inclusion
`⊤ ≤ U.ι ⁻¹ᵁ U`. -/
private theorem restrictIsoPullback_hom_app_res
    (z : Γ((Scheme.Modules.restrictFunctor U.ι).obj N, U.ι ⁻¹ᵁ U)) :
    ((DCAG.AmpleLocallyClosed.pullbackModule U.ι N).presheaf.map
          (homOfLE (top_le_ι_preimage_self U)).op).hom
        (Scheme.Modules.Hom.app (restrictIsoPullback U N).hom (U.ι ⁻¹ᵁ U) z) =
      Scheme.Modules.Hom.app (restrictIsoPullback U N).hom ⊤
        ((((Scheme.Modules.restrictFunctor U.ι).obj N).presheaf.map
          (homOfLE (top_le_ι_preimage_self U)).op).hom z) :=
  (ConcreteCategory.congr_hom
    ((restrictIsoPullback U N).hom.mapPresheaf.naturality
      (homOfLE (top_le_ι_preimage_self U)).op) z).symm

/-- An isomorphism of modules is undone by its inverse on sections over any open. -/
private theorem iso_inv_app_hom_app {Y : Scheme.{u}} {A B : Y.Modules} (e : A ≅ B) (W : Y.Opens)
    (z : Γ(A, W)) :
    Scheme.Modules.Hom.app e.inv W (Scheme.Modules.Hom.app e.hom W z) = z := by
  have h : Scheme.Modules.Hom.app e.hom W ≫ Scheme.Modules.Hom.app e.inv W = 𝟙 _ :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ W) e.hom_inv_id
  rw [← ConcreteCategory.comp_apply, h, CategoryTheory.id_apply]

/-- Two successive restriction maps of `N` between opens that are equal compose to the
identity. -/
private theorem map_map_self {A B : X.Opens} (f : op A ⟶ op B) (g : op B ⟶ op A)
    (x : Γ(N, A)) : (N.presheaf.map g).hom ((N.presheaf.map f).hom x) = x := by
  have h : N.presheaf.map f ≫ N.presheaf.map g = 𝟙 _ := by
    rw [← N.presheaf.map_comp, Subsingleton.elim (f ≫ g) (𝟙 (op A))]
    exact N.presheaf.map_id _
  simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
    ConcreteCategory.congr_hom h x

/-- Three successive restriction maps of `N` whose opens return to where they started compose to
the identity. -/
private theorem map_map_map_self {A B C : X.Opens} (f : op A ⟶ op B) (g : op B ⟶ op C)
    (k : op C ⟶ op A) (x : Γ(N, A)) :
    (N.presheaf.map k).hom ((N.presheaf.map g).hom ((N.presheaf.map f).hom x)) = x := by
  simpa only [N.presheaf.map_comp, CategoryTheory.comp_apply] using
    map_map_self N (f ≫ g) k x

/-- `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection` undoes
`DCAG.NonvanishingLocusRestrict.restrictSection`. -/
theorem sectionOfRestrictGlobalSection_restrictSection (s : Γ(N, U)) :
    sectionOfRestrictGlobalSection U N (restrictSection U N s) = s := by
  have h1 : restrictSection U N s = Scheme.Modules.Hom.app (restrictIsoPullback U N).hom ⊤
      ((((Scheme.Modules.restrictFunctor U.ι).obj N).presheaf.map
          (homOfLE (top_le_ι_preimage_self U)).op).hom
        ((N.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op).hom s)) :=
    Eq.trans (congrArg (fun w => ((DCAG.AmpleLocallyClosed.pullbackModule U.ι N).presheaf.map
        (homOfLE (top_le_ι_preimage_self U)).op).hom w)
      (pullbackUnit_eq_restrictIsoPullback_hom_app U N s))
      (restrictIsoPullback_hom_app_res U N _)
  change (N.presheaf.map (eqToHom U.ι_image_top.symm).op).hom
      (Scheme.Modules.Hom.app (restrictIsoPullback U N).inv ⊤ (restrictSection U N s)) = s
  rw [h1, iso_inv_app_hom_app (restrictIsoPullback U N)]
  exact map_map_map_self N (homOfLE (U.ι.image_preimage_le U)).op
    (U.ι.opensFunctor.map (homOfLE (top_le_ι_preimage_self U))).op
    (eqToHom U.ι_image_top.symm).op s

/-- `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection` is injective: it is a morphism of
modules that is part of an isomorphism, followed by a restriction map of `N` between two equal
opens. -/
theorem sectionOfRestrictGlobalSection_injective :
    Function.Injective (sectionOfRestrictGlobalSection U N) := by
  intro t t' h
  have h' : Scheme.Modules.Hom.app (restrictIsoPullback U N).inv ⊤ t =
      Scheme.Modules.Hom.app (restrictIsoPullback U N).inv ⊤ t' := by
    refine Eq.trans (map_map_self N (eqToHom U.ι_image_top.symm).op
      (eqToHom U.ι_image_top).op _).symm ?_
    exact Eq.trans (congrArg _ h)
      (map_map_self N (eqToHom U.ι_image_top.symm).op (eqToHom U.ι_image_top).op _)
  have hz : ∀ w : Γ(DCAG.AmpleLocallyClosed.pullbackModule U.ι N, (⊤ : U.toScheme.Opens)),
      Scheme.Modules.Hom.app (restrictIsoPullback U N).hom ⊤
        (Scheme.Modules.Hom.app (restrictIsoPullback U N).inv ⊤ w) = w :=
    iso_inv_app_hom_app (restrictIsoPullback U N).symm ⊤
  exact Eq.trans (hz t).symm (Eq.trans (congrArg _ h') (hz t'))

/-- `DCAG.NonvanishingLocusRestrict.restrictSection` undoes
`DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`. -/
theorem restrictSection_sectionOfRestrictGlobalSection
    (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule U.ι N, (⊤ : U.toScheme.Opens))) :
    restrictSection U N (sectionOfRestrictGlobalSection U N t) = t :=
  sectionOfRestrictGlobalSection_injective U N
    (sectionOfRestrictGlobalSection_restrictSection U N _)

/-- For an arbitrary global section `t` of `U.ι^* N`, a point of `U.toScheme` lies in the
nonvanishing locus of `t` exactly when its image in `X` lies in the nonvanishing locus over `U` of
the section `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection U N t` of `N`. -/
theorem mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection
    (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule U.ι N, (⊤ : U.toScheme.Opens)))
    (x : U.toScheme) :
    x ∈ DCAG.Ample.nonvanishingLocus (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) t ↔
      U.ι.base x ∈ nonvanishingLocusOn N U (sectionOfRestrictGlobalSection U N t) := by
  refine Iff.trans (Iff.of_eq (congrArg
    (fun w => x ∈ DCAG.Ample.nonvanishingLocus
      (DCAG.AmpleLocallyClosed.pullbackModule U.ι N) w)
    (restrictSection_sectionOfRestrictGlobalSection U N t).symm)) ?_
  exact mem_nonvanishingLocus_restrictSection_iff U N _ x

end Restrict

end DCAG.NonvanishingLocusRestrict

end
