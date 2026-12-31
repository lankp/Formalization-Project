/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StalkIsoSpreadout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.MoreOnFlatness.Flattening.MonoAfterBaseChange
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessShortExact
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
import SchemeTheory.PropertiesOfSchemes.StalkFreePullback

/-!
# Homomorphisms that are isomorphisms at a point

## Main results

* `AlgebraicGeometry.isIso_stalk_of_isIso_residuePullback`: a homomorphism between modules with
  finite free stalks at `x` that is an isomorphism over the residue field at `x` is an isomorphism
  on the stalks at `x`.
* `AlgebraicGeometry.exists_isIso_pullback_open_of_stalk_isIso_on_open`: a homomorphism from a
  module of finite type to a module of finite presentation that is an isomorphism on the stalks at
  `x` is an isomorphism on a neighbourhood of `x`.
* `AlgebraicGeometry.isIso_pullback_map_of_range_le`: a homomorphism that is an isomorphism on an
  open `W` is an isomorphism after pullback along every morphism with image in `W`.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 01Y3](https://stacks.math.columbia.edu/tag/01Y3)
* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A homomorphism of modules that is an isomorphism on an open `W` is an isomorphism after pullback
along every morphism with image in `W`. -/
theorem isIso_pullback_map_of_range_le {X T : Scheme.{u}} {G F : X.Modules}
    (α : G ⟶ F) (W : X.Opens) (hαW : IsIso ((Scheme.Modules.pullback W.ι).map α))
    (k : T ⟶ X) (hk : Set.range k.base ⊆ (W : Set X)) :
    IsIso ((Scheme.Modules.pullback k).map α) := by
  have hr : Set.range k.base ⊆ Set.range W.ι.base := by
    rwa [Scheme.Opens.range_ι]
  exact (DCAG.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff
      (IsOpenImmersion.lift W.ι k hr) W.ι k (IsOpenImmersion.lift_fac W.ι k hr) α).mp
    (Functor.map_isIso (Scheme.Modules.pullback (IsOpenImmersion.lift W.ι k hr)) _)

/-- A homomorphism to a module of finite type that is an isomorphism over the residue field at `x`
is surjective on the stalks at `x`. -/
private theorem surjective_stalkLinearMap_of_isIso_residuePullback
    {X : Scheme.{u}} {G F : X.Modules} (α : G ⟶ F) [F.IsFiniteType] (x : X)
    (hα : IsIso ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map α)) :
    Function.Surjective (stalkLinearMap G F α x) :=
  have : (cokernel α).IsFiniteType := Scheme.Modules.isFiniteType_cokernel α inferInstance
  (Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel α x).mpr
    (notMem_supp_cokernel_of_isIso α x hα)

/-- Modules with free stalks at `x` and a homomorphism that is an isomorphism over the residue field
at `x` have the same rank at `x`. -/
private theorem finrank_stalk_eq_of_isIso_residuePullback
    {X : Scheme.{u}} {G F : X.Modules} (α : G ⟶ F) (x : X)
    (hG : Module.Free (X.presheaf.stalk x) (G.presheaf.stalk x))
    (hF : Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hα : IsIso ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map α)) :
    Module.finrank (X.presheaf.stalk x) (G.presheaf.stalk x) =
      Module.finrank (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  let p := X.fromSpecResidueField x
  let c : (Spec (.of (X.residueField x)) : Scheme.{u}) :=
    IsLocalRing.closedPoint (X.residueField x)
  have hpc : p c = x := Scheme.fromSpecResidueField_apply x _
  have : IsIso ((Scheme.Modules.pullback p).map α) := hα
  rw [← DCAG.StalkFreeBridge.finrank_stalk_pullback p G c x hpc hG,
    ← DCAG.StalkFreeBridge.finrank_stalk_pullback p F c x hpc hF]
  exact LinearEquiv.finrank_eq
    (schemeStalkLinearEquiv (asIso ((Scheme.Modules.pullback p).map α)) c)

/-- A homomorphism between modules with finite free stalks at `x` that is an isomorphism over the
residue field at `x` is an isomorphism on the stalks at `x`. -/
theorem isIso_stalk_of_isIso_residuePullback
    {X : Scheme.{u}} {G F : X.Modules} (α : G ⟶ F) [F.IsFiniteType] (x : X)
    (hGfree : Module.Free (X.presheaf.stalk x) (G.presheaf.stalk x))
    (hGfin : Module.Finite (X.presheaf.stalk x) (G.presheaf.stalk x))
    (hFfree : Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hFfin : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hα : IsIso ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map α)) :
    IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map α) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact OrzechProperty.bijective_of_surjective_of_finrank_le (stalkLinearMap G F α x)
    (surjective_stalkLinearMap_of_isIso_residuePullback α x hα)
    (finrank_stalk_eq_of_isIso_residuePullback α x hGfree hFfree hα).le

/-- The restriction of a module of finite type to an open that is disjoint from its support is zero.
-/
private theorem pullback_isZero_of_disjoint_supp_open {X : Scheme.{u}}
    (F : X.Modules) [F.IsFiniteType] (V : X.Opens)
    (hV : Disjoint (V : Set X) (SheafOfModules.supp F)) :
    IsZero ((Scheme.Modules.pullback V.ι).obj F) := by
  apply DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty
  rw [DCAG.Modules.supp_pullback]
  exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => Set.disjoint_left.mp hV z.property hz

/-- A homomorphism whose cokernel is zero on an open `V` is an epimorphism on `V`. -/
private theorem epi_pullback_map_of_isZero_pullback_cokernel {X : Scheme.{u}} {G F : X.Modules}
    (α : G ⟶ F) (V : X.Opens) (h : IsZero ((Scheme.Modules.pullback V.ι).obj (cokernel α))) :
    Epi ((Scheme.Modules.pullback V.ι).map α) :=
  Abelian.epi_of_cokernel_π_eq_zero _
    ((h.of_iso (PreservesCokernel.iso (Scheme.Modules.pullback V.ι) α).symm).eq_of_tgt _ _)

/-- A homomorphism to a module of finite type that is surjective on the stalks at `x` is an
epimorphism on a neighbourhood of `x`. -/
private theorem exists_epi_pullback_open_of_stalk_surjective {X : Scheme.{u}}
    {G F : X.Modules} [F.IsFiniteType] (α : G ⟶ F) (x : X)
    (hx : Function.Surjective (stalkLinearMap G F α x)) :
    ∃ V : X.Opens, x ∈ V ∧ Epi ((Scheme.Modules.pullback V.ι).map α) := by
  have hck : (cokernel α).IsFiniteType := Scheme.Modules.isFiniteType_cokernel α inferInstance
  have hx' : x ∉ SheafOfModules.supp (cokernel α) :=
    (Scheme.Modules.surjective_stalkLinearMap_iff_notMem_supp_cokernel α x).mp hx
  let V : X.Opens := ⟨(SheafOfModules.supp (cokernel α))ᶜ,
    (Scheme.Modules.isClosed_supp_cokernel α inferInstance).isOpen_compl⟩
  have hV : IsZero ((Scheme.Modules.pullback V.ι).obj (cokernel α)) :=
    pullback_isZero_of_disjoint_supp_open _ V (Set.disjoint_left.mpr fun _ h hn => h hn)
  exact ⟨V, hx', epi_pullback_map_of_isZero_pullback_cokernel α V hV⟩

/-- A point at which a homomorphism is an isomorphism on the stalks is not in the support of its
kernel. -/
private theorem notMem_supp_kernel_of_stalk_isIso {Z : Scheme.{u}} {A B : Z.Modules}
    (E : A ⟶ B) (z : Z)
    (h : IsIso ((Scheme.Modules.toPresheaf Z ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} z).map E)) :
    z ∉ SheafOfModules.supp (kernel E) := by
  have : IsIso ((Scheme.Modules.stalkFunctor Z z).map E) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.toPresheaf Z ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} z).map E))
  exact (Scheme.Modules.notMem_supp_iff_isZero_stalk (kernel E) z).mpr
    ((isZero_kernel_of_mono ((Scheme.Modules.stalkFunctor Z z).map E)).of_iso
      (PreservesKernel.iso (Scheme.Modules.stalkFunctor Z z) E))

/-- If the pullback of a homomorphism along an open immersion is an isomorphism, then so is its
restriction to the image. -/
private theorem isIso_pullback_opensRange_ι {X U : Scheme.{u}} {G F : X.Modules} (α : G ⟶ F)
    (j : U ⟶ X) [IsOpenImmersion j] (hj : IsIso ((Scheme.Modules.pullback j).map α)) :
    IsIso ((Scheme.Modules.pullback j.opensRange.ι).map α) := by
  rw [← j.isoOpensRange_inv_comp]
  exact (DCAG.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff
      j.isoOpensRange.inv j (j.isoOpensRange.inv ≫ j) rfl α).mp
    (Functor.map_isIso (Scheme.Modules.pullback j.isoOpensRange.inv)
      ((Scheme.Modules.pullback j).map α))

/-- Let `W` be an open of an open `V` of `X`.  A homomorphism that is an isomorphism on `W` is an
isomorphism on an open of `X` that contains the points of `W`. -/
private theorem exists_isIso_pullback_open_of_isIso_pullback_pullback {X : Scheme.{u}}
    {G F : X.Modules} (α : G ⟶ F) (V : X.Opens) (W : V.toScheme.Opens) (y : V) (hyW : y ∈ W)
    (hW : IsIso ((Scheme.Modules.pullback W.ι).map ((Scheme.Modules.pullback V.ι).map α))) :
    ∃ W' : X.Opens, y.val ∈ W' ∧ IsIso ((Scheme.Modules.pullback W'.ι).map α) :=
  ⟨(W.ι ≫ V.ι).opensRange, ⟨⟨y, hyW⟩, rfl⟩, isIso_pullback_opensRange_ι α (W.ι ≫ V.ι)
    ((DCAG.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff W.ι V.ι _ rfl α).mp hW)⟩

/-- An epimorphism whose kernel is of finite type with support disjoint from an open `W` is an
isomorphism on `W`. -/
private theorem isIso_pullback_open_of_epi_of_disjoint_supp_kernel {X : Scheme.{u}}
    {A B : X.Modules} (E : A ⟶ B) [Epi E] [(kernel E).IsFiniteType] (W : X.Opens)
    (hW : Disjoint (W : Set X) (SheafOfModules.supp (kernel E))) :
    IsIso ((Scheme.Modules.pullback W.ι).map E) := by
  have : PreservesFiniteLimits (Scheme.Modules.pullback W.ι) :=
    pullback_preservesFiniteLimits_of_isOpenImmersion W.ι
  have hkz : IsZero ((Scheme.Modules.pullback W.ι).obj (kernel E)) :=
    pullback_isZero_of_disjoint_supp_open _ W hW
  have : Mono ((Scheme.Modules.pullback W.ι).map E) :=
    Abelian.mono_of_kernel_ι_eq_zero _
      ((hkz.of_iso (PreservesKernel.iso (Scheme.Modules.pullback W.ι) E).symm).eq_of_src _ _)
  have hcz : IsZero ((Scheme.Modules.pullback W.ι).obj (cokernel E)) :=
    Functor.map_isZero _ (CategoryTheory.Limits.isZero_cokernel_of_epi E)
  have := epi_pullback_map_of_isZero_pullback_cokernel E W hcz
  exact isIso_of_mono_of_epi _

/-- A homomorphism from a module of finite type to a module of finite presentation that is an
isomorphism on the stalks at `x` is an isomorphism on a neighbourhood of `x`. -/
private theorem exists_isIso_pullback_open_of_stalk_isIso {X : Scheme.{u}}
    {G F : X.Modules} [G.IsFiniteType] [F.IsFinitePresentation]
    (α : G ⟶ F) (x : X)
    (hx : IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map α)) :
    ∃ V : X.Opens, x ∈ V ∧ IsIso ((Scheme.Modules.pullback V.ι).map α) := by
  have : F.IsFiniteType :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation
      F ‹F.IsFinitePresentation›).2
  have hxbij : Function.Bijective (stalkLinearMap G F α x) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map α)
  obtain ⟨V, hxV, hE⟩ := exists_epi_pullback_open_of_stalk_surjective α x hxbij.2
  let y : V := ⟨x, hxV⟩
  let P := Scheme.Modules.pullback V.ι
  let E := P.map α
  have : Epi E := hE
  have : (P.obj G).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType V.ι.toLRSHom.toShHom G
  have : (P.obj F).IsFinitePresentation :=
    DCAG.Modules.isFinitePresentation_pullback V.ι F ‹F.IsFinitePresentation›
  have : @Epi (SheafOfModules.{u} V.toScheme.ringCatSheaf) (inferInstance) _ _ E :=
    Scheme.Modules.epi_sheafOfModules E
  have hker : (kernel E).IsFiniteType :=
    DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finiteType E
  have hAE : IsIso ((Scheme.Modules.toPresheaf V.toScheme ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} y).map E) :=
    (NatIso.isIso_map_iff (pullbackOpenStalkIso V y) α).mpr hx
  let W : V.toScheme.Opens := ⟨(SheafOfModules.supp (kernel E))ᶜ,
    (@SheafOfModules.isClosed_supp _ V.toScheme.ringCatSheaf (kernel E) hker).isOpen_compl⟩
  have hyW : y ∈ W := notMem_supp_kernel_of_stalk_isIso E y hAE
  exact exists_isIso_pullback_open_of_isIso_pullback_pullback α V W y hyW
    (isIso_pullback_open_of_epi_of_disjoint_supp_kernel E W
      (Set.disjoint_left.mpr fun _ h hn => h hn))

/-- Let `α : G ⟶ F` be a homomorphism with `G` of finite type and `F` of finite presentation on an
open `V`.  If `α` is an isomorphism on the stalks at a point `x` of `V`, then it is an isomorphism
on a neighbourhood of `x`. -/
theorem exists_isIso_pullback_open_of_stalk_isIso_on_open
    {X : Scheme.{u}} {G F : X.Modules} [G.IsFiniteType]
    (α : G ⟶ F) (V : X.Opens)
    (hfp : ((Scheme.Modules.pullback V.ι).obj F).IsFinitePresentation)
    (x : X) (hxV : x ∈ V)
    (hx : IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map α)) :
    ∃ W : X.Opens, x ∈ W ∧ IsIso ((Scheme.Modules.pullback W.ι).map α) := by
  let y : V := ⟨x, hxV⟩
  let P := Scheme.Modules.pullback V.ι
  have : (P.obj G).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType V.ι.toLRSHom.toShHom G
  have : (P.obj F).IsFinitePresentation := hfp
  have hloc : IsIso ((Scheme.Modules.toPresheaf V.toScheme ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} y).map (P.map α)) :=
    (NatIso.isIso_map_iff (pullbackOpenStalkIso V y) α).mpr hx
  obtain ⟨W, hyW, hW⟩ := exists_isIso_pullback_open_of_stalk_isIso (P.map α) y hloc
  exact exists_isIso_pullback_open_of_isIso_pullback_pullback α V W y hyW hW

end AlgebraicGeometry
