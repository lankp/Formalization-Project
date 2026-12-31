/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/FactorizationCriterion.lean
StacksFrontier/AlgebraicGeometry/Schemes/ClosedImmersions/FactorizationExistence.lean
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.ModulesOnSites.QuotientRingSheafRecognition
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import SchemeTheory.Schemes.ClosedSubspace

/-!
# Factorization through a closed immersion

A morphism `f : Y ⟶ X` of locally ringed spaces factors through a closed immersion `i : Z ⟶ X` if
and only if the ideal sheaf of `i` maps to zero in `𝒪_Y`.

## Main definitions

* `DCAG.ClosedImmersion.pullbackIdealMap`: the map `f^* J ⟶ 𝒪_Y` for a morphism `J ⟶ 𝒪_X`.
* `DCAG.ClosedImmersion.idealSheafIso`: the isomorphism of the ideal sheaves of two morphisms that
  factor through each other.

## Main results

* `DCAG.ClosedImmersion.existsUnique_factorization`: the criterion.
* `DCAG.ClosedImmersion.factorsThrough_closedSubspace_iff`: the criterion for the closed subspace of
  an ideal sheaf `J`, with `f^* J ⟶ 𝒪_Y`.
* `DCAG.ClosedImmersion.existsUnique_iso_of_idealSheaf_iso`: closed immersions with the same ideal
  sheaf are isomorphic.

## References

* [Stacks Project, Tag 01HP](https://stacks.math.columbia.edu/tag/01HP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersion

variable {X Y Z : LocallyRingedSpace.{u}}

/-! ### Factorization of sections -/

/-- A morphism `β` of sheaves of rings that kills the kernel of a locally surjective morphism `α`
factors through `α`. -/
private theorem exists_comp_eq_of_ker_le {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasWeakSheafify J CommRingCat.{u}]
    {O R R' : Sheaf J CommRingCat.{u}} (α : O ⟶ R) (β : O ⟶ R')
    (hα : Presheaf.IsLocallySurjective J α.hom)
    (h : ∀ U (s : O.obj.obj U), α.hom.app U s = 0 → β.hom.app U s = 0) :
    ∃ φ, α ≫ φ = β := by
  let α' := (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).map α
  let I : Sites.IdealSubsheaf O := SheafOfModules.kerIdeal α'
  have hI (V) : RingHom.ker (α.hom.app V).hom = Sites.sectionIdeal I V :=
    Ideal.ext fun a ↦ (SheafOfModules.mem_kerIdeal α' V a).symm
  have hβ (V) : Sites.sectionIdeal I V ≤ RingHom.ker (β.hom.app V).hom :=
    fun a ha ↦ h V a ((hI V).ge ha)
  refine ⟨(Sites.quotientRingSheafIso α I hI).inv ≫ Sites.quotientRingSheafDesc β I hβ, ?_⟩
  rw [← Category.assoc, (Iso.comp_inv_eq _).2
    (Sites.toQuotientRingSheaf_comp_quotientRingSheafIso_hom α I hI).symm,
    Sites.toQuotientRingSheaf_comp_quotientRingSheafDesc]

section Sections

variable (i : Z ⟶ X) [IsClosedImmersion i.toShHom] (f : Y ⟶ X)

/-- If `f` kills the sections of `𝒪_X` that `i` kills, then `𝒪_X ⟶ f_* 𝒪_Y` factors through
`𝒪_X ⟶ i_* 𝒪_Z`. -/
private theorem exists_c_comp_eq
    (h : ∀ U (s : X.presheaf.obj U), i.c.app U s = 0 → f.c.app U s = 0) :
    ∃ φ, i.c ≫ φ = f.c := by
  have : Presheaf.IsLocallySurjective _ i.c := isLocallySurjective_c i.toShHom
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_ker_le (O := X.sheaf)
    (R := (TopCat.Sheaf.pushforward CommRingCat i.base).obj Z.sheaf)
    (R' := (TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf) ⟨i.c⟩ ⟨f.c⟩ this h
  exact ⟨φ.hom, congrArg (·.hom) hφ⟩

/-- If `f` kills the sections of `𝒪_X` that `i` kills, then its image lies in that of `i`. -/
private theorem range_base_subset
    (h : ∀ U (s : X.presheaf.obj U), i.c.app U s = 0 → f.c.app U s = 0) :
    Set.range f.base ⊆ Set.range i.base := by
  have hi := IsClosedImmersion.isClosedEmbedding (i := i.toShHom)
  rintro _ ⟨y, rfl⟩
  by_contra hy
  let U : Opens X := ⟨(Set.range i.base)ᶜ, hi.isClosed_range.isOpen_compl⟩
  have : Subsingleton (((TopCat.Presheaf.pushforward CommRingCat i.base).obj Z.presheaf).obj
      (op U)) :=
    CommRingCat.subsingleton_of_isTerminal (Z.sheaf.isTerminalOfEqEmpty
      (eq_bot_iff.2 fun z hz ↦ hz ⟨z, rfl⟩))
  have h1 : f.c.app (op U) 1 = 0 := h (op U) 1 (Subsingleton.elim _ _)
  rw [map_one] at h1
  have h2 := congrArg (Y.presheaf.germ ((Opens.map f.base).obj U) y hy) h1
  exact one_ne_zero (((map_one _).symm.trans h2).trans (map_zero _))

omit [IsClosedImmersion i.toShHom] in
/-- A factorization of the continuous map and one of the map of structure sheaves give one of the
morphism of presheafed spaces. -/
private theorem exists_presheafedSpace_factorization (hi : Topology.IsInducing i.base)
    (b : Y.toTopCat ⟶ Z.toTopCat) (t : Y.toTopCat ⟶ X.toTopCat) (hb : b ≫ i.base = t)
    (φ : (TopCat.Presheaf.pushforward CommRingCat i.base).obj Z.presheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat t).obj Y.presheaf) :
    ∃ g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace,
      g ≫ i.toHom = { base := t, c := i.c ≫ φ } := by
  subst hb
  have := (ClosedImmersionSheaves.presheafPushforwardFullyFaithful (C := CommRingCat) hi).full
  obtain ⟨c, hc⟩ := (TopCat.Presheaf.pushforward CommRingCat i.base).map_surjective
    (Y := (TopCat.Presheaf.pushforward CommRingCat b).obj Y.presheaf) φ
  refine ⟨{ base := b, c := c }, PresheafedSpace.Hom.ext _ _ rfl (NatTrans.ext (funext fun U ↦ ?_))⟩
  refine Eq.trans ?_ (congrArg (fun t ↦ i.c.app U ≫ t.app U) hc)
  exact (congrArg ((i.c.app U ≫ c.app _) ≫ ·) (Y.presheaf.map_id _)).trans (Category.comp_id _)

/-- The stalk maps of a closed immersion of locally ringed spaces are surjective. -/
theorem stalkMap_surjective_of_isClosedImmersion (z : Z) :
    Function.Surjective (ConcreteCategory.hom (i.toHom.stalkMap z)) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (C := CommRingCat)
    (IsClosedImmersion.isClosedEmbedding (i := i.toShHom)).isInducing Z.presheaf z
  exact ((ConcreteCategory.isIso_iff_bijective
    (Z.presheaf.stalkPushforward CommRingCat i.base z)).1 this).2.comp
    ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks i.toHom.c).1
      (isLocallySurjective_c i.toShHom) _)

/-- If `f` kills the sections of `𝒪_X` that `i` kills, then it factors through `i`. -/
private theorem exists_factorization
    (h : ∀ U (s : X.presheaf.obj U), i.c.app U s = 0 → f.c.app U s = 0) :
    ∃ g : Y ⟶ Z, g ≫ i = f := by
  have hi := (IsClosedImmersion.isClosedEmbedding (i := i.toShHom)).isEmbedding
  choose b hb using fun y ↦ range_base_subset i f h ⟨y, rfl⟩
  have hc : Continuous b := hi.isInducing.continuous_iff.2
    (f.base.hom.continuous.congr fun y ↦ (hb y).symm)
  obtain ⟨φ, hφ⟩ := exists_c_comp_eq i f h
  obtain ⟨g, hg⟩ := exists_presheafedSpace_factorization i hi.isInducing (TopCat.ofHom ⟨b, hc⟩)
    f.base (TopCat.hom_ext (ContinuousMap.ext hb)) φ
  replace hg : g ≫ i.toHom = f.toHom := hg.trans (by rw [hφ])
  have hl (y : Y) : IsLocalHom ((g ≫ i.toHom).stalkMap y).hom := hg ▸ f.prop y
  refine ⟨⟨g, fun y ↦ ⟨fun a ha ↦ ?_⟩⟩, LocallyRingedSpace.Hom.ext' hg⟩
  obtain ⟨c, rfl⟩ := stalkMap_surjective_of_isClosedImmersion i (g.base y) a
  refine IsUnit.map _ ((hl y).map_nonunit c ?_)
  rwa [PresheafedSpace.stalkMap.comp]

end Sections

/-! ### The criterion -/

/-- If a map `k : K ⟶ 𝒪_X` is zero in `i_* 𝒪_Z`, then it is zero in `(g ≫ i)_* 𝒪_Y`. -/
theorem comp_unitToPushforwardObjUnit_comp_eq_zero (g : Y ⟶ Z) (i : Z ⟶ X)
    {K : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    (k : K ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace))
    (h : k ≫ SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toShHom) = 0) :
    k ≫ SheafOfModules.unitToPushforwardObjUnit (structureSheafHom (g ≫ i).toShHom) = 0 := by
  ext U s
  have hs : i.c.app U (k.val.app U s) = 0 := congrArg (fun t ↦ t.val.app U s) h
  exact (congrArg (g.c.app _) hs).trans (map_zero _)

/-- A morphism `f : Y ⟶ X` factors through a closed immersion `i : Z ⟶ X`, uniquely, if the ideal
sheaf of `i` maps to zero in the structure sheaf of `Y`. -/
theorem existsUnique_factorization (i : Z ⟶ X) [IsClosedImmersion i.toShHom] (f : Y ⟶ X)
    (h : kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toShHom)) ≫
      SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) = 0) :
    ∃! g : Y ⟶ Z, g ≫ i = f := by
  let q := SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toShHom)
  have hq : (SheafOfModules.Submodule.ker q).ι ≫
      SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) = 0 := by
    rw [← kernel.lift_ι q _ (SheafOfModules.Submodule.ker_ι_comp q), Category.assoc, h, comp_zero]
  obtain ⟨g, hg⟩ := exists_factorization i f fun U s hs ↦
    congrArg (fun t ↦ t.val.app U ⟨s, hs⟩) hq
  exact ⟨g, hg, fun g' hg' ↦ (cancel_mono i).1 (hg'.trans hg.symm)⟩

/-- If the ideal sheaves of two closed immersions `f : Y ⟶ X` and `i : Z ⟶ X` are isomorphic
compatibly with their inclusions into `𝒪_X`, then `Y` and `Z` are uniquely isomorphic over `X`. -/
theorem existsUnique_iso_of_idealSheaf_iso (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion f.toShHom] [IsClosedImmersion i.toShHom]
    (e : idealSheaf f.toShHom ≅ idealSheaf i.toShHom)
    (he : e.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom))) :
    ∃! t : Y ≅ Z, t.hom ≫ i = f := by
  obtain ⟨u, hu, hu'⟩ := existsUnique_factorization i f (by
    rw [(Iso.eq_inv_comp e).2 he, Category.assoc, kernel.condition, comp_zero])
  obtain ⟨v, hv, -⟩ := existsUnique_factorization f i (by
    rw [← he, Category.assoc, kernel.condition, comp_zero])
  refine ⟨⟨u, v, (cancel_mono f).1 (by rw [Category.assoc, hv, hu, Category.id_comp]),
    (cancel_mono i).1 (by rw [Category.assoc, hu, hv, Category.id_comp])⟩, hu,
    fun t ht ↦ Iso.ext (hu' _ ht)⟩

/-- Two morphisms to `X` that factor through each other have the same ideal sheaf. -/
def idealSheafIso {f : Y ⟶ X} {i : Z ⟶ X} (g : Y ⟶ Z) (hg : g ≫ i = f) (h : Z ⟶ Y)
    (hh : h ≫ f = i) : idealSheaf f.toShHom ≅ idealSheaf i.toShHom where
  hom := kernel.lift _ (kernel.ι _) (by
    subst hh; exact comp_unitToPushforwardObjUnit_comp_eq_zero h f _ (kernel.condition _))
  inv := kernel.lift _ (kernel.ι _) (by
    subst hg; exact comp_unitToPushforwardObjUnit_comp_eq_zero g i _ (kernel.condition _))
  hom_inv_id := (cancel_mono (kernel.ι _)).1 (by simp)
  inv_hom_id := (cancel_mono (kernel.ι _)).1 (by simp)

/-- `idealSheafIso` is compatible with the inclusions into `𝒪_X`. -/
@[reassoc (attr := simp)]
theorem idealSheafIso_hom_kernel_ι {f : Y ⟶ X} {i : Z ⟶ X} (g : Y ⟶ Z) (hg : g ≫ i = f)
    (h : Z ⟶ Y) (hh : h ≫ f = i) :
    (idealSheafIso g hg h hh).hom ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom)) :=
  kernel.lift_ι _ _ _

/-! ### The closed subspace of an ideal sheaf -/

/-- The map `f^* J ⟶ 𝒪_Y` that a map `j : J ⟶ 𝒪_X` induces: the pullback of `j` followed by
`f^* 𝒪_X ⟶ 𝒪_Y`.  It is reducible, as the inverse image ideal is its image. -/
abbrev pullbackIdealMap (f : Y ⟶ X)
    (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :
    (modulePullback f.toShHom).obj J ⟶ SheafOfModules.unit (structureSheafRing Y.toRingedSpace) :=
  letI : (SheafOfModules.pushforward (structureSheafHom f.toShHom)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f.toShHom
  (modulePullback f.toShHom).map j ≫
    SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f.toShHom)

/-- The adjoint of `f^* J ⟶ 𝒪_Y` is `J ⟶ 𝒪_X ⟶ f_* 𝒪_Y`. -/
theorem homEquiv_pullbackIdealMap (f : Y ⟶ X)
    (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :
    (modulePullbackPushforwardAdjunction f.toShHom).homEquiv _ _ (pullbackIdealMap f J j) =
      j ≫ SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) := by
  have : (SheafOfModules.pushforward (structureSheafHom f.toShHom)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f.toShHom
  exact (Adjunction.homEquiv_naturality_left _ _ _).trans (congrArg (j ≫ ·)
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _))

/-- The map `f^* J ⟶ 𝒪_Y` is zero if and only if `J ⟶ 𝒪_X ⟶ f_* 𝒪_Y` is zero. -/
theorem pullbackIdealMap_eq_zero_iff (f : Y ⟶ X)
    (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :
    pullbackIdealMap f J j = 0 ↔
      j ≫ SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) = 0 := by
  have : (modulePushforward f.toShHom).PreservesZeroMorphisms := ⟨fun _ _ ↦ by ext1; rfl⟩
  rw [← homEquiv_pullbackIdealMap,
    ← ((modulePullbackPushforwardAdjunction f.toShHom).homEquiv _ _).apply_eq_iff_eq,
    Adjunction.homEquiv_unit (f := 0), Functor.map_zero, comp_zero]
  exact Iff.rfl

/-- A morphism `f : Y ⟶ X` factors through the closed subspace of the ideal sheaf `J` if and only
if `f^* J ⟶ 𝒪_Y` is zero. -/
@[stacks 01HP "factorization criterion"]
theorem factorsThrough_closedSubspace_iff
    {J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    {j : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)} [Mono j]
    (D : ClosedSubspaceData X J j) (f : Y ⟶ X) :
    (∃ g : Y ⟶ D.space, g ≫ D.inclusion = f) ↔ pullbackIdealMap f J j = 0 := by
  have hj : j ≫ SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) =
      D.idealIso.hom ≫ kernel.ι _ ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toShHom) := by
    rw [← Category.assoc, D.idealIso_compat]
  rw [pullbackIdealMap_eq_zero_iff, hj]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ (existsUnique_factorization D.inclusion f ?_).exists⟩
  · rw [← hg, comp_unitToPushforwardObjUnit_comp_eq_zero g _ _ (kernel.condition _), comp_zero]
  · exact (cancel_epi D.idealIso.hom).1 (h.trans comp_zero.symm)

end DCAG.ClosedImmersion
